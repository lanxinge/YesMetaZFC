import YesMetaZFC.SetTheory.Ord.Code.SquareCertificate
import YesMetaZFC.SetTheory.Ord.Code.NaturalBound
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction

/-! # 自然数方块的有限证书下传到传递 KP 模型 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 单值关系在实际有限表上的像仍由实际有限表准确列出。 -/
theoremₛ finite_list_image_l {A : Type u} {B : Type v} (P : A → B → Prop) (L : List A)
    (total : ∀ a ∈ L, ∃ b, P a b) (single : ∀ a ∈ L, ∀ b c, P a b → P a c → b = c) :
    ∃ Q : List B, ∀ b, b ∈ Q ↔ ∃ a ∈ L, P a b := by
  induction L with
  | nil => exact ⟨[], fun _ => ⟨fun h => (List.not_mem_nil h).elim, fun ⟨_, ha, _⟩ => (List.not_mem_nil ha).elim⟩⟩
  | cons a L ih =>
    obtain_dep ⟨b, hb⟩ := total a (List.mem_cons_self ..)
    obtain_dep ⟨Q, hQ⟩ := ih (fun x hx => total x (List.mem_cons_of_mem _ hx))
      (fun x hx => single x (List.mem_cons_of_mem _ hx))
    refine ⟨b :: Q, fun y => ⟨fun hy => ?_, fun ⟨x, hx, xy⟩ => ?_⟩⟩
    · exact (List.mem_cons.mp hy).elim (fun h => h ▸ ⟨a, List.mem_cons_self .., hb⟩)
        fun h => let ⟨x, hx, hxy⟩ := (hQ y).mp h; ⟨x, List.mem_cons_of_mem _ hx, hxy⟩
    · exact (List.mem_cons.mp hx).elim
        (fun e => List.mem_cons.mpr (.inl (single a (List.mem_cons_self ..) y b (e ▸ xy) hb)))
        fun h => List.mem_cons.mpr (.inr ((hQ y).mpr ⟨x, h, xy⟩))

/-- 外部良基时，每个内部自然数的成员由实际有限表完整列出。 -/
theoremₛ kp_natural_list_l (K : M.Models KP) (wf : WellFounded M.mem) {ω} (hw : M.IsOmega ω) :
    ∀ t, M.mem t ω → ∃ L : List M.Domain, ∀ v, M.mem v t ↔ v ∈ L := by
  have list {k : Nat} {t : M.Domain} (ht : Internal.Num_d k t) :
      ∃ L : List M.Domain, ∀ v, M.mem v t ↔ v ∈ L := by
    induction k generalizing t with
    | zero => exact ⟨[], fun v => iff_of_false (ht v) List.not_mem_nil⟩
    | succ k ih =>
      obtain_dep ⟨a, ha, hs⟩ := ht
      obtain_dep ⟨L, h⟩ := ih ha
      exact ⟨a :: L, fun v => ((hs v).trans (or_congr (h v)
        ⟨K.1.eq_of_same_members v a, fun e => e ▸ fun _ => Iff.rfl⟩)).trans or_comm |>.trans List.mem_cons.symm⟩
  exact fun t ht => let ⟨_, h⟩ := Internal.std_of_acc_l K hw (wf.apply t) ht; list h

private theoremₛ oc_finite_set_down_l (k : N.Models KP) (e : N.Domain → M.Domain)
    (full : ∀ a p, M.mem p (e a) ↔ ∃ b, N.mem b a ∧ e b = p) (L : List M.Domain)
    (cover : ∀ x ∈ L, ∃ a, e a = x) : ∃ A : N.Domain, ∀ x, M.mem x (e A) ↔ x ∈ L := by
  induction L with
  | nil =>
    letₛ A := ⟪∅[N]⟫ with empty
    exact ⟨A, fun p => iff_of_false (fun h => ((full A p).mp h).elim fun x hx => empty x hx.1) List.not_mem_nil⟩
  | cons p L ih =>
    obtain_dep ⟨a, ha⟩ := cover p (List.mem_cons_self ..)
    obtain_dep ⟨A, hA⟩ := ih (fun x hx => cover x (List.mem_cons_of_mem _ hx))
    letₛ B := ⟪A ∪ {a}⟫
    refine ⟨B, fun x => (full B x).trans ⟨fun ⟨v, vB, hvx⟩ => ?_, fun hx => ?_⟩⟩
    · exact ((hB v).mp vB).elim
        (fun vA => List.mem_cons_of_mem _ ((hA _).mp ((full A _).mpr ⟨v, vA, hvx⟩)))
        fun h => by subst v x; exact ha.symm ▸ List.mem_cons_self ..
    · exact (List.mem_cons.mp hx).elim
        (fun h => ⟨a, (hB a).mpr (.inr rfl), h ▸ ha⟩)
        fun hx => let ⟨v, vA, vx⟩ := (full A x).mp ((hA x).mpr hx); ⟨v, (hB v).mpr (.inl vA), vx⟩

/-- 只把一个内部有限方块的实际坍塌证书下传。目标侧无需 ZF，图值仍是原自然数。 -/
theoremₛ oc_finite_square_down_l (Z : M.Models ZF) (wf k e) (inj : Function.Injective e)
    (full) .. (hw) {w t} (wω : e w = ω) (tw : N.mem t w) :
    ∃ X η F : N.Domain, Oc_square_d t X η F ∧ N.MemberSubset η w := by
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  let J := kp_pair_l k
  have tω : M.mem (e t) ω := wω ▸ (image_member_l e inj full).mpr tw
  have into {x : M.Domain} (xω : M.mem x ω) : ∃ y : N.Domain, e y = x := by
    obtain_dep ⟨y, _, h⟩ := (full w x).mp (wω.symm ▸ xω)
    exact ⟨y, h⟩
  obtain_dep ⟨X, prod⟩ := rd_fun_exists_l kp .prod (e t) (e t) (e t)
  have cart : M.IsCartesianProduct I X (e t) (e t) := fun p => (prod p).trans
    ⟨fun ⟨a, b, ha, hb, tag⟩ => ⟨a, ha, b, hb, tag⟩, fun ⟨a, ha, b, hb, tag⟩ => ⟨a, b, ha, hb, tag⟩⟩
  obtain_dep ⟨η, F, cert⟩ := oc_square_exists_l Z ((hw.isOrdinal kp).mem tω) cart
  have bounds p (pX : M.mem p X) : ∃ a b, M.mem a ω ∧ M.mem b ω ∧ KPair_d M p a b := by
    obtain_dep ⟨a, aT, b, bT, tag⟩ := (cart p).mp pX
    exact ⟨a, b, hw.transitive kp (e t) tω a aT, hw.transitive kp (e t) tω b bT, tag⟩
  have pullPair {p a b} (ha : ∃ x, e x = a) (hb : ∃ y, e y = b)
      (tag : KPair_d M p a b) : ∃ q : N.Domain, e q = p := by
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    obtain_dep ⟨q, tag'⟩ := J.total x y
    exact ⟨q, kpair_unique_l M Z.1 (image_kpair_l e full tag') tag⟩
  have intoX p (pX : M.mem p X) : ∃ q : N.Domain, e q = p :=
    let ⟨a, b, aw, bw, tag⟩ := bounds p pX
    pullPair (into aw) (into bw) tag
  have inc : M.MemberSubset η ω := fun d dη => by
    obtain_dep ⟨p, pX, pd⟩ := cert.2.2.2.2.1 d dη
    obtain_dep ⟨a, b, aw, bw, tag⟩ := bounds p pX
    exact oc_pair_natural_l I Z hw aw bw ((cert.codes_l Z a b d).mpr ⟨p, pX, tag, pd⟩).1
  have fn := cert.2.2.2.1
  obtain_dep ⟨L, readL⟩ := kp_natural_list_l kp wf hw (e t) tω
  let P := L.flatMap (fun a => L.map (fun b => (a, b)))
  have readP (a b : M.Domain) : (a, b) ∈ P ↔ M.mem a (e t) ∧ M.mem b (e t) := by
    simp only [P, List.mem_flatMap, List.mem_map, Prod.mk.injEq, readL]
    exact ⟨fun ⟨c, hc, d, hd, e⟩ => ⟨e.1 ▸ hc, e.2 ▸ hd⟩, fun h => ⟨a, h.1, b, h.2, rfl, rfl⟩⟩
  obtain_dep ⟨Lx, readX⟩ := finite_list_image_l (fun (p : M.Domain × M.Domain) q => KPair_d M q p.1 p.2) P
    (fun p _ => I.total p.1 p.2) (fun _ _ _ _ a b => I.unique a b)
  have xl p : M.mem p X ↔ p ∈ Lx := (cart p).trans
    ⟨fun ⟨a, ha, b, hb, tag⟩ => (readX p).mpr ⟨(a, b), (readP a b).mpr ⟨ha, hb⟩, tag⟩,
     fun h => let ⟨⟨a, b⟩, ab, tag⟩ := (readX p).mp h; let ⟨ha, hb⟩ := (readP a b).mp ab; ⟨a, ha, b, hb, tag⟩⟩
  obtain_dep ⟨Ly, readY⟩ := finite_list_image_l (fun p d => Rd_entry_d p d F) Lx
    (fun p hp => (fn.2.1 p ((xl p).mpr hp)).imp (fun _ h => h.2))
    (fun p _ a b pa pb => (fn0_function_l kp fn).1.2 p a b pa pb)
  have yl d : M.mem d η ↔ d ∈ Ly :=
    ⟨fun dη => let ⟨p, pX, pd⟩ := cert.2.2.2.2.1 d dη; (readY d).mpr ⟨p, (xl p).mp pX, pd⟩,
     fun h => let ⟨_, _, pd⟩ := (readY d).mp h; (fn.bound_l pd).2⟩
  obtain_dep ⟨Lf, readF⟩ := finite_list_image_l (fun p q => M.mem q F ∧ ∃ d, KPair_d M q p d) Lx
    (fun p hp => let ⟨d, _, q, tag, qF⟩ := fn.2.1 p ((xl p).mpr hp); ⟨q, qF, d, tag⟩)
    (fun p _ q r ⟨qF, d, qd⟩ ⟨rF, z, rz⟩ =>
      I.unique (((fn0_function_l kp fn).1.2 p d z ⟨q, qd, qF⟩ ⟨r, rz, rF⟩) ▸ qd) rz)
  have fl q : M.mem q F ↔ q ∈ Lf :=
    ⟨fun qF => let ⟨p, pX, d, _, tag⟩ := fn.1 q qF; (readF q).mpr ⟨p, (xl p).mp pX, qF, d, tag⟩,
     fun h => let ⟨_, _, qF, _⟩ := (readF q).mp h; qF⟩
  have intoF q (qF : M.mem q F) : ∃ p : N.Domain, e p = q :=
    let ⟨a, aX, b, bη, tag⟩ := fn.1 q qF
    pullPair (intoX a aX) (into (inc b bη)) tag
  have down {S0 : M.Domain} (L0 : List M.Domain) (hL0 : ∀ x, M.mem x S0 ↔ x ∈ L0)
      (hCov : ∀ x, M.mem x S0 → ∃ y : N.Domain, e y = x) :
      ∃ A : N.Domain, e A = S0 := by
    obtain_dep ⟨A, hA⟩ := oc_finite_set_down_l k e full L0 fun x hx => hCov x ((hL0 x).mpr hx)
    exact ⟨A, Z.1.eq_of_spec_l hA hL0⟩
  obtain_dep ⟨Y, eY⟩ := down Lx xl intoX
  obtain_dep ⟨ν, eν⟩ := down Ly yl fun x hx => into (inc x hx)
  obtain_dep ⟨G, eG⟩ := down Lf fl intoF
  refine ⟨Y, ν, G, ?_, fun x hx =>
    (image_member_l e inj full).mp (wω.symm ▸ inc (e x) (eν ▸ (image_member_l e inj full).mpr hx))⟩
  have h : Oc_square_d (e t) (e Y) (e ν) (e G) := eG.symm ▸ eν.symm ▸ eY.symm ▸ cert
  transferₛ from h via e

end YesMetaZFC.SetTheory