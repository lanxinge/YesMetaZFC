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
theorem finite_list_image_l {A : Type u} {B : Type v} (P : A → B → Prop) (L : List A)
    (total : ∀ a ∈ L, ∃ b, P a b) (single : ∀ a ∈ L, ∀ b c, P a b → P a c → b = c) :
    ∃ Q : List B, ∀ b, b ∈ Q ↔ ∃ a ∈ L, P a b := by
  induction L with
  | nil => exact ⟨[],fun _ => ⟨fun h => (List.not_mem_nil h).elim,fun ⟨a,ha,_⟩ => (List.not_mem_nil ha).elim⟩⟩
  | cons a L ih =>
    obtain_dep ⟨b,hb⟩ := total a (List.mem_cons_self ..)
    obtain_dep ⟨Q,hQ⟩ := ih (fun x hx => total x (List.mem_cons_of_mem _ hx))
      (fun x hx => single x (List.mem_cons_of_mem _ hx))
    refine ⟨b :: Q,fun y => ⟨?_,?_⟩⟩
    · intro hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact ⟨a,List.mem_cons_self ..,hb⟩
      · obtain_dep ⟨x,hx,hxy⟩ := (hQ y).mp h
        exact ⟨x,List.mem_cons_of_mem _ hx,hxy⟩
    · rintro ⟨x,hx,xy⟩
      rcases List.mem_cons.mp hx with e | h
      · subst x
        exact List.mem_cons.mpr (.inl (single a (List.mem_cons_self ..) y b xy hb))
      · exact List.mem_cons.mpr (.inr ((hQ y).mpr ⟨x,h,xy⟩))

/-- 外部良基时，每个内部自然数的成员由实际有限表完整列出。 -/
theorem kp_natural_list_l (K : M.Models KP) (wf : WellFounded M.mem) {ω : M.Domain} (hw : M.IsOmega ω) :
    ∀ t, M.mem t ω → ∃ L : List M.Domain, ∀ v, M.mem v t ↔ v ∈ L := by
  have list {k : Nat} {t : M.Domain} (ht : Internal.Num_d k t) :
      ∃ L : List M.Domain, ∀ v, M.mem v t ↔ v ∈ L := by
    induction k generalizing t with
    | zero => exact ⟨[],fun v => iff_of_false (ht v) List.not_mem_nil⟩
    | succ k ih =>
      obtain_dep ⟨a,ha,hs⟩ := ht
      obtain_dep ⟨L,h⟩ := ih ha
      exact ⟨a :: L,fun v => ((hs v).trans (or_congr (h v)
        ⟨K.1.eq_of_same_members v a,fun e => e ▸ fun _ => Iff.rfl⟩)).trans or_comm |>.trans List.mem_cons.symm⟩
  intro t ht
  obtain_dep ⟨_, h⟩ := Internal.std_of_acc_l K hw (wf.apply t) ht
  exact list h

private theorem oc_finite_set_down_l (k : N.Models KP) (e : N.Domain → M.Domain)
    (full : ∀ a p, M.mem p (e a) ↔ ∃ b, N.mem b a ∧ e b = p) (L : List M.Domain)
    (cover : ∀ x ∈ L, ∃ a, e a = x) : ∃ A : N.Domain, ∀ x, M.mem x (e A) ↔ x ∈ L := by
  induction L with
  | nil =>
    obtain_dep ⟨A,empty⟩ := KP.exists_empty k
    exact ⟨A,fun p => iff_of_false (fun h => ((full A p).mp h).elim fun x hx => empty x hx.1) List.not_mem_nil⟩
  | cons p L ih =>
    obtain_dep ⟨a,ha⟩ := cover p (List.mem_cons_self ..)
    obtain_dep ⟨A,hA⟩ := ih (fun x hx => cover x (List.mem_cons_of_mem _ hx))
    obtain_dep ⟨B,hB⟩ := KP.exists_insert k A a
    refine ⟨B,fun x => (full B x).trans ⟨?_,?_⟩⟩
    · rintro ⟨v,vB,rfl⟩
      rcases (hB v).mp vB with vA | rfl
      · exact List.mem_cons_of_mem _ ((hA _).mp ((full A _).mpr ⟨v,vA,rfl⟩))
      · exact ha.symm ▸ List.mem_cons_self ..
    · intro hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a,(hB a).mpr (.inr rfl),ha⟩
      · obtain_dep ⟨v,vA,vx⟩ := (full A x).mp ((hA x).mpr hx)
        exact ⟨v,(hB v).mpr (.inl vA),vx⟩

/-- 只把一个内部有限方块的实际坍塌证书下传。目标侧无需 ZF，图值仍是原自然数。 -/
theorem oc_finite_square_down_l (Z : M.Models ZF) (wf : WellFounded M.mem) (k : N.Models KP)
    (e : N.Domain → M.Domain) (inj : Function.Injective e)
    (full : ∀ a p, M.mem p (e a) ↔ ∃ b, N.mem b a ∧ e b = p)
    {ω : M.Domain} (hw : M.IsOmega ω) {w t : N.Domain} (wω : e w = ω) (tw : N.mem t w) :
    ∃ X η F : N.Domain, Oc_square_d t X η F ∧ N.MemberSubset η w := by
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  let J := kp_pair_l k
  have tω : M.mem (e t) ω := wω ▸ (image_member_l e inj full).mpr tw
  have into {x : M.Domain} (xω : M.mem x ω) : ∃ y : N.Domain, e y = x := by
    obtain_dep ⟨y,_,h⟩ := (full w x).mp (wω.symm ▸ xω)
    exact ⟨y,h⟩
  obtain_dep ⟨X,prod⟩ := rd_fun_exists_l kp .prod (e t) (e t) (e t)
  have cart : M.IsCartesianProduct I X (e t) (e t) := fun p => (prod p).trans
    ⟨fun ⟨a,b,ha,hb,tag⟩ => ⟨a,ha,b,hb,tag⟩,fun ⟨a,ha,b,hb,tag⟩ => ⟨a,b,ha,hb,tag⟩⟩
  obtain_dep ⟨η,F,cert⟩ := oc_square_exists_l Z ((hw.isOrdinal kp).mem tω) cart
  have bounds p (pX : M.mem p X) : ∃ a b, M.mem a ω ∧ M.mem b ω ∧ KPair_d M p a b := by
    obtain_dep ⟨a,aT,b,bT,tag⟩ := (cart p).mp pX
    exact ⟨a,b,(hw.transitive kp (e t) tω a aT),(hw.transitive kp (e t) tω b bT),tag⟩
  have intoX p (pX : M.mem p X) : ∃ q : N.Domain, e q = p := by
    obtain_dep ⟨a,b,aw,bw,tag⟩ := bounds p pX
    obtain ⟨a,rfl⟩ := into aw
    obtain ⟨b,rfl⟩ := into bw
    obtain_dep ⟨q,tag'⟩ := J.total a b
    exact ⟨q,kpair_unique_l M Z.1 (image_kpair_l e full tag') tag⟩
  have inc : M.MemberSubset η ω := by
    intro d dη
    obtain_dep ⟨p,pX,pd⟩ := cert.2.2.2.2.1 d dη
    obtain_dep ⟨a,b,aw,bw,tag⟩ := bounds p pX
    exact oc_pair_natural_l I Z hw aw bw ((cert.codes_l Z a b d).mpr ⟨p,pX,tag,pd⟩).1
  have fn := cert.2.2.2.1
  obtain_dep ⟨L,readL⟩ := kp_natural_list_l kp wf hw (e t) tω
  let P := L.flatMap (fun a => L.map (fun b => (a,b)))
  have readP (a b : M.Domain) : (a,b) ∈ P ↔ M.mem a (e t) ∧ M.mem b (e t) := by
    simp only [P,List.mem_flatMap,List.mem_map,Prod.mk.injEq,readL]
    exact ⟨fun ⟨c,hc,d,hd,e⟩ => ⟨e.1 ▸ hc,e.2 ▸ hd⟩,fun h => ⟨a,h.1,b,h.2,rfl,rfl⟩⟩
  obtain_dep ⟨Lx,readX⟩ := finite_list_image_l (fun (p : M.Domain × M.Domain) q => KPair_d M q p.1 p.2) P
    (fun p _ => I.total p.1 p.2) (fun p _ q r a b => I.unique a b)
  have xl p : M.mem p X ↔ p ∈ Lx := by
    refine (cart p).trans ?_
    exact ⟨fun ⟨a,aT,b,bT,tag⟩ => (readX p).mpr ⟨(a,b),(readP a b).mpr ⟨aT,bT⟩,tag⟩,
      fun h => by
        obtain_dep ⟨⟨a,b⟩,ab,tag⟩ := (readX p).mp h
        exact ⟨a,((readP a b).mp ab).1,b,((readP a b).mp ab).2,tag⟩⟩
  obtain_dep ⟨Ly,readY⟩ := finite_list_image_l (fun p d => Rd_entry_d p d F) Lx
    (fun p hp => (fn.2.1 p ((xl p).mpr hp)).imp (fun _ h => h.2))
    (fun p _ a b pa pb => (fn0_function_l kp fn).1.2 p a b pa pb)
  have yl d : M.mem d η ↔ d ∈ Ly := by
    refine ⟨fun dη => ?_,fun h => ?_⟩
    · obtain_dep ⟨p,pX,pd⟩ := cert.2.2.2.2.1 d dη
      exact (readY d).mpr ⟨p,(xl p).mp pX,pd⟩
    · obtain_dep ⟨p,_,pd⟩ := (readY d).mp h
      exact (fn.bound_l pd).2
  obtain_dep ⟨Lf,readF⟩ := finite_list_image_l (fun p q => M.mem q F ∧ ∃ d, KPair_d M q p d) Lx
    (fun p hp => by
      obtain_dep ⟨d,_,q,tag,qF⟩ := fn.2.1 p ((xl p).mpr hp)
      exact ⟨q,qF,d,tag⟩)
    (fun p _ q r ⟨qF,d,qd⟩ ⟨rF,z,rz⟩ => by
      have eq := (fn0_function_l kp fn).1.2 p d z ⟨q,qd,qF⟩ ⟨r,rz,rF⟩
      exact I.unique (eq ▸ qd) rz)
  have fl q : M.mem q F ↔ q ∈ Lf := by
    refine ⟨fun qF => ?_,fun h => ?_⟩
    · obtain_dep ⟨p,pX,d,_,tag⟩ := fn.1 q qF
      exact (readF q).mpr ⟨p,(xl p).mp pX,qF,d,tag⟩
    · obtain_dep ⟨_,_,qF,_⟩ := (readF q).mp h
      exact qF
  have intoF q (qF : M.mem q F) : ∃ p : N.Domain, e p = q := by
    obtain_dep ⟨a,aX,b,bη,tag⟩ := fn.1 q qF
    obtain ⟨a,rfl⟩ := intoX a aX
    obtain ⟨b,rfl⟩ := into (inc b bη)
    obtain_dep ⟨p,tag'⟩ := J.total a b
    exact ⟨p,kpair_unique_l M Z.1 (image_kpair_l e full tag') tag⟩
  obtain_dep ⟨Y,hY⟩ := oc_finite_set_down_l k e full Lx (fun p hp => intoX p ((xl p).mpr hp))
  obtain ⟨ν,hν⟩ := oc_finite_set_down_l k e full Ly (fun p hp => into (inc p ((yl p).mpr hp)))
  obtain_dep ⟨G,hG⟩ := oc_finite_set_down_l k e full Lf (fun p hp => intoF p ((fl p).mpr hp))
  have eY := Z.1.eq_of_same_members (e Y) X (fun p => (hY p).trans (xl p).symm)
  have eν := Z.1.eq_of_same_members (e ν) η (fun p => (hν p).trans (yl p).symm)
  have eG := Z.1.eq_of_same_members (e G) F (fun p => (hG p).trans (fl p).symm)
  let ρ : Env N 4 := ⟨fun i => [t,Y,ν,G].get i,fun _ => t⟩
  refine ⟨Y,ν,G,?_,fun x hx => (image_member_l e inj full).mp (wω.symm ▸ inc (e x) (eν ▸ (image_member_l e inj full).mpr hx))⟩
  have h : Oc_square_d (e t) (e Y) (e ν) (e G) := eG.symm ▸ eν.symm ▸ eY.symm ▸ cert
  exact (oc_square_sat_l k ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((delta0_image_l e inj full (oc_square_delta_l ..) ρ).mpr
      ((oc_square_sat_l kp (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr h))

end YesMetaZFC.SetTheory
