import YesMetaZFC.Model.Forcing.Extension.WeakOperations
import YesMetaZFC.Model.Forcing.Truth.BoundedTruth
import YesMetaZFC.Tactic.Witness.Let

/-! # 弱泛型扩张中的实际有界收集 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SmallGraph
universe u v
variable {M : Structure.{u}}
attribute [local implicit_reducible] Formula.existsMem

section
variable {n : Nat} (φ : BinarySchema n) (ext : Extensional M)

private set_predicate Fb_cert_d / fb_cert_m (e:assign[n] B R z D s q W) in M using ext :=
  ⟪∃ w ∈ W, ∃ S ∈ W, ∃ F ∈ W,
    w ∈ S ∧ D ⊆ S ∧ fb_support_sat_l(B, S) ∧ fb_eq_table_sat_l(B, R, z, S, F) ∧
    fb_at_sat_l[φ.code.erase] (consₛ(w, consₛ(s, e)), B, R, z, S, F, q)⟫

end

private theoremₛ fb_cert_delta_l {n m} (φ : BinarySchema n) (e : Fin n → Term m)
    (B R z D s q W : Term m) : (fb_cert_m φ e B R z D s q W).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (.mem ..) (.conj (.atom ..)
    (.conj (fb_support_delta_l ..) (.conj (fb_eq_table_delta_l ..) (fb_at_delta_l ..)))))))

private set_predicate Fb_below_d / fb_below_m (B R z r p) in M using (Extensional M) :=
  ⟪r ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(r,z) ∧ rd_entry0_sat_l(r,p,R)⟫

private theoremₛ fb_below_delta_l {n} (B R z r p : Term n) : (fb_below_m B R z r p).IsDelta0 :=
  .conj (.mem ..) (.conj (.neg (.atom ..)) (rd_entry0_delta_l ..))

private theoremₛ fb_cons_env_eq_l {n} (ρ : Env M n) (s w : M.Domain) :
    (⟨Surface.sp_cons w (Surface.sp_cons s ρ.bound), ρ.free⟩ : Env M (n + 2)) = (ρ.push s).push w := by
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))), rfl⟩

private theoremₛ fb_supp_union_l {Q X Y Z} (x : Supp_d M Q X) (y : Supp_d M Q Y)
    (z : M.IsUnionOfTwo Z X Y) : Supp_d M Q Z := by
  intro t ht p hp
  have add {A} (hA : Supp_d M Q A) (htA : M.mem t A) (wrap : ∀ s, M.mem s A → M.mem s Z) :
      ∃ s b, KPair_d M p s b ∧ M.mem s Z ∧ M.mem b Q := by
    obtain_dep ⟨s, r, c, hs, hr⟩ := hA t htA p hp
    exact ⟨s, r, c, wrap s hs, hr⟩
  exact ((z t).mp ht).elim
    (fun htX => add x htX fun s hs => (z s).mpr (.inl hs))
    (fun htY => add y htY fun s hs => (z s).mpr (.inr hs))

private theoremₛ fb_finite_support_l (kp : M.Models KP) {B t} (ht : Name_d M B t)
    {n} (a : Fin n → M.Domain) (hs : ∀ i, Name_d M B (a i)) :
    ∃ D, Supp_d M B D ∧ M.mem t D ∧ ∀ i, M.mem (a i) D := by
  induction n with
  | zero =>
    obtain_dep ⟨D, dt, supp⟩ := ht
    exact ⟨D, supp, dt, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain_dep ⟨X, sX, tX, aX⟩ := ih (fun i => a i.succ) (fun i => hs i.succ)
    obtain_dep ⟨Y, aY, sY⟩ := hs 0
    letₛ D := ⟪X ∪ Y⟫
    exact ⟨D, fb_supp_union_l sX sY hD, (hD t).mpr (.inl tX),
      Fin.cases ((hD (a 0)).mpr (.inr aY)) (fun i => (hD (a i.succ)).mpr (.inl (aX i)))⟩

variable {B R z : M.Domain} {U : M.Domain → Prop}
variable (kp : M.Models KP) (sep : Sep_schema_d M) (wf : _root_.WellFounded M.mem)
variable (like : Setlike_d.{u,v} M) (empty : ∃ s, Name_d M B s)
local_alias "E" => ext_structure_l (name_domain_l M wf like B empty) U

include kp sep in
/-- 对输入名的支撑与条件集收集局部有界证书。泛型在每个实际输入的见证条件以下遇到
    已收集的证书，所有证书给出的输出名一起形成实际收集集。 -/
theoremₛ val_collection_l (O : Cond_order_d M B R z) (g : Generic_d M B R z U)
    {n} (φ : Delta0BinarySchema n) (η : Env E n) (A : (E).Domain)
    (total : ∀ x, (E).mem x A → ∃ y, φ.toBinarySchema.denote η x y) :
    ∃ C : (E).Domain, ∀ x, (E).mem x A → ∃ y, (E).mem y C ∧ φ.toBinarySchema.denote η x y := by
  have read x := ext_iff_l M wf like B empty U x
  obtain_dep ⟨t, tA⟩ := (read A.val).mp A.property
  have nt : Name_d M B t := tA.elim fun _ h => h.1.1
  obtain_dep ⟨a, ha⟩ := Classical.axiomOfChoice fun i : Fin n => (read (η.bound i).val).mp (η.bound i).property
  obtain_dep ⟨D, sD, tD, aD⟩ := fb_finite_support_l kp nt a (fun i => (ha i).elim fun _ h => h.1.1)
  let ρ : Env M n := ⟨a, fun _ => t⟩
  let η₀ : Env E n := ⟨η.bound, fun _ => A⟩
  letₛ L := ⟪x ∈ (D ×ₖ B as P₀) | ∃ W, ∃ s ∈ D, ∃ p ∈ B, ∃ q ∈ W,
    kpair0_sat_l(x, s, p) ∧ fb_below_sat_l(B, R, z, q, p) ∧
    fb_cert_sat_l[φ.toBinarySchema] (ρ, B, R, z, D, s, q, W)⟫ via sep
  letₛ C := ⟪∀ x ∈ L, ∃ W ∈ C, ∃ s ∈ D, ∃ p ∈ B, ∃ q ∈ W,
    kpair0_sat_l(x, s, p) ∧ fb_below_sat_l(B, R, z, q, p) ∧
    fb_cert_sat_l[φ.toBinarySchema] (ρ, B, R, z, D, s, q, W)⟫
  letₛ W := ⟪⋃C⟫
  letₛ K := ⟪S ∈ W | Fb_support_d(B, S)⟫ via₀ kp
  letₛ J := ⟪⋃K⟫
  have sJ : Supp_d M B J := by
    intro s hs p hp
    obtain_dep ⟨S, kS, sS⟩ := (hJ s).mp hs
    have supp := (fb_support_iff_l M).mp ((hK S).mp kS).2
    obtain_dep ⟨w, b, c, hw, hb⟩ := supp s sS p hp
    exact ⟨w, b, c, (hJ w).mpr ⟨S, kS, hw⟩, hb⟩
  obtain_dep ⟨b, hb⟩ := g.inhabited
  letₛ I := ⟪{b}⟫
  letₛ τ := ⟪J ×ₖ I⟫
  have nτ : Name_d M B τ := name_adjoin_l M (KP.exists_pair kp) (KP.exists_union kp) sJ (fun p hp => by
    obtain_dep ⟨w, jw, c, ic, tag⟩ := (hτ p).mp hp
    exact ⟨w, c, tag, jw, ((hI c).mp ic).symm ▸ (g.proper b hb).1⟩)
  obtain_dep ⟨A', vA', _⟩ := val_exists_unique_l M wf like B U nτ
  let A₁ : (E).Domain := ⟨A', (read A').mpr ⟨τ, vA'⟩⟩
  refine ⟨A₁, fun x hx => ?_⟩
  obtain_dep ⟨s, _, sp, _, sx⟩ := (val_mem_l M tA).mp hx
  have sIn := (supp_entry_l M sD tD sp).1
  have truthEnv {w : M.Domain} {y : (E).Domain} (wy : Val_d M B U w y.val) :
      Val_env_d (fun t (x : (E).Domain) => Val_d M B U t x.val) ((ρ.push s).push w) ((η₀.push x).push y)
    | .bound i => Fin.cases wy (Fin.cases sx ha) i
    | .free _ => tA
  have readTruth (y : (E).Domain) :
      φ.toBinarySchema.denote η x y ↔ Formula.satisfies ((η₀.push x).push y) φ.code.erase :=
    BinarySchema.denote_iff φ.toBinarySchema η₀ x y
  have evaluate {w S F : M.Domain} {y : (E).Domain}
      (wS : M.mem w S) (sub : M.MemberSubset D S) (supp : Fb_support_d M B S)
      (tab : Fb_eq_table_d M B R z S F) (wy : Val_d M B U w y.val) :
      Eval_d M B R z U (Fb_code_d M B R z S F (fb_code_m φ.code.erase) ((ρ.push s).push w))
        (Formula.satisfies ((η₀.push x).push y) φ.code.erase) :=
    fb_delta_eval_l O kp sep g wf like empty ((fb_support_iff_l M).mp supp) tab
      φ.code.erase φ.toBinarySchema.code.closed φ.delta0 _ _
      (fun | .bound i => Fin.cases wS (Fin.cases (sub s sIn) (fun i => sub _ (aD i))) i | .free _ => by balance [sub])
      (truthEnv wy)
  obtain_dep ⟨y, xy⟩ := total x hx
  obtain_dep ⟨w, wy⟩ := (read y.val).mp y.property
  obtain_dep ⟨S, wS, sS⟩ := wy.elim fun _ h => h.1.1
  letₛ T := ⟪D ∪ S⟫
  have sT := fb_supp_union_l sD sS hT
  have sub : M.MemberSubset D T := fun d hd => (hT d).mpr (.inl hd)
  have wT : M.mem w T := (hT w).mpr (.inr wS)
  obtain_dep ⟨F, f⟩ := fb_eq_table_exists_l M kp sep (R := R) (z := z) sT
  have ev := evaluate wT sub ((fb_support_iff_l M).mpr sT) f wy
  obtain_dep ⟨r, hr, force⟩ := ev.2.mpr ((readTruth y).mp xy)
  let I₀ := kpair_interpretation_l M kp.1 (KP.exists_pair kp)
  letₛ Gq := ⟪q ∈ B | ∃ Z ∈ C, fb_cert_sat_l[φ.toBinarySchema] (ρ, B, R, z, D, s, q, Z)⟫ via sep
  obtain_dep ⟨q, hq, hqGq⟩ := g.meets r hr Gq (by
    intro p hp
    have pForce := ev.1.1 r p (g.proper r hr).1 hp force
    letₛ W₁ := ⟪{w, T}⟫
    letₛ W₂ := ⟪W₁ ∪ {F}⟫
    letₛ Z := ⟪W₂ ∪ {p}⟫
    obtain_dep ⟨x, tag⟩ := I₀.total s p
    have xL := (hL x).mpr ⟨(hP₀ x).mpr ⟨s, sIn, p, hp.1, tag⟩, Z, s, sIn, p, hp.1, p, (hZ p).mpr (.inr rfl), tag,
      below_refl_l O hp.1 hp.2.1, w, (hZ w).mpr (.inl ((hW₂ w).mpr (.inl ((hW₁ w).mpr (.inl rfl))))),
      T, (hZ T).mpr (.inl ((hW₂ T).mpr (.inl ((hW₁ T).mpr (.inr rfl))))),
      F, (hZ F).mpr (.inl ((hW₂ F).mpr (.inr rfl))), wT, sub, (fb_support_iff_l M).mpr sT, f,
      (fb_cons_env_eq_l ρ s w).symm ▸ pForce⟩
    obtain_dep ⟨Z, zC, check⟩ := hC x xL
    obtain_dep ⟨s', _, p', _, q, _, tag', qp, cert⟩ := check
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
    exact ⟨q, qp, (hGq q).mpr ⟨qp.1, Z, zC, cert⟩⟩)
  obtain_dep ⟨_, Z, zC, w, _, S, sZ, F, _, wS, sub, hS, hF, h⟩ := (hGq q).mp hqGq
  have sK := (hK S).mpr ⟨(hW S).mpr ⟨Z, zC, sZ⟩, hS⟩
  have wJ := (hJ w).mpr ⟨S, sK, wS⟩
  obtain_dep ⟨v, wv, _⟩ := val_exists_unique_l M wf like B U ⟨S, wS, (fb_support_iff_l M).mp hS⟩
  let y : (E).Domain := ⟨v, (read v).mpr ⟨w, wv⟩⟩
  obtain_dep ⟨c, tag⟩ := I₀.total w b
  exact ⟨y, (val_mem_l M vA').mpr ⟨w, b, ⟨c, tag, (hτ c).mpr ⟨w, wJ, b, (hI b).mpr rfl, tag⟩⟩, hb, wv⟩,
    (readTruth y).mpr ((evaluate wS sub hS hF wv).2.mp ⟨q, hq, fb_cons_env_eq_l ρ s w ▸ h⟩)⟩

end YesMetaZFC.Model.Forcing.Internal
