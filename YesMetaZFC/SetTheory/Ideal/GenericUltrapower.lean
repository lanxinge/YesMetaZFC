import YesMetaZFC.SetTheory.Ideal.PartitionSequence
import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.FunctionSeparation
import YesMetaZFC.Model.Forcing.CCC.Bounds
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.Model.Forcing.Iteration.Names.Generic
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinExtender

/-! # 泛型超幂良基性与 Precipitous 等价刻画

证明任意理想 `J` 的商偏序 `P(D)/J` 在 ZFC 下满足基本对称：
1. 任意 `P(D)/J`-泛型在中立扩张中诱导出一个关于旧幂集映射的相对超滤 `Rel_ultra_d`；
2. 若 `J` 满足 `Id_precipitous_d ω D J`，则任意地模型良基关系 `(X, R_X)` 在 `P(D)/J`
   泛型超幂及其关系商上仍内部良基（使用 `generic_decide_l`、稠密分割列与 `wf_no_desc_l`）；
3. 无需假设源模型外部可数或外部良基，在任意内部 ZFC 模型中建立等价定理：
   `Id_precipitous_d ω D J ↔ 全部序数 θ 的超幂关系均被 D 强迫内部良基`。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project Definitional.Project.FirstOrderSemantics InnerModel Model.Forcing.Internal
open YesMetaZFC.SetTheory.Internal (Rp_rel_d Rp_model_d)
universe u
variable {M : Structure.{u}}

private theorem eval_bound_eight_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 8)) (x : M.Domain) :
    (Term.bound 8 : Term (d + 9)).eval (ρ.push x) = (Term.bound 7 : Term (d + 8)).eval ρ := rfl

private theorem eval_bound_nine_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 9)) (x : M.Domain) :
    (Term.bound 9 : Term (d + 10)).eval (ρ.push x) = (Term.bound 8 : Term (d + 9)).eval ρ := rfl

private theorem eval_bound_ten_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 10)) (x : M.Domain) :
    (Term.bound 10 : Term (d + 11)).eval (ρ.push x) = (Term.bound 9 : Term (d + 10)).eval ρ := rfl

/-- 在真理想 `J` 的商偏序扩张中，泛型滤子的标准像构成关于旧幂集 `e(P_D)` 的相对超滤。 -/
theorem id_generic_rel_ultra_l {M : Structure.{u}} (hZF : M.Models ZF)
    {D J Q R_Q : M.Domain} (hId : Id_ideal_d D J) (hQ : Id_pos_carrier_d D J Q)
    (hR : ∀ p q, Entry_d M p q R_Q ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    {U : M.Domain → Prop} (hU : Generic_d M Q R_Q Q U)
    (e : M.Domain → (extension_l M hZF Q R_Q Q U).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ c, M.mem c a ∧ e c = y)
    {P_D : M.Domain} (hPD : M.IsPowerSetOf P_D D)
    {H : (extension_l M hZF Q R_Q Q U).Domain}
    (hH : ∀ y, (extension_l M hZF Q R_Q Q U).mem y H ↔ ∃ q, U q ∧ e q = y) :
    FilterZF.Rel_ultra_d (ℳ := extension_l M hZF Q R_Q Q U) (e D) (e P_D) H := by
  have hKP := ZF.modelsKP hZF
  let E := extension_l M hZF Q R_Q Q U
  have hmem {x y} : M.mem x y ↔ E.mem (e x) (e y) := (image_member_l e hi he).symm
  have hDQ : M.mem D Q := (hQ D).mpr ⟨fun _ h => h, hId.2⟩
  have hUD : U D := by
    obtain ⟨q₀, hq₀⟩ := hU.inhabited
    exact hU.upward q₀ D hq₀ hDQ ((hR q₀ D).mpr ⟨(hU.proper q₀ hq₀).1, hDQ, ((hQ q₀).mp (hU.proper q₀ hq₀).1).1⟩)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro A hA x hx
    obtain ⟨A₀, hA₀, rfl⟩ := (he P_D A).mp hA
    obtain ⟨a, ha, rfl⟩ := (he A₀ x).mp hx
    exact hmem.mp ((hPD A₀).mp hA₀ a ha)
  · exact (he P_D (e D)).mpr ⟨D, (hPD D).mpr fun _ h => h, rfl⟩
  · intro A hA
    obtain ⟨A₀, hA₀, rfl⟩ := (he P_D A).mp hA
    obtain ⟨C₀, hC₀⟩ := KP.difference_exists_d hKP A₀ D
    refine ⟨e C₀, (he P_D (e C₀)).mpr ⟨C₀, (hPD C₀).mpr fun x hx => ((hC₀ x).mp hx).1, rfl⟩,
      fun y => ⟨fun hy => ?_, fun ⟨hyD, hny⟩ => ?_⟩⟩
    · obtain ⟨x, hxC, rfl⟩ := (he C₀ y).mp hy
      have ⟨hxD, hnxA⟩ := (hC₀ x).mp hxC
      exact ⟨hmem.mp hxD, fun h => hnxA (hmem.mpr h)⟩
    · obtain ⟨x, hxD, rfl⟩ := (he D y).mp hyD
      exact hmem.mp ((hC₀ x).mpr ⟨hxD, fun hxA => hny (hmem.mp hxA)⟩)
  · intro A C hA hC
    obtain ⟨A₀, hA₀, rfl⟩ := (he P_D A).mp hA
    obtain ⟨C₀, hC₀, rfl⟩ := (he P_D C).mp hC
    obtain ⟨I₀, hI₀⟩ := KP.intersection_exists_d hKP A₀ C₀
    refine ⟨e I₀, (he P_D (e I₀)).mpr ⟨I₀, (hPD I₀).mpr fun x hx =>
        (hPD A₀).mp hA₀ x ((hI₀ x).mp hx).1, rfl⟩,
      fun y => ⟨fun hy => ?_, fun ⟨hyA, hyC⟩ => ?_⟩⟩
    · obtain ⟨x, hxI, rfl⟩ := (he I₀ y).mp hy
      have ⟨hxA, hxC⟩ := (hI₀ x).mp hxI
      exact ⟨hmem.mp hxA, hmem.mp hxC⟩
    · obtain ⟨x, hxA, rfl⟩ := (he A₀ y).mp hyA
      exact hmem.mp ((hI₀ x).mpr ⟨hxA, hmem.mpr hyC⟩)
  · intro A hA x hx
    obtain ⟨q, hqU, rfl⟩ := (hH A).mp hA
    obtain ⟨a, ha, rfl⟩ := (he q x).mp hx
    exact hmem.mp (((hQ q).mp (hU.proper q hqU).1).1 a ha)
  · exact (hH (e D)).mpr ⟨D, hUD, rfl⟩
  · intro A B hA hB
    obtain ⟨p, hpU, rfl⟩ := (hH A).mp hA
    obtain ⟨q, hqU, rfl⟩ := (hH B).mp hB
    obtain ⟨r, hrU, hrp, hrq⟩ := hU.directed p q hpU hqU
    refine ⟨e r, (hH (e r)).mpr ⟨r, hrU, rfl⟩, fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hxr, rfl⟩ := (he r y).mp hy
      exact hmem.mp (((hR r p).mp hrp).2.2 x hxr)
    · obtain ⟨x, hxr, rfl⟩ := (he r y).mp hy
      exact hmem.mp (((hR r q).mp hrq).2.2 x hxr)
  · intro A hA
    obtain ⟨q, hqU, rfl⟩ := (hH A).mp hA
    exact (he P_D (e q)).mpr ⟨q, (hPD q).mpr ((hQ q).mp (hU.proper q hqU).1).1, rfl⟩
  · intro A C hA hC hAC
    obtain ⟨q, hqU, rfl⟩ := (hH A).mp hA
    obtain ⟨C₀, hC₀PD, rfl⟩ := (he P_D C).mp hC
    have hqQ := (hU.proper q hqU).1
    have hC₀D : M.MemberSubset C₀ D := (hPD C₀).mp hC₀PD
    have hqC₀ : M.MemberSubset q C₀ := fun x hx => hmem.mpr (hAC (e x) (hmem.mp hx))
    have hC₀Q : M.MemberSubset C₀ D ∧ ¬ M.mem C₀ J := ⟨hC₀D, fun hCJ =>
      ((hQ q).mp hqQ).2 (hId.1.2.2.1 C₀ q hCJ hqC₀)⟩
    have hUC₀ : U C₀ := hU.upward q C₀ hqU ((hQ C₀).mpr hC₀Q) ((hR q C₀).mpr ⟨hqQ, (hQ C₀).mpr hC₀Q, hqC₀⟩)
    exact (hH (e C₀)).mpr ⟨C₀, hUC₀, rfl⟩
  · intro A hA
    obtain ⟨q, hqU, rfl⟩ := (hH A).mp hA
    have hqQ := (hU.proper q hqU).1
    have hqne : ∃ x, M.mem x q := Classical.byContradiction fun hn => by
      obtain ⟨o, ho, hoJ⟩ := hId.1.2.1
      have hqo : q = o := hZF.1.eq_of_same_members q o fun x => iff_of_false (fun hx => hn ⟨x, hx⟩) (ho x)
      exact ((hQ q).mp hqQ).2 (hqo ▸ hoJ)
    obtain ⟨x, hx⟩ := hqne
    exact ⟨e x, hmem.mp hx⟩
  · intro A C hA hC hdiff
    obtain ⟨A₀, hA₀, rfl⟩ := (he P_D A).mp hA
    obtain ⟨C₀, hC₀, rfl⟩ := (he P_D C).mp hC
    have hdiffM : ∀ x, M.mem x C₀ ↔ M.mem x D ∧ ¬ M.mem x A₀ := fun x =>
      ⟨fun hx => ⟨hmem.mpr ((hdiff (e x)).mp (hmem.mp hx)).1,
          fun hxA => ((hdiff (e x)).mp (hmem.mp hx)).2 (hmem.mp hxA)⟩,
        fun ⟨hxD, hnxA⟩ => hmem.mpr ((hdiff (e x)).mpr ⟨hmem.mp hxD, fun hxA => hnxA (hmem.mpr hxA)⟩)⟩
    have hdec := id_generic_decides_l (ZF.modelsKP hZF) hId hQ hR hU ((hPD A₀).mp hA₀) hdiffM
    by_cases hUA : U A₀
    · exact Or.inl ((hH (e A₀)).mpr ⟨A₀, hUA, rfl⟩)
    · exact Or.inr ((hH (e C₀)).mpr ⟨C₀, Classical.byContradiction fun hn => hUA (hdec.mpr hn), rfl⟩)

private set_predicate desc_witness_native_d / desc_witness_m (R_X f₁ f₂ x) in M satisfies desc_witness_native_sat_l :=
  ⟪∃ x4 x5, rd_entry0_sat_l(x, x4, f₁) ∧ rd_entry0_sat_l(x, x5, f₂) ∧ rd_entry0_sat_l(x5, x4, R_X)⟫

theorem desc_witness_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (R_X f₁ f₂ x : Term d) :
    Formula.satisfies ρ (desc_witness_m R_X f₁ f₂ x) ↔
      ∃ u v, Rd_entry_d (x.eval ρ) u (f₁.eval ρ) ∧
        Rd_entry_d (x.eval ρ) v (f₂.eval ρ) ∧ Rd_entry_d v u (R_X.eval ρ) := by
  simp only [desc_witness_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    rd_entry0_sat_l hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

private set_predicate bad_col_native_d / bad_col_m (Q R z b τ ω F_DX r) in M satisfies bad_col_native_sat_l :=
  ⟪∃ x8 ∈ ω,  ∃ x9 ∈ F_DX,  ∃ x10 ∈ F_DX, ¬ Formula.satisfies_extensionalEq_iff_eq(x9, x10) ∧
    value_sat_l(Q, R, z, b, τ, r, x8, x9) ∧ value_sat_l(Q, R, z, b, τ, r, x8, x10)⟫

private theorem bad_col_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (Q R z b τ ω F_DX r : Term d) :
    Formula.satisfies ρ (bad_col_m Q R z b τ ω F_DX r) ↔
      ∃ n, M.mem n (ω.eval ρ) ∧ ∃ f₁, M.mem f₁ (F_DX.eval ρ) ∧ ∃ f₂, M.mem f₂ (F_DX.eval ρ) ∧
        f₁ ≠ f₂ ∧ Value_d M (Q.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ) (τ.eval ρ) (r.eval ρ) n f₁ ∧
        Value_d M (Q.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ) (τ.eval ρ) (r.eval ρ) n f₂ := by
  simp only [bad_col_m, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hE, value_sat_l M hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

private set_predicate bad_miss_native_d / bad_miss_m (Q R z b τ ω F_DX r) in M satisfies bad_miss_native_sat_l :=
  ⟪∃ x8 ∈ ω,  ∀ x9, below_sat_l(Q, R, z, x9, r) → ∀ x10 ∈ F_DX, ¬ value_sat_l(Q, R, z, b, τ, x9, x8, x10)⟫

private theorem bad_miss_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (Q R z b τ ω F_DX r : Term d) :
    Formula.satisfies ρ (bad_miss_m Q R z b τ ω F_DX r) ↔
      ∃ n, M.mem n (ω.eval ρ) ∧ ∀ q, Below_d M (Q.eval ρ) (R.eval ρ) (z.eval ρ) q (r.eval ρ) →
        ∀ f, M.mem f (F_DX.eval ρ) →
          ¬ Value_d M (Q.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ) (τ.eval ρ) q n f := by
  simp only [bad_miss_m, Formula.satisfies_existsMem_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, below_sat_l M hE, Formula.satisfies_forallMem_iff,
    Formula.satisfies_neg_iff, value_sat_l M hE, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]

private set_predicate bad_desc_native_d / bad_desc_m (Q R z b τ ω F_DX J R_X r) in M satisfies bad_desc_native_sat_l :=
  ⟪∃ x10 ∈ ω,  ∃ x11 ∈ ω, Formula.satisfies_isSuccessor_iff(x11, x10) ∧ ∃ x12 ∈ F_DX, 
    ∃ x13 ∈ F_DX, value_sat_l(Q, R, z, b, τ, r, x10, x12) ∧ value_sat_l(Q, R, z, b, τ, r, x11, x13) ∧
    ∃ x14 ∈ J,  ∀ x15 ∈ r, desc_witness_sat_l(R_X, x12, x13, x15) → x15 ∈ x14⟫

private theorem bad_desc_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (Q R z b τ ω F_DX J R_X r : Term d) :
    Formula.satisfies ρ (bad_desc_m Q R z b τ ω F_DX J R_X r) ↔
      ∃ n, M.mem n (ω.eval ρ) ∧ ∃ m, M.mem m (ω.eval ρ) ∧ M.SuccessorOf m n ∧
        ∃ f₁, M.mem f₁ (F_DX.eval ρ) ∧ ∃ f₂, M.mem f₂ (F_DX.eval ρ) ∧
          Value_d M (Q.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ) (τ.eval ρ) (r.eval ρ) n f₁ ∧
          Value_d M (Q.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ) (τ.eval ρ) (r.eval ρ) m f₂ ∧
          ∃ Z, M.mem Z (J.eval ρ) ∧ ∀ x, M.mem x (r.eval ρ) →
            (∃ u v, Rd_entry_d x u f₁ ∧ Rd_entry_d x v f₂ ∧ Rd_entry_d v u (R_X.eval ρ)) →
            M.mem x Z := by
  simp only [bad_desc_m, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_isSuccessor_iff, value_sat_l M hE, Formula.satisfies_forallMem_iff,
    Formula.satisfies_imp_iff, desc_witness_sat_l hE, Formula.satisfies_mem_iff,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

private set_predicate Bad_d / bad_m (Q R z b τ ω F_DX J R_X r) in M :=
  ⟪bad_col_sat_l(Q, R, z, b, τ, ω, F_DX, r) ∨ bad_miss_sat_l(Q, R, z, b, τ, ω, F_DX, r) ∨
    bad_desc_sat_l(Q, R, z, b, τ, ω, F_DX, J, R_X, r)⟫

private set_predicate good_native_d / good_m (Q R z b τ ω F_DX R_X S n q) in M satisfies good_native_sat_l :=
  ⟪q ∈ Q ∧ q ⊆ S ∧ ∃ x11 ∈ F_DX, value_sat_l(Q, R, z, b, τ, q, n, x11) ∧
    ∀ x12 ∈ ω, Formula.satisfies_isSuccessor_iff(x12, n) →
    ∃ x13 ∈ F_DX, value_sat_l(Q, R, z, b, τ, q, x12, x13) ∧ ∀ x14 ∈ q, desc_witness_sat_l(R_X, x11, x13, x14)⟫

private theorem good_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (Q R z b τ ω F_DX R_X S n q : Term d) :
    Formula.satisfies ρ (good_m Q R z b τ ω F_DX R_X S n q) ↔
      M.mem (q.eval ρ) (Q.eval ρ) ∧ M.MemberSubset (q.eval ρ) (S.eval ρ) ∧
      ∃ f₁, M.mem f₁ (F_DX.eval ρ) ∧
        Value_d M (Q.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ) (τ.eval ρ) (q.eval ρ) (n.eval ρ) f₁ ∧
        ∀ m, M.mem m (ω.eval ρ) → M.SuccessorOf m (n.eval ρ) →
          ∃ f₂, M.mem f₂ (F_DX.eval ρ) ∧
            Value_d M (Q.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ) (τ.eval ρ) (q.eval ρ) m f₂ ∧
            ∀ x, M.mem x (q.eval ρ) →
              ∃ u v, Rd_entry_d x u f₁ ∧ Rd_entry_d x v f₂ ∧ Rd_entry_d v u (R_X.eval ρ) := by
  simp only [good_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_subset_iff, Formula.satisfies_existsMem_iff, value_sat_l M hE,
    Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, Formula.satisfies_isSuccessor_iff,
    desc_witness_sat_l hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

/-- 超幂关系 `Rp_rel_d` 在有界代表空间 `F_Dθ` 上的良基性一阶公式（参数 `F_Dθ, H, R_θ`）。 -/
private set_predicate rp_rel_dom_native_d / rp_rel_dom_m (H R f g) in M satisfies rp_rel_dom_native_sat_l :=
  ⟪∃ x4 ∈ H,  ∀ x5 ∈ x4,  ∃ x6 x7, rd_entry0_sat_l(x5, x6, f) ∧ rd_entry0_sat_l(x5, x7, g) ∧ rd_entry0_sat_l(x6, x7, R)⟫

private theorem rp_rel_dom_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (H R f g : Term d) :
    Formula.satisfies ρ (rp_rel_dom_m H R f g) ↔
      ∃ A, M.mem A (H.eval ρ) ∧ ∀ y, M.mem y A →
        ∃ u v, Rd_entry_d y u (f.eval ρ) ∧ Rd_entry_d y v (g.eval ρ) ∧ Rd_entry_d u v (R.eval ρ) := by
  simp only [rp_rel_dom_m, Formula.satisfies_existsMem_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

set_predicate ult_wf_native_d / ult_wf_m (F_Dθ H R_θ) in M satisfies ult_wf_native_sat_l :=
  ⟪∀ x3, x3 ⊆ F_Dθ → (∃ x4, x4 ∈ x3) → ∃ x5 ∈ x3,  ∀ x6 ∈ x3, ¬ rp_rel_dom_sat_l(H, R_θ, x6, x5)⟫

theorem ult_wf_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (F_Dθ H R_θ : Term d) :
    Formula.satisfies ρ (ult_wf_m F_Dθ H R_θ) ↔
      ∀ Y, M.MemberSubset Y (F_Dθ.eval ρ) → (∃ a, M.mem a Y) →
        ∃ a, M.mem a Y ∧ ∀ b, M.mem b Y →
          ¬ ∃ A, M.mem A (H.eval ρ) ∧ ∀ y, M.mem y A →
            ∃ u v, Rd_entry_d y u b ∧ Rd_entry_d y v a ∧ Rd_entry_d u v (R_θ.eval ρ) := by
  simp only [ult_wf_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_subset_iff, Formula.satisfies_exists_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_existsMem_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff,
    rp_rel_dom_sat_l hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

private set_predicate branch_val_native_d / branch_val_m (Q R b τ B_seq F_DX x₀ n u) in M satisfies branch_val_native_sat_l :=
  ⟪∃ x9, rd_entry0_sat_l(n, x9, B_seq) ∧ ∃ x10 ∈ F_DX, value_sat_l(Q, R, Q, b, τ, x9, n, x10) ∧
    rd_entry0_sat_l(x₀, u, x10)⟫

private theorem branch_val_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (Q R b τ B_seq F_DX x₀ n u : Term d) :
    Formula.satisfies ρ (branch_val_m Q R b τ B_seq F_DX x₀ n u) ↔
      ∃ A, Rd_entry_d (n.eval ρ) A (B_seq.eval ρ) ∧
        ∃ f, M.mem f (F_DX.eval ρ) ∧
          Value_d M (Q.eval ρ) (R.eval ρ) (Q.eval ρ) (b.eval ρ) (τ.eval ρ) A (n.eval ρ) f ∧
          Rd_entry_d (x₀.eval ρ) (u.eval ρ) f := by
  simp only [branch_val_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_existsMem_iff, rd_entry0_sat_l hE, value_sat_l M hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

/-- 内部良基关系 `Wf_rel_d` 的一阶公式表示（参数 `X, R`）。 -/
set_predicate wf_rel_native_d / wf_rel_m (X R) in M satisfies wf_rel_native_sat_l :=
  ⟪∀ x2, x2 ⊆ X → (∃ x3, x3 ∈ x2) → ∃ x4 ∈ x2,  ∀ x5 ∈ x2, ¬ rd_entry0_sat_l(x5, x4, R)⟫

theorem wf_rel_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d) (X R : Term d) :
    Formula.satisfies ρ (wf_rel_m X R) ↔ Wf_rel_d (X.eval ρ) (R.eval ρ) := by
  simp only [wf_rel_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_subset_iff, Formula.satisfies_exists_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_existsMem_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff,
    rd_entry0_sat_l hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

/-- 从实际名称的旧值判定构造逐层稠密族，并由 precipitous 分支在一个点上读出下降链。 -/
theorem id_named_descent_false_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν t, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) t ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) t ν A)
    {ω D J Q R_Q b τ_a X R_X F_DX : M.Domain}
    (hω : M.IsOmega ω) (hId : Id_ideal_d D J) (hPrec : Id_precipitous_d ω D J)
    (O : Cond_order_d M Q R_Q Q) (hQ : Id_pos_carrier_d D J Q)
    (hR : ∀ p q, Entry_d M p q R_Q ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    {U : M.Domain → Prop} (hU : Generic_d M Q R_Q Q U)
    (hw : Wf_rel_d X R_X) (hFDX : ∀ f, M.mem f F_DX → Fn0_d D X f)
    (total : ∀ n, M.mem n ω → ∃ f, M.mem f F_DX ∧ ∃ p, U p ∧ Value_d M Q R_Q Q b τ_a p n f)
    (single : ∀ n, M.mem n ω → ∀ f g, M.mem f F_DX → M.mem g F_DX →
      (∃ p, U p ∧ Value_d M Q R_Q Q b τ_a p n f) →
      (∃ p, U p ∧ Value_d M Q R_Q Q b τ_a p n g) → f = g)
    (descending : ∀ n m f g, M.mem n ω → M.mem m ω → M.SuccessorOf m n →
      M.mem f F_DX → M.mem g F_DX → (∃ p, U p ∧ Value_d M Q R_Q Q b τ_a p n f) →
      (∃ p, U p ∧ Value_d M Q R_Q Q b τ_a p m g) →
      ∃ q, U q ∧ ∀ x, M.mem x q → ∃ u v, Rd_entry_d x u f ∧ Rd_entry_d x v g ∧ Rd_entry_d v u R_X) :
    False := by
  classical
  let Bad (r : M.Domain) : Prop :=
    (∃ n, M.mem n ω ∧ ∃ f₁, M.mem f₁ F_DX ∧ ∃ f₂, M.mem f₂ F_DX ∧ f₁ ≠ f₂ ∧
      Value_d M Q R_Q Q b τ_a r n f₁ ∧ Value_d M Q R_Q Q b τ_a r n f₂) ∨
    (∃ n, M.mem n ω ∧ ∀ q, Below_d M Q R_Q Q q r → ∀ f, M.mem f F_DX →
      ¬ Value_d M Q R_Q Q b τ_a q n f) ∨
    (∃ n, M.mem n ω ∧ ∃ m, M.mem m ω ∧ M.SuccessorOf m n ∧
      ∃ f₁, M.mem f₁ F_DX ∧ ∃ f₂, M.mem f₂ F_DX ∧
        Value_d M Q R_Q Q b τ_a r n f₁ ∧ Value_d M Q R_Q Q b τ_a r m f₂ ∧
        ∃ Z, M.mem Z J ∧ ∀ x, M.mem x r →
          (∃ u v, Rd_entry_d x u f₁ ∧ Rd_entry_d x v f₂ ∧ Rd_entry_d v u R_X) → M.mem x Z)
  let ρBad : Env M 8 := (((((((⟨Fin.elim0, fun _ => Q⟩ : Env M 0).push Q).push R_Q).push
    b).push τ_a).push ω).push F_DX).push J |>.push R_X
  let φBad : UnarySchema 8 := {
    body := bad_m (.bound 8) (.bound 7) (.bound 8) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have hBadDef : Defined_d M Bad := ⟨8, φBad, ρBad, fun r => by
    simp only [UnarySchema.denote, φBad, ρBad, bad_m, Formula.satisfies_disj_iff,
      bad_col_sat_l kp.1, bad_miss_sat_l kp.1, bad_desc_sat_l kp.1,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
      Term.eval_bound_six_push, Term.eval_bound_seven_push, eval_bound_eight_push]
    rfl⟩
  have hnBad : ¬ ∃ r, U r ∧ Bad r := by
    rintro ⟨r,hr,hCol | hMiss | hDesc⟩
    · obtain ⟨n,hn,f,ff,g,gg,ne,vf,vg⟩ := hCol
      exact ne (single n hn f g ff gg ⟨r,hr,vf⟩ ⟨r,hr,vg⟩)
    · obtain ⟨n,hn,miss⟩ := hMiss
      obtain ⟨f,ff,p,hp,vf⟩ := total n hn
      obtain ⟨q,hq,qr,qp⟩ := hU.directed r p hr hp
      have qP := hU.proper q hq
      exact miss q ⟨qP.1,qP.2,qr⟩ f ff
        (value_lower_l O b τ_a n f p q (hU.proper p hp).1 ⟨qP.1,qP.2,qp⟩ vf)
    · obtain ⟨n,hn,m,hm,s,f,ff,g,gg,vf,vg,Z,zJ,sub⟩ := hDesc
      obtain ⟨q,hq,h⟩ := descending n m f g hn hm s ff gg ⟨r,hr,vf⟩ ⟨r,hr,vg⟩
      obtain ⟨t,ht,tr,tq⟩ := hU.directed r q hr hq
      have tZ : M.MemberSubset t Z := fun x hx => sub x (((hR t r).mp tr).2.2 x hx)
        (h x (((hR t q).mp tq).2.2 x hx))
      exact ((hQ t).mp (hU.proper t ht).1).2 (hId.1.2.2.1 Z t zJ tZ)
  obtain ⟨S, hUS, hNeg⟩ := (generic_decide_sep_l O kp.1 sep hU hBadDef).elim (fun h => False.elim (hnBad h)) id
  have hSQ := (hU.proper S hUS).1
  let Good (n q : M.Domain) : Prop :=
    M.mem q Q ∧ M.MemberSubset q S ∧
    ∃ f₁, M.mem f₁ F_DX ∧ Value_d M Q R_Q Q b τ_a q n f₁ ∧
      ∀ m, M.mem m ω → M.SuccessorOf m n → ∃ f₂, M.mem f₂ F_DX ∧
        Value_d M Q R_Q Q b τ_a q m f₂ ∧
        ∀ x, M.mem x q → ∃ u v, Rd_entry_d x u f₁ ∧ Rd_entry_d x v f₂ ∧ Rd_entry_d v u R_X
  have hGoodDef : ∀ n, M.mem n ω → ∃ E_n, ∀ q, M.mem q E_n ↔ Good n q := fun n _ => by
    let φEn : UnarySchema 9 := {
      body := good_m (.bound 9) (.bound 8) (.bound 9) (.bound 7) (.bound 6)
        (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    let ρEn : Env M 9 := ((((((((⟨Fin.elim0, fun _ => Q⟩ : Env M 0).push Q).push R_Q).push
      b).push τ_a).push ω).push F_DX).push R_X).push S |>.push n
    obtain ⟨E_n, hEn⟩ := sep φEn ρEn Q
    refine ⟨E_n, fun q => (hEn q).trans ⟨fun h => ?_, fun h => ⟨h.1, ?_⟩⟩⟩
    · have hsat : Formula.satisfies (ρEn.push q) φEn.body := h.2
      rw [good_sat_l kp.1] at hsat
      simpa only [ρEn, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
        Term.eval_bound_four_push, Term.eval_bound_five_push, Term.eval_bound_six_push,
        Term.eval_bound_seven_push, eval_bound_eight_push, eval_bound_nine_push] using hsat
    · rw [show Formula.satisfies (ρEn.push q) φEn.body ↔ Good n q by
        simp only [φEn, ρEn, good_sat_l kp.1, Definitional.Term.eval_newest,
          Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
          Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
          Term.eval_bound_six_push, Term.eval_bound_seven_push, eval_bound_eight_push,
          eval_bound_nine_push]
        rfl]
      exact h
  have hDenseGood : ∀ n, M.mem n ω → ∀ E_n, (∀ q, M.mem q E_n ↔ Good n q) →
      Dense_d M Q R_Q Q (fun q => M.mem q E_n) S := fun n hn E_n specE r hrS => by
    have ⟨r₁, hr₁r, f₁, hf₁, hv₁⟩ : ∃ q, Below_d M Q R_Q Q q r ∧ ∃ f, M.mem f F_DX ∧
        Value_d M Q R_Q Q b τ_a q n f := Classical.byContradiction fun h =>
      hNeg r hrS (Or.inr (Or.inl ⟨n, hn, fun q hq f hf hv => h ⟨q, hq, f, hf, hv⟩⟩))
    have hr₁S : Below_d M Q R_Q Q r₁ S := below_trans_l O hSQ hr₁r hrS
    obtain ⟨m, hmn, hmω⟩ := hω.1.2 n hn
    have ⟨r₂, hr₂r₁, f₂, hf₂, hv₂⟩ : ∃ q, Below_d M Q R_Q Q q r₁ ∧ ∃ f, M.mem f F_DX ∧
        Value_d M Q R_Q Q b τ_a q m f := Classical.byContradiction fun h =>
      hNeg r₁ hr₁S (Or.inr (Or.inl ⟨m, hmω, fun q hq f hf hv => h ⟨q, hq, f, hf, hv⟩⟩))
    have hr₂S : Below_d M Q R_Q Q r₂ S := below_trans_l O hSQ hr₂r₁ hr₁S
    have hv₁' : Value_d M Q R_Q Q b τ_a r₂ n f₁ := value_lower_l O b τ_a n f₁ r₁ r₂ hr₁r.1 hr₂r₁ hv₁
    let ρG : Env M 3 := ((⟨Fin.elim0, fun _ => R_X⟩ : Env M 0).push R_X).push f₁ |>.push f₂
    let φG : UnarySchema 3 := { body := desc_witness_m (.bound 3) (.bound 2) (.bound 1) .newest }
    obtain ⟨Z_good, hZ_good⟩ := sep φG ρG r₂
    have specZ x : M.mem x Z_good ↔ M.mem x r₂ ∧
        ∃ u v, Rd_entry_d x u f₁ ∧ Rd_entry_d x v f₂ ∧ Rd_entry_d v u R_X := by
      refine (hZ_good x).trans (and_congr_right fun _ => ?_)
      simp only [φG, ρG, desc_witness_sat_l kp.1, Definitional.Term.eval_newest,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push]
      rfl
    have hZsub : M.MemberSubset Z_good r₂ := fun x hx => ((specZ x).mp hx).1
    have hZD : M.MemberSubset Z_good D := fun x hx => ((hQ r₂).mp hr₂S.1).1 x (hZsub x hx)
    have hZNotJ : ¬ M.mem Z_good J := fun hZJ =>
      hNeg r₂ hr₂S (Or.inr (Or.inr ⟨n, hn, m, hmω, hmn, f₁, hf₁, f₂, hf₂, hv₁', hv₂, Z_good, hZJ,
        fun x hxr hxw => (specZ x).mpr ⟨hxr, hxw⟩⟩))
    have hZQ : M.mem Z_good Q := (hQ Z_good).mpr ⟨hZD, hZNotJ⟩
    have hZneQ : Z_good ≠ Q := fun he => KP.mem_irrefl_d kp Q (he ▸ hZQ)
    have hZbelow_r₂ : Below_d M Q R_Q Q Z_good r₂ :=
      ⟨hZQ, hZneQ, (hR Z_good r₂).mpr ⟨hZQ, hr₂S.1, hZsub⟩⟩
    have hZbelow_r : Below_d M Q R_Q Q Z_good r :=
      below_trans_l O hrS.1 hZbelow_r₂ (below_trans_l O hrS.1 hr₂r₁ hr₁r)
    have hZsubS : M.MemberSubset Z_good S := fun x hx =>
      ((hR Z_good S).mp (below_trans_l O hSQ hZbelow_r hrS).2.2).2.2 x hx
    refine ⟨Z_good, hZbelow_r, (specE Z_good).mpr ⟨hZQ, hZsubS, f₁, hf₁,
      value_lower_l O b τ_a n f₁ r₂ Z_good hr₂S.1 hZbelow_r₂ hv₁', fun m' _ hm'n => ?_⟩⟩
    have heqm : m' = m := kp.1.eq_of_same_members m' m fun z => (hm'n z).trans (hmn z).symm
    subst m'
    refine ⟨f₂, hf₂, value_lower_l O b τ_a m f₂ r₂ Z_good hr₂S.1 hZbelow_r₂ hv₂,
      fun x hx => ((specZ x).mp hx).2⟩
  obtain ⟨P_Q, hPQ⟩ := power Q
  let φEseq : BinarySchema 8 := {
    body := .forallE (.iff (.mem .newest (.bound 1))
      (good_m (.bound 10) (.bound 9) (.bound 10) (.bound 8) (.bound 7)
        (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest)) }
  let ρEseq : Env M 8 := (((((((⟨Fin.elim0, fun _ => Q⟩ : Env M 0).push Q).push R_Q).push
    b).push τ_a).push ω).push F_DX).push R_X |>.push S
  have hφEseq n E_n : φEseq.denote ρEseq n E_n ↔ ∀ q, M.mem q E_n ↔ Good n q := by
    simp only [BinarySchema.denote, φEseq, ρEseq, Formula.satisfies_forall_iff,
      Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, good_sat_l kp.1,
      Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
      Term.eval_bound_five_push, Term.eval_bound_six_push, Term.eval_bound_seven_push,
      eval_bound_eight_push, eval_bound_nine_push, eval_bound_ten_push]
    rfl
  obtain ⟨E_seq, hE_seq, readEseq⟩ := exists_setFunctionFromTo_sep_l kp sep φEseq ρEseq
    (X := ω) (Y := P_Q)
    (fun n hn => by
      obtain ⟨E_n, hEn⟩ := hGoodDef n hn
      exact ⟨E_n, (hφEseq n E_n).mpr hEn⟩)
    (fun n _ E₁ E₂ h₁ h₂ => kp.1.eq_of_same_members E₁ E₂ fun q =>
      ((hφEseq n E₁).mp h₁ q).trans ((hφEseq n E₂).mp h₂ q).symm)
    (fun n E_n _ h => (hPQ E_n).mpr fun q hq => ((hφEseq n E_n).mp h q).mp hq |>.1)
  obtain ⟨F,hSeqF,refines⟩ := id_part_seq_of_dense_l kp sep power enum hω hPQ hQ hSQ hE_seq (by
      intro n E hn ne B bQ bS
      have hE := (hφEseq n E).mp ((readEseq n E).mp ne).2
      have bS' := (id_below_iff_l kp hR hSQ).mpr ⟨bQ,bS⟩
      obtain ⟨a,ab,ae⟩ := hDenseGood n hn E hE B bS'
      exact ⟨a,ae,((id_below_iff_l kp hR bQ).mp ab).2⟩)
  have hGoodW n Wn A (hn : M.mem n ω) (hnWn : Rd_entry_d n Wn F) (ha : M.mem A Wn) : Good n A := by
    obtain ⟨E,_,ne⟩ := hE_seq.2.2 n hn
    exact ((hφEseq n E).mp ((readEseq n E).mp ne).2 A).mp (refines n Wn E hn hnWn ne A ha)
  obtain ⟨B_seq, hB_seq⟩ := hPrec S F hSeqF
  obtain ⟨x₀, hx₀B⟩ := hB_seq.2.2.2.2.2
  let ρD₀ : Env M 7 := ((((((⟨Fin.elim0, fun _ => Q⟩ : Env M 0).push Q).push R_Q).push b).push
    τ_a).push B_seq).push F_DX |>.push x₀
  let φD₀ : BinarySchema 7 := {
    body := branch_val_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest }
  have hφD₀ n u : φD₀.denote ρD₀ n u ↔
      ∃ A, Rd_entry_d n A B_seq ∧ ∃ f, M.mem f F_DX ∧
        Value_d M Q R_Q Q b τ_a A n f ∧ Rd_entry_d x₀ u f := by
    simp only [BinarySchema.denote, φD₀, ρD₀, branch_val_sat_l kp.1,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
      Term.eval_bound_six_push, Term.eval_bound_seven_push, eval_bound_eight_push]
    rfl
  have hBGood : ∀ n A, M.mem n ω → Rd_entry_d n A B_seq →
      Good n A ∧ M.mem A Q ∧ M.MemberSubset A S ∧ M.mem x₀ A := fun n A hn hnA => by
    obtain ⟨Wn, hnWn⟩ := hSeqF.2.2.1 n hn
    have hAWn : M.mem A Wn := hB_seq.2.2.2.1 n Wn A hn hnWn hnA
    have hg := hGoodW n Wn A hn hnWn hAWn
    refine ⟨hg, hg.1, hg.2.1, hx₀B n A hn hnA⟩
  obtain ⟨d₀, hd₀, readD₀⟩ := exists_setFunctionFromTo_sep_l kp sep φD₀ ρD₀
    (X := ω) (Y := X)
    (fun n hn => by
      obtain ⟨A, hnA⟩ := hB_seq.2.1 n hn
      obtain ⟨hgA, _, _, hx₀A⟩ := hBGood n A hn hnA
      obtain ⟨f₁, hf₁, hv₁, _⟩ := hgA.2.2
      have hf1fn := hFDX f₁ hf₁
      have hx₀D : M.mem x₀ D := ((hQ A).mp hgA.1).1 x₀ hx₀A
      obtain ⟨u, _, hx₀u⟩ := hf1fn.2.1 x₀ hx₀D
      exact ⟨u, (hφD₀ n u).mpr ⟨A, hnA, f₁, hf₁, hv₁, hx₀u⟩⟩)
    (fun n hn u₁ u₂ h₁ h₂ => by
      obtain ⟨A₁, hnA₁, f₁, hf₁, hv₁, hxf₁⟩ := (hφD₀ n u₁).mp h₁
      obtain ⟨A₂, hnA₂, f₂, hf₂, hv₂, hxf₂⟩ := (hφD₀ n u₂).mp h₂
      have hA12 : A₁ = A₂ := hB_seq.2.2.1 n A₁ A₂ hnA₁ hnA₂
      subst A₂
      obtain ⟨_, hAQ, hAS, hx₀A⟩ := hBGood n A₁ hn hnA₁
      have hAneQ : A₁ ≠ Q := fun he => KP.mem_irrefl_d kp Q (he ▸ hAQ)
      have hABel : Below_d M Q R_Q Q A₁ S := ⟨hAQ, hAneQ, (hR A₁ S).mpr ⟨hAQ, hSQ, hAS⟩⟩
      have hf12 : f₁ = f₂ := Classical.byContradiction fun hne =>
        hNeg A₁ hABel (Or.inl ⟨n, hn, f₁, hf₁, f₂, hf₂, hne, hv₁, hv₂⟩)
      subst f₂
      have hf1fn := hFDX f₁ hf₁
      have hx₀D : M.mem x₀ D := ((hQ A₁).mp hAQ).1 x₀ hx₀A
      exact hf1fn.2.2 x₀ hx₀D u₁ (hf1fn.bound_l hxf₁).2 u₂ (hf1fn.bound_l hxf₂).2 hxf₁ hxf₂)
    (fun n u hn h => by
      obtain ⟨A, hnA, f, hf, _, hxf⟩ := (hφD₀ n u).mp h
      exact ((hFDX f hf).bound_l hxf).2)
  have hd0fn : Fn0_d ω X d₀ := fn0_of_function_l kp hd₀
  have hdescD₀ : Wf_desc_d R_X d₀ := fun n m un um hmn hnun hmum => by
    obtain ⟨hnω, _⟩ := hd0fn.bound_l hnun
    obtain ⟨hmω, _⟩ := hd0fn.bound_l hmum
    obtain ⟨An, hnAn, fn, hfn, hvn, hxfn⟩ := (hφD₀ n un).mp ((readD₀ n un).mp hnun).2
    obtain ⟨Am, hmAm, fm, hfm, hvm, hxfm⟩ := (hφD₀ m um).mp ((readD₀ m um).mp hmum).2
    obtain ⟨hgAn, hAnQ, _, _⟩ := hBGood n An hnω hnAn
    obtain ⟨hgAm, hAmQ, hAmS, hx₀Am⟩ := hBGood m Am hmω hmAm
    have hAmSubAn : M.MemberSubset Am An := hB_seq.2.2.2.2.1 n m An Am hnω hmn hnAn hmAm
    have hAmneQ : Am ≠ Q := fun he => KP.mem_irrefl_d kp Q (he ▸ hAmQ)
    have hAmBelAn : Below_d M Q R_Q Q Am An := ⟨hAmQ, hAmneQ, (hR Am An).mpr ⟨hAmQ, hAnQ, hAmSubAn⟩⟩
    have hAmBelS : Below_d M Q R_Q Q Am S := ⟨hAmQ, hAmneQ, (hR Am S).mpr ⟨hAmQ, hSQ, hAmS⟩⟩
    obtain ⟨f₁, hf₁, hv₁, hstep⟩ := hgAn.2.2
    have hfn1 : fn = f₁ := Classical.byContradiction fun hne => by
      have hAnBelS : Below_d M Q R_Q Q An S :=
        ⟨hAnQ, fun he => KP.mem_irrefl_d kp Q (he ▸ hAnQ), (hR An S).mpr ⟨hAnQ, hSQ, hgAn.2.1⟩⟩
      exact hNeg An hAnBelS (Or.inl ⟨n, hnω, fn, hfn, f₁, hf₁, hne, hvn, hv₁⟩)
    subst f₁
    obtain ⟨f₂, hf₂, hv₂, hstep2⟩ := hstep m hmω hmn
    have hv₂' : Value_d M Q R_Q Q b τ_a Am m f₂ :=
      value_lower_l O b τ_a m f₂ An Am hAnQ hAmBelAn hv₂
    have hfm2 : fm = f₂ := Classical.byContradiction fun hne =>
      hNeg Am hAmBelS (Or.inl ⟨m, hmω, fm, hfm, f₂, hf₂, hne, hvm, hv₂'⟩)
    subst f₂
    obtain ⟨u, v, hxu, hxv, hvu⟩ := hstep2 x₀ (hAmSubAn x₀ hx₀Am)
    have hx₀D : M.mem x₀ D := ((hQ Am).mp hAmQ).1 x₀ hx₀Am
    have hu : u = un := (hFDX fn hfn).2.2 x₀ hx₀D u ((hFDX fn hfn).bound_l hxu).2
      un ((hFDX fn hfn).bound_l hxfn).2 hxu hxfn
    have hv : v = um := (hFDX fm hfm).2.2 x₀ hx₀D v ((hFDX fm hfm).bound_l hxv).2
      um ((hFDX fm hfm).bound_l hxfm).2 hxv hxfm
    exact hu ▸ hv ▸ hvu
  exact wf_no_desc_sep_l kp.1 sep hω hw hd0fn hdescD₀

/-- 实际良基弱源中，任一有界代表列的真实名称求值都不能见证泛型超幂下降。 -/
theorem id_named_val_descent_false_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν t, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) t ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) t ν A)
    (wf : _root_.WellFounded M.mem) {ω D J Q R b τ X T C : M.Domain}
    (hw : M.IsOmega ω) (ideal : Id_ideal_d D J) (prec : Id_precipitous_d ω D J)
    (O : Cond_order_d M Q R Q) (pos : Id_pos_carrier_d D J Q)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    {U : M.Domain → Prop} (gen : Generic_d M Q R Q U) (hb : U b)
    (well : Wf_rel_d X T) (pool : ∀ f, M.mem f C → Fn0_d D X f)
    {A : Model.SmallGraph.SG_set.{u}} (val : Val_d M Q U τ A) :
    let E := Model.SmallGraph.sg_structure.{u}
    let i := ground_map_l M wf
    Fn0_d (M := E) (i ω) (i C) A →
    (∀ n m f g, M.mem n ω → M.mem m ω → M.SuccessorOf m n →
      M.mem f C → M.mem g C → Rd_entry_d (M := E) (i n) (i f) A → Rd_entry_d (M := E) (i m) (i g) A →
      ∃ q, U q ∧ ∀ x, M.mem x q → ∃ y z, Rd_entry_d x y f ∧ Rd_entry_d x z g ∧ Rd_entry_d z y T) → False := by
  dsimp only
  intro fn desc
  let E := Model.SmallGraph.sg_structure.{u}
  let i := ground_map_l M wf
  have full a y : E.mem y (i a) ↔ ∃ x, M.mem x a ∧ i x = y := ground_map_full_l M wf a y
  have ii := ground_map_injective_l M wf kp.1
  have read n f := value_val_truth_l O kp sep wf gen hb val n f
  have mem {a b : M.Domain} : E.mem (i a) (i b) ↔ M.mem a b :=
    image_member_l (N := E) i ii full
  exact id_named_descent_false_l kp sep power enum hw ideal prec O pos order gen well pool (b := b) (τ_a := τ)
    (by
      intro n hn
      obtain ⟨y,hy,e⟩ := fn.2.1 (i n) (mem.mpr hn)
      obtain ⟨f,ff,rfl⟩ := (full C y).mp hy
      exact ⟨f,ff,(read n f).mpr e⟩)
    (by
      intro n hn f g ff gg hf hg
      exact ii (fn.2.2 (i n) (mem.mpr hn) (i f) (mem.mpr ff) (i g) (mem.mpr gg)
        ((read n f).mp hf) ((read n g).mp hg)))
    (fun n m f g hn hm s ff gg hf hg => desc n m f g hn hm s ff gg ((read n f).mp hf) ((read m g).mp hg))

/-- Precipitous 理想的商扩张对地模型任意内部良基关系的点态代表前商关系仍保持良基。 -/
theorem id_precipitous_rel_wf_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω D J Q R_Q b X R_X F_DX : M.Domain}
    (hω : M.IsOmega ω) (hId : Id_ideal_d D J) (hPrec : Id_precipitous_d ω D J)
    (O : Cond_order_d M Q R_Q Q) (hQ : Id_pos_carrier_d D J Q)
    (hR : ∀ p q, Entry_d M p q R_Q ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    {U : M.Domain → Prop} (hU : Generic_d M Q R_Q Q U) (hb : U b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) Q R_Q Q U).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ c, M.mem c a ∧ e c = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M Q R_Q Q U s (e a))
    (hw : Wf_rel_d X R_X) (hFDX : ∀ f, M.mem f F_DX ↔ Fn0_d D X f)
    {H P_rel : (extension_l M (ZFC.models_zf_l hZFC) Q R_Q Q U).Domain}
    (hH : ∀ y, (extension_l M (ZFC.models_zf_l hZFC) Q R_Q Q U).mem y H ↔ ∃ q, U q ∧ e q = y)
    (hPRel : ∀ f g, Rd_entry_d f g P_rel ↔
      (extension_l M (ZFC.models_zf_l hZFC) Q R_Q Q U).mem f (e F_DX) ∧
      (extension_l M (ZFC.models_zf_l hZFC) Q R_Q Q U).mem g (e F_DX) ∧
      Rp_rel_d (kpair_interpretation_l (extension_l M (ZFC.models_zf_l hZFC) Q R_Q Q U)
        (extension_ext_l O (ZFC.models_zf_l hZFC) hU)
        (internal_pair_l O (ZFC.models_zf_l hZFC) hU)) (e X) H (e R_X) f g) :
    Wf_rel_d (e F_DX) P_rel := by
  classical
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  let E := extension_l M hZF Q R_Q Q U
  have hEZFC := preserves_zfc_l O hZFC hU
  have hEZF := ZFC.models_zf_l hEZFC
  have hEKP := ZF.modelsKP hEZF
  let I_E := kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)
  have hωE := image_omega_l (hEN := hEZF.1) e hi he hZF (internal_foundation_l O hZF hU) hω
    (fun T => KP.difference_exists_d hEKP T (e ω))
  have hEDC := ZFC.dc_l I_E hEZFC hωE
  apply Classical.byContradiction
  intro hnwf
  have hfail : ¬ ∀ a, Fn0_d (e ω) (e F_DX) a → ¬ Wf_desc_d P_rel a := fun hall => hnwf
    (wf_of_no_desc_l hEZF hEDC hall)
  have ⟨a_E, haE, hdescE⟩ : ∃ a, Fn0_d (e ω) (e F_DX) a ∧ Wf_desc_d P_rel a :=
    Classical.byContradiction fun h => hfail fun a ha hd => h ⟨a, ha, hd⟩
  obtain ⟨τ_a, _, hτa_val⟩ := value_name_l (R := R_Q) (z := Q) (U := U) a_E
  have read n f := value_truth_l O hZF hU hb e he hv hτa_val n f
  exact id_named_descent_false_l hKP (ZF.separates_l hZF) (ZF.exists_powerSet hZF)
    (ZFC.ordinal_enum_l hZFC I) hω hId hPrec O hQ hR hU hw (fun f => (hFDX f).mp) (b := b) (τ_a := τ_a)
    (by
      intro n hn
      obtain ⟨y,hy,ey⟩ := haE.2.1 (e n) ((image_member_l e hi he).mpr hn)
      obtain ⟨f,ff,rfl⟩ := (he F_DX y).mp hy
      exact ⟨f,ff,(read n f).mpr ey⟩)
    (by
      intro n hn f g ff gg hf hg
      exact hi (haE.2.2 (e n) ((image_member_l e hi he).mpr hn) (e f)
        ((image_member_l e hi he).mpr ff) (e g) ((image_member_l e hi he).mpr gg)
        ((read n f).mp hf) ((read n g).mp hg)))
    (by
      intro n m f g _ _ s _ _ hf hg
      have ss := image_successor_l e hi he (hEN := hEZF.1) hZF.1 s
      have edge := hdescE (e n) (e m) (e f) (e g) ss ((read n f).mp hf) ((read m g).mp hg)
      obtain ⟨_,_,A,hA,hrel⟩ := (hPRel (e g) (e f)).mp edge
      obtain ⟨q,hq,rfl⟩ := (hH A).mp hA
      refine ⟨q,hq,fun x hx => ?_⟩
      obtain ⟨vE,vX,uE,uX,vf,uf,vu⟩ := hrel (e x) ((image_member_l e hi he).mpr hx)
      obtain ⟨v,_,rfl⟩ := (he X vE).mp vX
      obtain ⟨u,_,rfl⟩ := (he X uE).mp uX
      have pull a b F := (image_entry_iff_l e hi he (KP.exists_pair hKP) hEZF.1 a b F).mpr
      exact ⟨u,v,pull x u f uf,pull x v g vf,pull v u R_X (by
        obtain ⟨p,code,pr⟩ := vu
        exact ⟨p,code,pr⟩)⟩)

theorem id_precipitous_ultrapower_wf_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω D J Q R_Q b X R_X F_DX : M.Domain}
    (hω : M.IsOmega ω) (hId : Id_ideal_d D J) (hPrec : Id_precipitous_d ω D J)
    (O : Cond_order_d M Q R_Q Q) (hQ : Id_pos_carrier_d D J Q)
    (hR : ∀ p q, Entry_d M p q R_Q ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    {U : M.Domain → Prop} (hU : Generic_d M Q R_Q Q U) (hb : U b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) Q R_Q Q U).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ c, M.mem c a ∧ e c = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M Q R_Q Q U s (e a))
    (hw : Wf_rel_d X R_X) (hFDX : ∀ f, M.mem f F_DX ↔ Fn0_d D X f)
    {H c p C T : (extension_l M (ZFC.models_zf_l hZFC) Q R_Q Q U).Domain}
    (hH : ∀ y, (extension_l M (ZFC.models_zf_l hZFC) Q R_Q Q U).mem y H ↔ ∃ q, U q ∧ e q = y)
    (hMdl : Rp_model_d (kpair_interpretation_l (extension_l M (ZFC.models_zf_l hZFC) Q R_Q Q U)
        (extension_ext_l O (ZFC.models_zf_l hZFC) hU)
        (internal_pair_l O (ZFC.models_zf_l hZFC) hU))
      (e D) (e X) H (e R_X) c (e F_DX) p C T) :
    Wf_rel_d C T := by
  have hZF := ZFC.models_zf_l hZFC
  let E := extension_l M hZF Q R_Q Q U
  have hEZF := preserves_zf_l O hZF hU
  have hEKP := ZF.modelsKP hEZF
  let I_E := kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)
  let ρP : Env E 3 := (((⟨Fin.elim0, fun _ => e X⟩ : Env E 0).push (e X)).push H).push (e R_X)
  let φP : BinarySchema 3 := {
    body := YesMetaZFC.SetTheory.Internal.rp_rel_m (𝒞 := kpair_convention_l)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain ⟨P_rel, _, readP⟩ := ZF.exists_setRelationOn_of_denote hEZF I_E φP ρP (e F_DX)
  have hPRel : ∀ f g, Rd_entry_d f g P_rel ↔
      E.mem f (e F_DX) ∧ E.mem g (e F_DX) ∧ Rp_rel_d I_E (e X) H (e R_X) f g := fun f g => by
    refine (readP f g).trans ⟨fun ⟨hf, hg, hsat⟩ => ⟨hf, hg, ?_⟩, fun ⟨hf, hg, hrel⟩ => ⟨hf, hg, ?_⟩⟩
    · rw [BinarySchema.denote, YesMetaZFC.SetTheory.Internal.rp_rel_sat_l I_E hEZF.1] at hsat
      simpa only [ρP, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
        Term.eval_bound_four_push] using hsat
    · rw [BinarySchema.denote, YesMetaZFC.SetTheory.Internal.rp_rel_sat_l I_E hEZF.1]
      simpa only [ρP, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
        Term.eval_bound_four_push] using hrel
  have hPwf := id_precipitous_rel_wf_l hZFC hω hId hPrec O hQ hR hU hb e hi he hv hw hFDX hH hPRel
  have hpf : Fn0_d (e F_DX) C p := fn0_of_function_l hEKP hMdl.map.projection
  have hpr : ∀ B, E.mem B C → ∃ x, Rd_entry_d x B p := fun B hBC => by
    obtain ⟨x, hxp⟩ := (hMdl.map.range B).mp hBC
    exact ⟨x, hxp⟩
  refine (wf_quotient_l hEZF hpf hpr fun x y B D hxp hyp => ?_).mpr hPwf
  have hxf : E.mem x (e F_DX) := ((hMdl.map.classes x B).mp hxp).1
  have hyf : E.mem y (e F_DX) := ((hMdl.map.classes y D).mp hyp).1
  exact (hMdl.relation x y B D hxp hyp).trans
    ⟨fun h => (hPRel x y).mpr ⟨hxf, hyf, h⟩, fun h => ((hPRel x y).mp h).2.2⟩

/-- 在满足商序性质的条件中，`pos_order_rel_m` 编码 `hR`。 -/
set_predicate pos_order_rel_native_d / pos_order_rel_m (Q R_Q) in M satisfies pos_order_rel_native_sat_l :=
  ⟪∀ x2 x3, entry_sat_l(x2, x3, R_Q) ↔ x2 ∈ Q ∧ x3 ∈ Q ∧ x2 ⊆ x3⟫

theorem pos_order_rel_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (Q R_Q : Term d) :
    Formula.satisfies ρ (pos_order_rel_m Q R_Q) ↔
      ∀ p q, Entry_d M p q (R_Q.eval ρ) ↔
        M.mem p (Q.eval ρ) ∧ M.mem q (Q.eval ρ) ∧ M.MemberSubset p q := by
  simp only [pos_order_rel_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    entry_sat_l M hE, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_subset_iff, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

/-- 序数隶属关系表 `R_θ` 的一阶编码。 -/
set_predicate ord_mem_rel_native_d / ord_mem_rel_m (θ R_θ) in M satisfies ord_mem_rel_native_sat_l :=
  ⟪∀ x2 x3, rd_entry0_sat_l(x2, x3, R_θ) ↔ x2 ∈ θ ∧ x3 ∈ θ ∧ x2 ∈ x3⟫

theorem ord_mem_rel_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (θ R_θ : Term d) :
    Formula.satisfies ρ (ord_mem_rel_m θ R_θ) ↔
      ∀ u v, Rd_entry_d u v (R_θ.eval ρ) ↔
        M.mem u (θ.eval ρ) ∧ M.mem v (θ.eval ρ) ∧ M.mem u v := by
  simp only [ord_mem_rel_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    rd_entry0_sat_l hE, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

/-- 函数空间 `F_DX` 的一阶编码。 -/
set_predicate fn_space_native_d / fn_space_m (D X F_DX) in M satisfies fn_space_native_sat_l :=
  ⟪∀ x3, x3 ∈ F_DX ↔ fn0_sat_l(D, X, x3)⟫

theorem fn_space_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (D X F_DX : Term d) :
    Formula.satisfies ρ (fn_space_m D X F_DX) ↔
      ∀ f, M.mem f (F_DX.eval ρ) ↔ Fn0_d (D.eval ρ) (X.eval ρ) f := by
  simp only [fn_space_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, fn0_sat_l hE, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]

/-- 无分支分割秩定义域 `Dom_G` 的一阶编码。 -/
set_predicate dom_g_native_d / dom_g_m (ω F Dom_G) in M satisfies dom_g_native_sat_l :=
  ⟪∀ x3, x3 ∈ Dom_G ↔ ∃ x4 ∈ ω,  ∃ x5, rd_entry0_sat_l(x4, x5, F) ∧ ∃ x6 ∈ x5, KPair_d(x3, x4, x6)⟫

theorem dom_g_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (ω F Dom_G : Term d) :
    Formula.satisfies ρ (dom_g_m ω F Dom_G) ↔
      ∀ p, M.mem p (Dom_G.eval ρ) ↔ ∃ n A Wn,
        M.mem n (ω.eval ρ) ∧ Rd_entry_d n Wn (F.eval ρ) ∧ M.mem A Wn ∧ KPair_d M p n A := by
  simp only [dom_g_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, rd_entry0_sat_l hE, kpair_sat_l M hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact forall_congr' fun p => iff_congr Iff.rfl ⟨fun ⟨n, hn, Wn, hW, A, hAW, hkp⟩ =>
    ⟨n, A, Wn, hn, hW, hAW, hkp⟩, fun ⟨n, A, Wn, hn, hW, hAW, hkp⟩ =>
    ⟨n, hn, Wn, hW, A, hAW, hkp⟩⟩

private set_predicate fn_lt_on_native_d / fn_lt_on_m (B g₁ g₂) in M satisfies fn_lt_on_native_sat_l :=
  ⟪∀ x3 ∈ B,  ∀ x4 x5, rd_entry0_sat_l(x3, x4, g₁) → rd_entry0_sat_l(x3, x5, g₂) → x5 ∈ x4⟫

private theorem fn_lt_on_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (B g₁ g₂ : Term d) :
    Formula.satisfies ρ (fn_lt_on_m B g₁ g₂) ↔
      ∀ x, M.mem x (B.eval ρ) → ∀ y₁ y₂, Rd_entry_d x y₁ (g₁.eval ρ) →
        Rd_entry_d x y₂ (g₂.eval ρ) → M.mem y₂ y₁ := by
  simp only [fn_lt_on_m, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, rd_entry0_sat_l hE, Formula.satisfies_mem_iff,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

private set_predicate rank_branch_native_d / rank_branch_m (G n m Wn Wm) in M satisfies rank_branch_native_sat_l :=
  ⟪∀ x5 ∈ Wn,  ∀ x6 ∈ Wm, x6 ⊆ x5 → ∀ x7 x8, KPair_d(x7, n, x5) → KPair_d(x8, m, x6) →
    ∀ x9 x10, rd_entry0_sat_l(x7, x9, G) → rd_entry0_sat_l(x8, x10, G) → fn_lt_on_sat_l(x6, x9, x10)⟫

private theorem rank_branch_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (G n m Wn Wm : Term d) :
    Formula.satisfies ρ (rank_branch_m G n m Wn Wm) ↔
      ∀ A, M.mem A (Wn.eval ρ) → ∀ B, M.mem B (Wm.eval ρ) → M.MemberSubset B A →
        ∀ p q, KPair_d M p (n.eval ρ) A → KPair_d M q (m.eval ρ) B →
          ∀ g₁ g₂, Rd_entry_d p g₁ (G.eval ρ) → Rd_entry_d q g₂ (G.eval ρ) →
            ∀ x, M.mem x B → ∀ y₁ y₂, Rd_entry_d x y₁ g₁ → Rd_entry_d x y₂ g₂ → M.mem y₂ y₁ := by
  simp only [rank_branch_m, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_subset_iff, Formula.satisfies_forall_iff, kpair_sat_l M hE,
    rd_entry0_sat_l hE, fn_lt_on_sat_l hE, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]
  rfl

/-- 无分支秩函数 `G` 的逐步严格下降性质（对齐 `id_no_branch_rank_l` 结论）。 -/
def Rank_step_d {M : Structure.{u}} (ω F G : M.Domain) : Prop :=
  ∀ n m Wn Wm A B p q g₁ g₂,
    M.mem n ω → M.SuccessorOf m n → Rd_entry_d n Wn F → Rd_entry_d m Wm F →
    M.mem A Wn → M.mem B Wm → M.MemberSubset B A →
    KPair_d M p n A → KPair_d M q m B →
    Rd_entry_d p g₁ G → Rd_entry_d q g₂ G →
    ∀ x, M.mem x B → ∀ y₁ y₂, Rd_entry_d x y₁ g₁ → Rd_entry_d x y₂ g₂ → M.mem y₂ y₁

set_predicate rank_step_native_d / rank_step_m (ω F G) in M satisfies rank_step_native_sat_l :=
  ⟪∀ x3 ∈ ω,  ∀ x4, Formula.satisfies_isSuccessor_iff(x4, x3) → ∀ x5 x6, rd_entry0_sat_l(x3, x5, F) ∧
    rd_entry0_sat_l(x4, x6, F) → rank_branch_sat_l(G, x3, x4, x5, x6)⟫

theorem rank_step_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (ω F G : Term d) :
    Formula.satisfies ρ (rank_step_m ω F G) ↔ Rank_step_d (ω.eval ρ) (F.eval ρ) (G.eval ρ) := by
  simp only [rank_step_m, Rank_step_d, Formula.satisfies_forallMem_iff,
    Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_isSuccessor_iff,
    Formula.satisfies_conj_iff, rd_entry0_sat_l hE, rank_branch_sat_l hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun h n m Wn Wm A B p q g₁ g₂ hn hmn hnW hmW hAW hBW hBA hkp hkq hpg hqg =>
      h n hn m hmn Wn Wm ⟨hnW, hmW⟩ A hAW B hBW hBA p q hkp hkq g₁ g₂ hpg hqg,
    fun h n hn m hmn Wn Wm ⟨hnW, hmW⟩ A hAW B hBW hBA p q hkp hkq g₁ g₂ hpg hqg =>
      h n m Wn Wm A B p q g₁ g₂ hn hmn hnW hmW hAW hBW hBA hkp hkq hpg hqg⟩

private set_predicate ye_mem_native_d / ye_mem_m (ω F H_G G g) in M satisfies ye_mem_native_sat_l :=
  ⟪∃ x5 ∈ ω,  ∃ x6,  ∃ x7 ∈ x6,  ∃ x8, rd_entry0_sat_l(x5, x6, F) ∧ x7 ∈ H_G ∧ KPair_d(x8, x5, x7) ∧ rd_entry0_sat_l(x8, g, G)⟫

private theorem ye_mem_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (ω F H_G G g : Term d) :
    Formula.satisfies ρ (ye_mem_m ω F H_G G g) ↔
      ∃ n, M.mem n (ω.eval ρ) ∧ ∃ W A, M.mem A W ∧ ∃ p,
        Rd_entry_d n W (F.eval ρ) ∧ M.mem A (H_G.eval ρ) ∧
        KPair_d M p n A ∧ Rd_entry_d p (g.eval ρ) (G.eval ρ) := by
  simp only [ye_mem_m, Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, rd_entry0_sat_l hE, Formula.satisfies_mem_iff,
    kpair_sat_l M hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

/-- 在初等子模型 `A` 中反射原强迫关系 `Forces_d`。 -/
theorem forces_submodel_iff_l {M : Structure.{u}} (hZF : M.Models ZF)
    (A : Logic.FirstOrder.Substructure_m (model_l M)) (hA : A.Elementary_m)
    (hE : Extensional (reduct A.structure_m))
    {B' R' z' p' : (reduct A.structure_m).Domain} {n} (η : Env (reduct A.structure_m) n)
    {φ : Formula 1 n} (hφ : φ.FreeClosed) :
    Forces_d (reduct A.structure_m) B' R' z' φ η p' ↔
      Forces_d M B'.val R'.val z'.val φ (submodel_env_l A η) p'.val := by
  have h := submodel_formula_l A hA hZF.1 hE (force_code_m φ) (force_code_closed_l φ hφ)
    (fenv_l η B' R' z' p')
  simpa only [Forces_d, Code_d, fenv_l, submodel_env_push_l] using! h

/-- 在同一泛型 `U` 命中的上下两层分割块满足直接包含 `B ⊆ A`。 -/
theorem part_step_subset_l {M : Structure.{u}}
    {ω D J Q R_Q S F n m Wn Wm A B : M.Domain}
    (hQ : Id_pos_carrier_d D J Q)
    (hR : ∀ p q, Entry_d M p q R_Q ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    {U : M.Domain → Prop} (hU : Generic_d M Q R_Q Q U)
    (hSeq : Id_part_seq_d ω D J S F)
    (hnω : M.mem n ω) (hmn : M.SuccessorOf m n)
    (hnWn : Rd_entry_d n Wn F) (hmWm : Rd_entry_d m Wm F)
    (hAWn : M.mem A Wn) (hBWm : M.mem B Wm) (hUA : U A) (hUB : U B) :
    M.MemberSubset B A := by
  obtain ⟨r, hUr, hrA, hrB⟩ := hU.directed A B hUA hUB
  have hrQ := (hU.proper r hUr).1
  obtain ⟨A', hA'Wn, hBA'⟩ := hSeq.2.2.2.2.2 n m Wn Wm B hnω hmn hnWn hmWm hBWm
  have hrBsub : M.MemberSubset r B := ((hR r B).mp hrB).2.2
  have hAA' : A = A' := (hSeq.2.2.2.2.1 n Wn hnω hnWn).unique_parent_l
    ((hQ r).mp hrQ) hAWn hA'Wn ((hR r A).mp hrA).2.2 (fun x hx => hBA' x (hrBsub x hx))
  exact hAA' ▸ hBA'

/-- 任意真理想 J 满足 Precipitous 当且仅当对地模型每个序数 θ，D 强迫超幂隶属关系内部良基。 -/
theorem id_precipitous_iff_ultrapower_wf_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω D J Q R_Q : M.Domain} (hω : M.IsOmega ω) (hId : Id_ideal_d D J)
    (O : Cond_order_d M Q R_Q Q) (hQ : Id_pos_carrier_d D J Q)
    (hR : ∀ p q, Entry_d M p q R_Q ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q) :
    Id_precipitous_d ω D J ↔
      ∀ θ R_θ F_Dθ c_F c_R τ_G, M.IsOrdinal θ →
        (∀ u v, Rd_entry_d u v R_θ ↔ M.mem u θ ∧ M.mem v θ ∧ M.mem u v) →
        (∀ f, M.mem f F_Dθ ↔ Fn0_d D θ f) →
        Check_d M D F_Dθ c_F → Check_d M D R_θ c_R → Gname_d (M := M) Q D τ_G →
        Forces_d M Q R_Q Q (ult_wf_m (.bound 2) (.bound 1) (.bound 0))
          (((⟨Fin.elim0, fun _ => c_F⟩ : Env M 0).push c_F).push τ_G |>.push c_R) D := by
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hDQ : M.mem D Q := (hQ D).mpr ⟨fun _ h => h, hId.2⟩
  have hDneQ : D ≠ Q := fun he => KP.mem_irrefl_d hKP Q (he ▸ hDQ)
  let φUlt : Formula 1 3 := ult_wf_m (.bound 2) (.bound 1) (.bound 0)
  have hφUltClosed : φUlt.FreeClosed := ult_wf_m_freeClosed _ _ _ rfl rfl rfl
  constructor
  · intro hPrec θ R_θ F_Dθ c_F c_R τ_G hθ hRθ hFDθ hcF hcR hτG
    classical
    apply Classical.byContradiction
    intro hnFor
    let ρUlt : Env M 3 := (((⟨Fin.elim0, fun _ => c_F⟩ : Env M 0).push c_F).push τ_G).push c_R
    have hρUlt : ∀ t : Term 3, Name_d M Q (t.eval ρUlt) := fun t => by
      cases t with
      | free _ => exact check_name_l M (check_range_l M hZF) hDQ hcF
      | bound i =>
        match i with
        | ⟨0, _⟩ => exact check_name_l M (check_range_l M hZF) hDQ hcR
        | ⟨1, _⟩ => exact hτG.1
        | ⟨2, _⟩ => exact check_name_l M (check_range_l M hZF) hDQ hcF
    obtain ⟨r, hrBel, hNegFor⟩ :=
      regular_neg_witness_l (forces_regular_l O hZF φUlt ρUlt hρUlt) hDQ hDneQ hnFor
    have hrNeg : Forces_d M Q R_Q Q (.neg φUlt) ρUlt r := (forces_neg_l hZF.1 φUlt ρUlt r).mpr hNegFor
    let σ : Env M 12 := (⟨Fin.elim0, fun _ => ω⟩ : Env M 0).push ω |>.push D |>.push J |>.push
      Q |>.push R_Q |>.push θ |>.push R_θ |>.push F_Dθ |>.push c_F |>.push c_R |>.push τ_G |>.push r
    obtain ⟨A, hA, ha, hEN, enumN, henumN⟩ :=
      FirstOrderSemantics.countable_parameters_l M hZF.1 σ.bound
    let N := FirstOrderSemantics.reduct A.structure_m
    have hNZFC : N.Models ZFC := (FirstOrderSemantics.submodel_models_l A hA hZF.1 ZFC).mpr hZFC
    have hNZF : N.Models ZF := ZFC.models_zf_l hNZFC
    have hNKP := ZF.modelsKP hNZF
    have tr {d} (φ : Formula 1 d) (hφ : φ.FreeClosed) (δ : Env N d) :=
      FirstOrderSemantics.submodel_formula_l A hA hZF.1 hEN φ hφ δ
    let g (i : Fin 12) : N.Domain := ⟨σ.bound i, ha i⟩
    let ω' := g 11; let D' := g 10; let J' := g 9; let Q' := g 8; let R_Q' := g 7
    let θ' := g 6; let R_θ' := g 5; let F_Dθ' := g 4
    let c_F' := g 3; let c_R' := g 2; let τ_G' := g 1; let r' := g 0
    have hω' : N.IsOmega ω' := by
      let δ : Env N 1 := (⟨Fin.elim0, fun _ => ω'⟩ : Env N 0).push ω'
      exact (Formula.satisfies_isOmega_iff δ .newest).mp
        ((tr _ (Formula.isOmega_freeClosed _ rfl) δ).mpr
          ((Formula.satisfies_isOmega_iff (submodel_env_l A δ) .newest).mpr hω))
    have hId' : Id_ideal_d D' J' := by
      let δ : Env N 2 := ((⟨Fin.elim0, fun _ => D'⟩ : Env N 0).push D').push J'
      exact (id_ideal_sat_l δ (.bound 1) .newest).mp
        ((tr _ (id_ideal_m_freeClosed _ _ rfl rfl) δ).mpr
          ((id_ideal_sat_l (submodel_env_l A δ) (.bound 1) .newest).mpr hId))
    have hPrec' : Id_precipitous_d ω' D' J' := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => ω'⟩ : Env N 0).push ω').push D').push J'
      exact (id_precipitous_sat_l hEN δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (id_precipitous_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((id_precipitous_sat_l hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hPrec))
    have hO' : Cond_order_d N Q' R_Q' Q' := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => Q'⟩ : Env N 0).push Q').push R_Q').push Q'
      exact (cond_order_sat_l hEN δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (cond_order_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((cond_order_sat_l hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr O))
    have hQ' : Id_pos_carrier_d D' J' Q' := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => D'⟩ : Env N 0).push D').push J').push Q'
      exact (id_pos_carrier_sat_l δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (id_pos_carrier_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((id_pos_carrier_sat_l (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hQ))
    have hR' : ∀ p q, Entry_d N p q R_Q' ↔ N.mem p Q' ∧ N.mem q Q' ∧ N.MemberSubset p q := by
      let δ : Env N 2 := ((⟨Fin.elim0, fun _ => Q'⟩ : Env N 0).push Q').push R_Q'
      exact (pos_order_rel_sat_l hEN δ (.bound 1) .newest).mp
        ((tr _ (pos_order_rel_m_freeClosed _ _ rfl rfl) δ).mpr
          ((pos_order_rel_sat_l hZF.1 (submodel_env_l A δ) (.bound 1) .newest).mpr hR))
    have hw' : Wf_rel_d θ' R_θ' := by
      have hw : Wf_rel_d θ R_θ := fun Y hY hne => by
        obtain ⟨m, hmY, hmin⟩ := KP.mem_minimal_exists_d hKP hne
        exact ⟨m, hmY, fun y hy hrel => hmin y hy ((hRθ y m).mp hrel).2.2⟩
      let δ : Env N 2 := ((⟨Fin.elim0, fun _ => θ'⟩ : Env N 0).push θ').push R_θ'
      exact (wf_rel_sat_l hEN δ (.bound 1) .newest).mp
        ((tr _ (wf_rel_m_freeClosed _ _ rfl rfl) δ).mpr
          ((wf_rel_sat_l hZF.1 (submodel_env_l A δ) (.bound 1) .newest).mpr hw))
    have hFDθ' : ∀ f, N.mem f F_Dθ' ↔ Fn0_d D' θ' f := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => D'⟩ : Env N 0).push D').push θ').push F_Dθ'
      exact (fn_space_sat_l hEN δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (fn_space_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((fn_space_sat_l hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hFDθ))
    have hcF' : Check_d N D' F_Dθ' c_F' := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => D'⟩ : Env N 0).push D').push F_Dθ').push c_F'
      exact (check_sat_l N hEN δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (check_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((check_sat_l M hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hcF))
    have hcR' : Check_d N D' R_θ' c_R' := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => D'⟩ : Env N 0).push D').push R_θ').push c_R'
      exact (check_sat_l N hEN δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (check_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((check_sat_l M hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hcR))
    have hτG' : Gname_d (M := N) Q' D' τ_G' := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => Q'⟩ : Env N 0).push Q').push D').push τ_G'
      exact (gname_sat_l hEN δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (gname_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((gname_sat_l hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hτG))
    have hrBel' : Below_d N Q' R_Q' Q' r' D' := by
      let δ : Env N 5 := ((((⟨Fin.elim0, fun _ => Q'⟩ : Env N 0).push Q').push R_Q').push Q').push r' |>.push D'
      exact (below_sat_l N hEN δ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp
        ((tr _ (below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) δ).mpr
          ((below_sat_l M hZF.1 (submodel_env_l A δ) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mpr hrBel))
    let ρUlt' : Env N 3 := (((⟨Fin.elim0, fun _ => c_F'⟩ : Env N 0).push c_F').push τ_G').push c_R'
    have hρUlt' : ∀ t : Term 3, Name_d N Q' (t.eval ρUlt') := fun t => by
      have hD'Q' : N.mem D' Q' := (hQ' D').mpr ⟨fun _ h => h, hId'.2⟩
      cases t with
      | free _ => exact check_name_l N (check_range_l N hNZF) hD'Q' hcF'
      | bound i =>
        match i with
        | ⟨0, _⟩ => exact check_name_l N (check_range_l N hNZF) hD'Q' hcR'
        | ⟨1, _⟩ => exact hτG'.1
        | ⟨2, _⟩ => exact check_name_l N (check_range_l N hNZF) hD'Q' hcF'
    have hrNeg' : Forces_d N Q' R_Q' Q' (.neg φUlt) ρUlt' r' := by
      refine (forces_submodel_iff_l hZF A hA hEN ρUlt'
        (show Definitional.Formula.FreeClosed (.neg φUlt) from hφUltClosed)).mpr ?_
      refine (forces_env_l hZF.1 (.neg φUlt)
        (show Definitional.Formula.FreeClosed (.neg φUlt) from hφUltClosed)
        (submodel_env_l A ρUlt') ρUlt ?_ r).mpr hrNeg
      intro i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    obtain ⟨U, hU, hr'U⟩ := internal_generic_l hO' enumN henumN hrBel'.1 hrBel'.2.1
    have hD'Q' : N.mem D' Q' := (hQ' D').mpr ⟨fun _ h => h, hId'.2⟩
    have hUD' : U D' := hU.upward r' D' hr'U hD'Q' ((hR' r' D').mpr ⟨hrBel'.1, hD'Q',
      ((hR' r' D').mp hrBel'.2.2).2.2⟩)
    let E := extension_l N hNZF Q' R_Q' Q' U
    have hEZF := preserves_zf_l hO' hNZF hU
    let I_E := kpair_interpretation_l E (extension_ext_l hO' hNZF hU) (internal_pair_l hO' hNZF hU)
    obtain ⟨e, hv, he, hi⟩ := check_map_l hO' hNZF hU hUD'
    let η : Env E 3 := qenv_l hNZF ρUlt' hρUlt'
    have hη : Env_val_d (R := R_Q') (z := Q') (U := U) hNZF ρUlt' η := qenv_val_l hNZF ρUlt' hρUlt'
    have hnSat : ¬ Formula.satisfies η φUlt := (Formula.satisfies_neg_iff η φUlt).mp
      ((forcing_truth_l hO' hNZF hU (.neg φUlt) hφUltClosed ρUlt' η hη).mp ⟨r', hr'U, hrNeg'⟩)
    let H := η.bound 1
    have hFeq : (Term.bound 2 : Term 3).eval η = e F_Dθ' :=
      qval_unique_l ⟨hρUlt' (.bound 2), rfl⟩ (hv F_Dθ' c_F' hcF')
    have hReq : (Term.bound 0 : Term 3).eval η = e R_θ' :=
      qval_unique_l ⟨hρUlt' (.bound 0), rfl⟩ (hv R_θ' c_R' hcR')
    have hH : ∀ y, E.mem y H ↔ ∃ q, U q ∧ e q = y :=
      gname_value_l hNZF hO' hU hτG' ⟨hτG'.1, rfl⟩ e hv
    let ρP : Env E 3 := (((⟨Fin.elim0, fun _ => e θ'⟩ : Env E 0).push (e θ')).push H).push (e R_θ')
    let φP : BinarySchema 3 := {
      body := YesMetaZFC.SetTheory.Internal.rp_rel_m (𝒞 := kpair_convention_l)
        (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    obtain ⟨P_rel, _, readP⟩ := ZF.exists_setRelationOn_of_denote hEZF I_E φP ρP (e F_Dθ')
    have hPRel : ∀ f g, Rd_entry_d f g P_rel ↔
        E.mem f (e F_Dθ') ∧ E.mem g (e F_Dθ') ∧ Rp_rel_d I_E (e θ') H (e R_θ') f g := fun f g => by
      refine (readP f g).trans ⟨fun ⟨hf, hg, hsat⟩ => ⟨hf, hg, ?_⟩, fun ⟨hf, hg, hrel⟩ => ⟨hf, hg, ?_⟩⟩
      · rw [BinarySchema.denote, YesMetaZFC.SetTheory.Internal.rp_rel_sat_l I_E hEZF.1] at hsat
        simpa only [ρP, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
          Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
          Term.eval_bound_four_push] using hsat
      · rw [BinarySchema.denote, YesMetaZFC.SetTheory.Internal.rp_rel_sat_l I_E hEZF.1]
        simpa only [ρP, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
          Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
          Term.eval_bound_four_push] using hrel
    have hPwf := id_precipitous_rel_wf_l hNZFC hω' hId' hPrec' hO' hQ' hR' hU hUD' e hi he hv hw' hFDθ' hH hPRel
    apply hnSat
    rw [ult_wf_sat_l hEZF.1]
    simp only [hFeq, hReq]
    intro Y hYsub hYne
    have hmemE {x y} : N.mem x y ↔ E.mem (e x) (e y) := (image_member_l e hi he).symm
    obtain ⟨a, haY, hmin⟩ := hPwf Y hYsub hYne
    refine ⟨a, haY, fun b hbY ⟨A_E, hAE, hRel⟩ => hmin b hbY ((hPRel b a).mpr
      ⟨hYsub b hbY, hYsub a haY, A_E, hAE, fun y hyA => ?_⟩)⟩
    obtain ⟨u, v, hbu, hav, huv⟩ := hRel y hyA
    obtain ⟨fb, hfb, rfl⟩ := (he F_Dθ' b).mp (hYsub b hbY)
    obtain ⟨fa, hfa, rfl⟩ := (he F_Dθ' a).mp (hYsub a haY)
    obtain ⟨pb, hpbK, hpbF⟩ := hbu
    obtain ⟨pb₀, hpb₀F, rfl⟩ := (he fb pb).mp hpbF
    obtain ⟨xb₀, _, ub₀, hub₀, hkb₀⟩ := ((hFDθ' fb).mp hfb).1 pb₀ hpb₀F
    obtain ⟨_, rfl⟩ := kpair_injective_l E hpbK (image_kpair_l e he hkb₀)
    obtain ⟨pa, hpaK, hpaF⟩ := hav
    obtain ⟨pa₀, hpa₀F, rfl⟩ := (he fa pa).mp hpaF
    obtain ⟨xa₀, _, va₀, hva₀, hka₀⟩ := ((hFDθ' fa).mp hfa).1 pa₀ hpa₀F
    obtain ⟨_, rfl⟩ := kpair_injective_l E hpaK (image_kpair_l e he hka₀)
    exact ⟨e ub₀, hmemE.mp hub₀, e va₀, hmemE.mp hva₀, ⟨e pb₀, hpbK, hpbF⟩, ⟨e pa₀, hpaK, hpaF⟩, huv⟩
  · intro hall
    classical
    apply Classical.byContradiction
    intro hnPrec
    have ⟨S, F, hSeq, hNo⟩ : ∃ S F, Id_part_seq_d ω D J S F ∧ ¬ ∃ B, Id_part_branch_d ω F B :=
      Classical.byContradiction fun h => hnPrec fun S F hSeq =>
        Classical.byContradiction fun hB => h ⟨S, F, hSeq, hB⟩
    obtain ⟨θ, F_Dθ, Dom_G, G, hθ, hFDθ, hGfn, hDomG, hGstep⟩ :=
      id_no_branch_rank_l (ZFC.models_zfdc_l hZFC) hω hSeq hNo
    let φRθ : BinarySchema 1 := {
      body := .conj (.mem (.bound 1) (.bound 2)) (.conj (.mem .newest (.bound 2)) (.mem (.bound 1) .newest)) }
    let ρRθ : Env M 1 := (⟨Fin.elim0, fun _ => θ⟩ : Env M 0).push θ
    obtain ⟨R_θ, _, readRθ⟩ := ZF.exists_setRelationOn_of_denote hZF I φRθ ρRθ θ
    have hRθ : ∀ u v, Rd_entry_d u v R_θ ↔ M.mem u θ ∧ M.mem v θ ∧ M.mem u v := fun u v => by
      refine (readRθ u v).trans ⟨fun ⟨hu, hv, hs⟩ => ?_, fun ⟨hu, hv, huv⟩ => ⟨hu, hv, ?_⟩⟩
      · simpa only [BinarySchema.denote, φRθ, ρRθ, Formula.satisfies_conj_iff,
          Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
          Term.eval_bound_one_push, Term.eval_bound_two_push] using hs
      · simpa only [BinarySchema.denote, φRθ, ρRθ, Formula.satisfies_conj_iff,
          Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
          Term.eval_bound_one_push, Term.eval_bound_two_push] using ⟨hu, hv, huv⟩
    obtain ⟨c_F, hcF, _, _⟩ := zf_check_l M hZF hDQ F_Dθ
    obtain ⟨c_R, hcR, _, _⟩ := zf_check_l M hZF hDQ R_θ
    obtain ⟨τ_G, hτG⟩ := gname_exists_l hZF hDQ
    have hForD := hall θ R_θ F_Dθ c_F c_R τ_G hθ hRθ hFDθ hcF hcR hτG
    let ρUlt : Env M 3 := (((⟨Fin.elim0, fun _ => c_F⟩ : Env M 0).push c_F).push τ_G).push c_R
    let σ : Env M 15 := (⟨Fin.elim0, fun _ => ω⟩ : Env M 0).push ω |>.push D |>.push J |>.push
      Q |>.push R_Q |>.push S |>.push F |>.push θ |>.push R_θ |>.push F_Dθ |>.push
      Dom_G |>.push G |>.push c_F |>.push c_R |>.push τ_G
    obtain ⟨A, hA, ha, hEN, enumN, henumN⟩ :=
      FirstOrderSemantics.countable_parameters_l M hZF.1 σ.bound
    let N := FirstOrderSemantics.reduct A.structure_m
    have hNZFC : N.Models ZFC := (FirstOrderSemantics.submodel_models_l A hA hZF.1 ZFC).mpr hZFC
    have hNZF : N.Models ZF := ZFC.models_zf_l hNZFC
    have hNKP := ZF.modelsKP hNZF
    let I_N := kp_pair_l hNKP
    have tr {d} (φ : Formula 1 d) (hφ : φ.FreeClosed) (δ : Env N d) :=
      FirstOrderSemantics.submodel_formula_l A hA hZF.1 hEN φ hφ δ
    let g (i : Fin 15) : N.Domain := ⟨σ.bound i, ha i⟩
    let ω' := g 14; let D' := g 13; let J' := g 12; let Q' := g 11; let R_Q' := g 10
    let S' := g 9; let F' := g 8; let θ' := g 7; let R_θ' := g 6; let F_Dθ' := g 5
    let Dom_G' := g 4; let G' := g 3; let c_F' := g 2; let c_R' := g 1; let τ_G' := g 0
    have hω' : N.IsOmega ω' := by
      let δ : Env N 1 := (⟨Fin.elim0, fun _ => ω'⟩ : Env N 0).push ω'
      exact (Formula.satisfies_isOmega_iff δ .newest).mp
        ((tr _ (Formula.isOmega_freeClosed _ rfl) δ).mpr
          ((Formula.satisfies_isOmega_iff (submodel_env_l A δ) .newest).mpr hω))
    have hId' : Id_ideal_d D' J' := by
      let δ : Env N 2 := ((⟨Fin.elim0, fun _ => D'⟩ : Env N 0).push D').push J'
      exact (id_ideal_sat_l δ (.bound 1) .newest).mp
        ((tr _ (id_ideal_m_freeClosed _ _ rfl rfl) δ).mpr
          ((id_ideal_sat_l (submodel_env_l A δ) (.bound 1) .newest).mpr hId))
    have hO' : Cond_order_d N Q' R_Q' Q' := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => Q'⟩ : Env N 0).push Q').push R_Q').push Q'
      exact (cond_order_sat_l hEN δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (cond_order_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((cond_order_sat_l hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr O))
    have hQ' : Id_pos_carrier_d D' J' Q' := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => D'⟩ : Env N 0).push D').push J').push Q'
      exact (id_pos_carrier_sat_l δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (id_pos_carrier_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((id_pos_carrier_sat_l (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hQ))
    have hR' : ∀ p q, Entry_d N p q R_Q' ↔ N.mem p Q' ∧ N.mem q Q' ∧ N.MemberSubset p q := by
      let δ : Env N 2 := ((⟨Fin.elim0, fun _ => Q'⟩ : Env N 0).push Q').push R_Q'
      exact (pos_order_rel_sat_l hEN δ (.bound 1) .newest).mp
        ((tr _ (pos_order_rel_m_freeClosed _ _ rfl rfl) δ).mpr
          ((pos_order_rel_sat_l hZF.1 (submodel_env_l A δ) (.bound 1) .newest).mpr hR))
    have hSeq' : Id_part_seq_d ω' D' J' S' F' := by
      let δ : Env N 5 := ((((⟨Fin.elim0, fun _ => ω'⟩ : Env N 0).push ω').push D').push J').push S' |>.push F'
      exact (id_part_seq_sat_l hEN δ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp
        ((tr _ (id_part_seq_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) δ).mpr
          ((id_part_seq_sat_l hZF.1 (submodel_env_l A δ) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mpr hSeq))
    have hRθ' : ∀ u v, Rd_entry_d u v R_θ' ↔ N.mem u θ' ∧ N.mem v θ' ∧ N.mem u v := by
      let δ : Env N 2 := ((⟨Fin.elim0, fun _ => θ'⟩ : Env N 0).push θ').push R_θ'
      exact (ord_mem_rel_sat_l hEN δ (.bound 1) .newest).mp
        ((tr _ (ord_mem_rel_m_freeClosed _ _ rfl rfl) δ).mpr
          ((ord_mem_rel_sat_l hZF.1 (submodel_env_l A δ) (.bound 1) .newest).mpr hRθ))
    have hFDθ' : ∀ f, N.mem f F_Dθ' ↔ Fn0_d D' θ' f := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => D'⟩ : Env N 0).push D').push θ').push F_Dθ'
      exact (fn_space_sat_l hEN δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (fn_space_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((fn_space_sat_l hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hFDθ))
    have hGfn' : Fn0_d Dom_G' F_Dθ' G' := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => Dom_G'⟩ : Env N 0).push Dom_G').push F_Dθ').push G'
      exact (fn0_sat_l hEN δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (fn0_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((fn0_sat_l hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hGfn))
    have hDomG' : ∀ p, N.mem p Dom_G' ↔ ∃ n A Wn,
        N.mem n ω' ∧ Rd_entry_d n Wn F' ∧ N.mem A Wn ∧ KPair_d N p n A := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => ω'⟩ : Env N 0).push ω').push F').push Dom_G'
      exact (dom_g_sat_l hEN δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (dom_g_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((dom_g_sat_l hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hDomG))
    have hGstep' : Rank_step_d ω' F' G' := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => ω'⟩ : Env N 0).push ω').push F').push G'
      exact (rank_step_sat_l hEN δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (rank_step_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((rank_step_sat_l hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hGstep))
    have hcF' : Check_d N D' F_Dθ' c_F' := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => D'⟩ : Env N 0).push D').push F_Dθ').push c_F'
      exact (check_sat_l N hEN δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (check_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((check_sat_l M hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hcF))
    have hcR' : Check_d N D' R_θ' c_R' := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => D'⟩ : Env N 0).push D').push R_θ').push c_R'
      exact (check_sat_l N hEN δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (check_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((check_sat_l M hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hcR))
    have hτG' : Gname_d (M := N) Q' D' τ_G' := by
      let δ : Env N 3 := (((⟨Fin.elim0, fun _ => Q'⟩ : Env N 0).push Q').push D').push τ_G'
      exact (gname_sat_l hEN δ (.bound 2) (.bound 1) .newest).mp
        ((tr _ (gname_m_freeClosed _ _ _ rfl rfl rfl) δ).mpr
          ((gname_sat_l hZF.1 (submodel_env_l A δ) (.bound 2) (.bound 1) .newest).mpr hτG))
    let ρUlt' : Env N 3 := (((⟨Fin.elim0, fun _ => c_F'⟩ : Env N 0).push c_F').push τ_G').push c_R'
    have hD'Q' : N.mem D' Q' := (hQ' D').mpr ⟨fun _ h => h, hId'.2⟩
    have hρUlt' : ∀ t : Term 3, Name_d N Q' (t.eval ρUlt') := fun t => by
      cases t with
      | free _ => exact check_name_l N (check_range_l N hNZF) hD'Q' hcF'
      | bound i =>
        match i with
        | ⟨0, _⟩ => exact check_name_l N (check_range_l N hNZF) hD'Q' hcR'
        | ⟨1, _⟩ => exact hτG'.1
        | ⟨2, _⟩ => exact check_name_l N (check_range_l N hNZF) hD'Q' hcF'
    have hForD' : Forces_d N Q' R_Q' Q' φUlt ρUlt' D' := by
      refine (forces_submodel_iff_l hZF A hA hEN ρUlt' hφUltClosed).mpr ?_
      refine (forces_env_l hZF.1 φUlt hφUltClosed (submodel_env_l A ρUlt') ρUlt ?_ D).mpr hForD
      intro i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    have hS'Q' : N.mem S' Q' := (hQ' S').mpr hSeq'.1
    have hS'neQ' : S' ≠ Q' := fun he => KP.mem_irrefl_d hNKP Q' (he ▸ hS'Q')
    obtain ⟨U, hU, hUS'⟩ := internal_generic_l hO' enumN henumN hS'Q' hS'neQ'
    have hUD' : U D' := hU.upward S' D' hUS' hD'Q' ((hR' S' D').mpr ⟨hS'Q', hD'Q', hSeq'.1.1⟩)
    let E := extension_l N hNZF Q' R_Q' Q' U
    have hEZF := preserves_zf_l hO' hNZF hU
    have hEKP := ZF.modelsKP hEZF
    obtain ⟨e, hv, he, hi⟩ := check_map_l hO' hNZF hU hUD'
    have hmemE {x y} : N.mem x y ↔ E.mem (e x) (e y) := (image_member_l e hi he).symm
    let η : Env E 3 := qenv_l hNZF ρUlt' hρUlt'
    have hη : Env_val_d (R := R_Q') (z := Q') (U := U) hNZF ρUlt' η := qenv_val_l hNZF ρUlt' hρUlt'
    have hSatUlt : Formula.satisfies η φUlt :=
      (forcing_truth_l hO' hNZF hU φUlt hφUltClosed ρUlt' η hη).mp ⟨D', hUD', hForD'⟩
    let H := η.bound 1
    have hFeq : (Term.bound 2 : Term 3).eval η = e F_Dθ' :=
      qval_unique_l ⟨hρUlt' (.bound 2), rfl⟩ (hv F_Dθ' c_F' hcF')
    have hReq : (Term.bound 0 : Term 3).eval η = e R_θ' :=
      qval_unique_l ⟨hρUlt' (.bound 0), rfl⟩ (hv R_θ' c_R' hcR')
    have hH : ∀ y, E.mem y H ↔ ∃ q, U q ∧ e q = y :=
      gname_value_l hNZF hO' hU hτG' ⟨hτG'.1, rfl⟩ e hv
    rw [ult_wf_sat_l hEZF.1] at hSatUlt
    simp only [hFeq, hReq] at hSatUlt
    let φYE : UnarySchema 4 := {
      body := ye_mem_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    let ρYE : Env E 4 := (((⟨Fin.elim0, fun _ => e ω'⟩ : Env E 0).push (e ω')).push (e F')).push H |>.push (e G')
    obtain ⟨Y_E, hYE⟩ := ZF.separation_exists_d hEZF φYE ρYE (e F_Dθ')
    have specYE g : E.mem g Y_E ↔ E.mem g (e F_Dθ') ∧ ∃ n, E.mem n (e ω') ∧
        ∃ W A, E.mem A W ∧ ∃ p, Rd_entry_d n W (e F') ∧ E.mem A H ∧
          KPair_d E p n A ∧ Rd_entry_d p g (e G') := by
      refine (hYE g).trans (and_congr_right fun _ => ?_)
      simp only [φYE, ρYE, ye_mem_sat_l hEZF.1, Definitional.Term.eval_newest,
        Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
        Term.eval_bound_three_push, Term.eval_bound_four_push]
      rfl
    have hYE_mk : ∀ n Wn A p g₀, N.mem n ω' → Rd_entry_d n Wn F' → N.mem A Wn → U A →
        KPair_d N p n A → Rd_entry_d p g₀ G' → E.mem (e g₀) Y_E := fun n Wn A p g₀ hn hnW hAW hUA hkp hpg => by
      have hg₀F := (hGfn'.bound_l hpg).2
      refine (specYE (e g₀)).mpr ⟨hmemE.mp hg₀F, e n, hmemE.mp hn, e Wn, e A, hmemE.mp hAW, e p, ?_,
        (hH (e A)).mpr ⟨A, hUA, rfl⟩, image_kpair_l e he hkp, ?_⟩
      · obtain ⟨pr, hprK, hprF⟩ := hnW
        exact ⟨e pr, image_kpair_l e he hprK, hmemE.mp hprF⟩
      · obtain ⟨pr, hprK, hprG⟩ := hpg
        exact ⟨e pr, image_kpair_l e he hprK, hmemE.mp hprG⟩
    obtain ⟨o, _, hoω⟩ := hω'.1.1
    obtain ⟨Wo, hWo⟩ := hSeq'.2.2.1 o hoω
    obtain ⟨A₀, hA₀Wo, hUA₀, _⟩ :=
      id_generic_meets_part_l hNZF hQ' hR' hU hUS' (hSeq'.2.2.2.2.1 o Wo hoω hWo)
    obtain ⟨p₀, hp₀K⟩ := I_N.total o A₀
    have hp₀Dom : N.mem p₀ Dom_G' := (hDomG' p₀).mpr ⟨o, A₀, Wo, hoω, hWo, hA₀Wo, hp₀K⟩
    obtain ⟨g₀, _, hp₀g₀⟩ := hGfn'.2.1 p₀ hp₀Dom
    obtain ⟨a, haY, hmin⟩ := hSatUlt Y_E (fun g hg => ((specYE g).mp hg).1)
      ⟨e g₀, hYE_mk o Wo A₀ p₀ g₀ hoω hWo hA₀Wo hUA₀ hp₀K hp₀g₀⟩
    obtain ⟨haF, nE, hnE, WE, AE, hAEW, pE, hpnW, hAEH, hkpa, hpgG⟩ := (specYE a).mp haY
    obtain ⟨g₁, hg₁F, rfl⟩ := (he F_Dθ' a).mp haF
    obtain ⟨A₀', hUA, rfl⟩ := (hH AE).mp hAEH
    obtain ⟨pr, hprK, hprF⟩ := hpnW
    obtain ⟨pr₀, hpr₀F, rfl⟩ := (he F' pr).mp hprF
    obtain ⟨n, Wn, hnω, hkpr₀⟩ := hSeq'.2.1 pr₀ hpr₀F
    obtain ⟨hnEq, rfl⟩ := kpair_injective_l E hprK (image_kpair_l e he hkpr₀)
    have hAWn : N.mem A₀' Wn := hmemE.mpr hAEW
    have hnWn : Rd_entry_d n Wn F' := ⟨pr₀, hkpr₀, hpr₀F⟩
    obtain ⟨pN, hpNK⟩ := I_N.total n A₀'
    have hpEeq : pE = e pN := by
      refine kpair_unique_l E hEZF.1 ?_ (image_kpair_l e he hpNK)
      exact hnEq ▸ hkpa
    subst hpEeq
    have hpgN : Rd_entry_d pN g₁ G' :=
      (image_entry_iff_l e hi he (KP.exists_pair hNKP) hEZF.1 pN g₁ G').mpr hpgG
    obtain ⟨m, hmn, hmω⟩ := hω'.1.2 n hnω
    obtain ⟨Wm, hWm⟩ := hSeq'.2.2.1 m hmω
    obtain ⟨B, hBWm, hUB, _⟩ :=
      id_generic_meets_part_l hNZF hQ' hR' hU hUS' (hSeq'.2.2.2.2.1 m Wm hmω hWm)
    obtain ⟨qN, hqNK⟩ := I_N.total m B
    have hqNDom : N.mem qN Dom_G' := (hDomG' qN).mpr ⟨m, B, Wm, hmω, hWm, hBWm, hqNK⟩
    obtain ⟨g₂, _, hqg₂⟩ := hGfn'.2.1 qN hqNDom
    have hBA : N.MemberSubset B A₀' :=
      part_step_subset_l hQ' hR' hU hSeq' hnω hmn hnWn hWm hAWn hBWm hUA hUB
    refine hmin (e g₂) (hYE_mk m Wm B qN g₂ hmω hWm hBWm hUB hqNK hqg₂)
      ⟨e B, (hH (e B)).mpr ⟨B, hUB, rfl⟩, fun y hyB => ?_⟩
    obtain ⟨x, hxB, rfl⟩ := (he B y).mp hyB
    have hBQ' : N.mem B Q' := (hU.proper B hUB).1
    have hxD' : N.mem x D' := ((hQ' B).mp hBQ').1 x hxB
    have hg₂F := (hGfn'.bound_l hqg₂).2
    obtain ⟨y₁, hy₁θ, hxy₁⟩ := ((hFDθ' g₁).mp hg₁F).2.1 x hxD'
    obtain ⟨y₂, hy₂θ, hxy₂⟩ := ((hFDθ' g₂).mp hg₂F).2.1 x hxD'
    have hy₂₁ : N.mem y₂ y₁ :=
      hGstep' n m Wn Wm A₀' B pN qN g₁ g₂ hnω hmn hnWn hWm hAWn hBWm hBA hpNK hqNK hpgN hqg₂
        x hxB y₁ y₂ hxy₁ hxy₂
    have hry₂₁ : Rd_entry_d y₂ y₁ R_θ' := (hRθ' y₂ y₁).mpr ⟨hy₂θ, hy₁θ, hy₂₁⟩
    exact ⟨e y₂, e y₁,
      (image_entry_iff_l e hi he (KP.exists_pair hNKP) hEZF.1 x y₂ g₂).mp hxy₂,
      (image_entry_iff_l e hi he (KP.exists_pair hNKP) hEZF.1 x y₁ g₁).mp hxy₁,
      (image_entry_iff_l e hi he (KP.exists_pair hNKP) hEZF.1 y₂ y₁ R_θ').mp hry₂₁⟩

end YesMetaZFC.SetTheory.Ideal
