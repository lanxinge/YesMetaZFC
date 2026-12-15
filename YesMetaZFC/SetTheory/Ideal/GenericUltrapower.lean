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

/-- 在真理想 `J` 的商偏序扩张中，泛型滤子的标准像构成关于旧幂集 `e(P_D)` 的相对超滤。 -/
theoremₛ id_generic_rel_ultra_l {M : Structure.{u}} (hZF : M.Models ZF)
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
  refine_pack ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro A hA x hx
    obtain ⟨A₀, hA₀, rfl⟩ := (he P_D A).mp hA
    obtain ⟨a, ha, rfl⟩ := (he A₀ x).mp hx
    exact hmem.mp ((hPD A₀).mp hA₀ a ha)
  · exact (he P_D (e D)).mpr ⟨D, (hPD D).mpr fun _ h => h, rfl⟩
  · intro A hA
    obtain ⟨A₀, hA₀, rfl⟩ := (he P_D A).mp hA
    letₛ C₀ := ⟪z ∈ D | z ∉ A₀⟫
    refine_pack ⟨e C₀, (he P_D (e C₀)).mpr ⟨C₀, (hPD C₀).mpr fun x hx => ((hC₀ x).mp hx).1, rfl⟩,
      fun y => ⟨fun hy => ?_, fun ⟨hyD, hny⟩ => ?_⟩⟩
    · obtain ⟨x, hxC, rfl⟩ := (he C₀ y).mp hy
      have ⟨hxD, hnxA⟩ := (hC₀ x).mp hxC
      exact ⟨hmem.mp hxD, fun h => hnxA (hmem.mpr h)⟩
    · obtain ⟨x, hxD, rfl⟩ := (he D y).mp hyD
      exact hmem.mp ((hC₀ x).mpr ⟨hxD, fun hxA => hny (hmem.mp hxA)⟩)
  · intro A C hA hC
    obtain ⟨A₀, hA₀, rfl⟩ := (he P_D A).mp hA
    obtain ⟨C₀, hC₀, rfl⟩ := (he P_D C).mp hC
    letₛ I₀ := ⟪z ∈ A₀ | z ∈ C₀⟫
    refine_pack ⟨e I₀, (he P_D (e I₀)).mpr ⟨I₀, (hPD I₀).mpr fun x hx =>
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
    obtain_dep ⟨r, hrU, hrp, hrq⟩ := hU.directed p q hpU hqU
    refine_pack ⟨e r, (hH (e r)).mpr ⟨r, hrU, rfl⟩, fun y hy => ?_, fun y hy => ?_⟩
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
      obtain_dep ⟨o, ho, hoJ⟩ := hId.1.2.1
      have hqo : q = o := hZF.1.eq_of_same_members q o fun x => iff_of_false (fun hx => hn ⟨x, hx⟩) (ho x)
      exact ((hQ q).mp hqQ).2 (hqo ▸ hoJ)
    obtain_dep ⟨x, hx⟩ := hqne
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

private set_predicate Desc_witness_priv_d / desc_witness_priv_m (R_X f₁ f₂ x) in M :=
  ⟪∃ u v, rd_entry0_sat_l(x, u, f₁) ∧ rd_entry0_sat_l(x, v, f₂) ∧ rd_entry0_sat_l(v, u, R_X)⟫

noncomputable def desc_witness_m {d : Nat} (R_X f₁ f₂ x : Term d) : Formula 1 d :=
  desc_witness_priv_m R_X f₁ f₂ x

@[simp] theorem desc_witness_m_freeClosed {d : Nat} (R_X f₁ f₂ x : Term d)
    (hR : R_X.freeSupport = []) (hf₁ : f₁.freeSupport = [])
    (hf₂ : f₂.freeSupport = []) (hx : x.freeSupport = []) :
    Definitional.Formula.FreeClosed (desc_witness_m R_X f₁ f₂ x) :=
  desc_witness_priv_m_freeClosed R_X f₁ f₂ x hR hf₁ hf₂ hx

theoremₛ desc_witness_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (R_X f₁ f₂ x : Term d) :
    Formula.satisfies ρ (desc_witness_m R_X f₁ f₂ x) ↔
      ∃ u v, Rd_entry_d (x.eval ρ) u (f₁.eval ρ) ∧
        Rd_entry_d (x.eval ρ) v (f₂.eval ρ) ∧ Rd_entry_d v u (R_X.eval ρ) :=
  desc_witness_priv_sat_l hE ρ R_X f₁ f₂ x

private set_predicate Bad_col_d / bad_col_m (Q R b τ ω F_DX r) in M :=
  ⟪∃ n ∈ ω, ∃ f₁ ∈ F_DX, ∃ f₂ ∈ F_DX, ¬ Formula.satisfies_extensionalEq_iff_eq(f₁, f₂) ∧
    value_sat_l(Q, R, Q, b, τ, r, n, f₁) ∧ value_sat_l(Q, R, Q, b, τ, r, n, f₂)⟫

private set_predicate Bad_miss_d / bad_miss_m (Q R b τ ω F_DX r) in M :=
  ⟪∃ n ∈ ω, ∀ q, below_sat_l(Q, R, Q, q, r) → ∀ f ∈ F_DX, ¬ value_sat_l(Q, R, Q, b, τ, q, n, f)⟫

private set_predicate Bad_desc_d / bad_desc_m (Q R b τ ω F_DX J R_X r) in M :=
  ⟪∃ n ∈ ω, ∃ m ∈ ω, Formula.satisfies_isSuccessor_iff(m, n) ∧ ∃ f₁ ∈ F_DX, ∃ f₂ ∈ F_DX,
    value_sat_l(Q, R, Q, b, τ, r, n, f₁) ∧ value_sat_l(Q, R, Q, b, τ, r, m, f₂) ∧
    ∃ Z ∈ J, ∀ x ∈ r, desc_witness_sat_l(R_X, f₁, f₂, x) → x ∈ Z⟫

private set_predicate Id_bad_d / id_bad_m (Q R b τ ω F_DX J R_X r) in M :=
  ⟪Bad_col_d(Q, R, b, τ, ω, F_DX, r) ∨ Bad_miss_d(Q, R, b, τ, ω, F_DX, r) ∨
    Bad_desc_d(Q, R, b, τ, ω, F_DX, J, R_X, r)⟫

private set_predicate Id_good_d / id_good_m (Q R b τ ω F_DX R_X S n q) in M :=
  ⟪q ∈ Q ∧ q ⊆ S ∧ ∃ f₁ ∈ F_DX, value_sat_l(Q, R, Q, b, τ, q, n, f₁) ∧
    ∀ m ∈ ω, Formula.satisfies_isSuccessor_iff(m, n) →
    ∃ f₂ ∈ F_DX, value_sat_l(Q, R, Q, b, τ, q, m, f₂) ∧ ∀ x ∈ q, desc_witness_sat_l(R_X, f₁, f₂, x)⟫

private set_predicate Rp_rel_dom_d / rp_rel_dom_m (H R f g) in M :=
  ⟪∃ A ∈ H, ∀ y ∈ A, ∃ u v, rd_entry0_sat_l(y, u, f) ∧ rd_entry0_sat_l(y, v, g) ∧ rd_entry0_sat_l(u, v, R)⟫

private set_predicate Ult_wf_priv_d / ult_wf_priv_m (F_Dθ H R_θ) in M :=
  ⟪∀ Y, Y ⊆ F_Dθ → (∃ a, a ∈ Y) → ∃ a ∈ Y, ∀ b ∈ Y, ¬ Rp_rel_dom_d(H, R_θ, b, a)⟫

noncomputable def ult_wf_m {d : Nat} (F_Dθ H R_θ : Term d) : Formula 1 d :=
  ult_wf_priv_m F_Dθ H R_θ

theorem ult_wf_m_freeClosed {d : Nat} (F_Dθ H R_θ : Term d)
    (hF : F_Dθ.freeSupport = []) (hH : H.freeSupport = []) (hR : R_θ.freeSupport = []) :
    Definitional.Formula.FreeClosed (ult_wf_m F_Dθ H R_θ) :=
  ult_wf_priv_m_freeClosed F_Dθ H R_θ hF hH hR

theoremₛ ult_wf_sat_l {M} (hE) {d} (ρ)
    (F_Dθ H R_θ : Term d) :
    Formula.satisfies ρ (ult_wf_m F_Dθ H R_θ) ↔
      ∀ Y, M.MemberSubset Y (F_Dθ.eval ρ) → (∃ a, M.mem a Y) →
        ∃ a, M.mem a Y ∧ ∀ b, M.mem b Y →
          ¬ ∃ A, M.mem A (H.eval ρ) ∧ ∀ y, M.mem y A →
            ∃ u v, Rd_entry_d y u b ∧ Rd_entry_d y v a ∧ Rd_entry_d u v (R_θ.eval ρ) :=
  ult_wf_priv_sat_l hE ρ F_Dθ H R_θ

/-- 内部良基关系 `Wf_rel_d` 的一阶公式表示（参数 `X, R`）。 -/
set_predicate existing YesMetaZFC.SetTheory.Wf_rel_d / wf_rel_m (X R) in M satisfies wf_rel_sat_l :=
  ⟪∀ Y, Y ⊆ X → (∃ a, a ∈ Y) → ∃ a' ∈ Y, ∀ b ∈ Y, ¬ rd_entry0_sat_l(b, a', R)⟫

/-- 从实际名称的旧值判定构造逐层稠密族，并由 precipitous 分支在一个点上读出下降链。 -/
theoremₛ id_named_descent_false_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν t, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) t ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) t ν A)
    {ω D J Q R_Q b τ_a X R_X F_DX}
    (hω : M.IsOmega ω) (hId) (hPrec : Id_precipitous_d ω D J)
    (O : Cond_order_d M Q R_Q Q) (hQ hR)
    {U} (hU)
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
  let I := kp_pair_l kp
  letₛ D_dec := ⟪p ∈ Q |
    Id_bad_d(Q, R_Q, b, τ_a, ω, F_DX, J, R_X, p) ∨
    ∀ q, below_sat_l(Q, R_Q, Q, q, p) → ¬ Id_bad_d(Q, R_Q, b, τ_a, ω, F_DX, J, R_X, q)⟫ via sep
  have hnBad : ¬ ∃ r, U r ∧ Id_bad_d Q R_Q b τ_a ω F_DX J R_X r := by
    rintro ⟨r, hr, hCol | hMiss | hDesc⟩
    · obtain_dep ⟨n, hn, f, ff, g, gg, ne, vf, vg⟩ := hCol
      exact ne (single n hn f g ff gg ⟨r, hr, vf⟩ ⟨r, hr, vg⟩)
    · obtain_dep ⟨n, hn, miss⟩ := hMiss
      obtain_dep ⟨f, ff, p, hp, vf⟩ := total n hn
      obtain_dep ⟨q, hq, qr, qp⟩ := hU.directed r p hr hp
      have qP := hU.proper q hq
      exact miss q ⟨qP.1, qP.2, qr⟩ f ff
        (value_lower_l O b τ_a n f p q (hU.proper p hp).1 ⟨qP.1, qP.2, qp⟩ vf)
    · obtain_dep ⟨n, hn, m, hm, s, f, ff, g, gg, vf, vg, Z, zJ, sub⟩ := hDesc
      obtain_dep ⟨q, hq, h⟩ := descending n m f g hn hm s ff gg ⟨r, hr, vf⟩ ⟨r, hr, vg⟩
      obtain_dep ⟨t, ht, tr, tq⟩ := hU.directed r q hr hq
      have tZ : M.MemberSubset t Z := fun x hx => sub x (((hR t r).mp tr).2.2 x hx)
        (h x (((hR t q).mp tq).2.2 x hx))
      exact ((hQ t).mp (hU.proper t ht).1).2 (hId.1.2.2.1 Z t zJ tZ)
  obtain_dep ⟨p₀, hp₀⟩ := hU.inhabited
  obtain_dep ⟨S, hUS, hSD⟩ := hU.meets p₀ hp₀ D_dec (fun q hq => by
    by_cases h : ∃ r, Below_d M Q R_Q Q r q ∧ Id_bad_d Q R_Q b τ_a ω F_DX J R_X r
    · obtain_dep ⟨r, hr, hrBad⟩ := h
      exact ⟨r, hr, (hD_dec r).mpr ⟨hr.1, .inl hrBad⟩⟩
    · exact ⟨q, below_refl_l O hq.1 hq.2.1, (hD_dec q).mpr ⟨hq.1, .inr fun r hr hrBad => h ⟨r, hr, hrBad⟩⟩⟩)
  have hNeg : ∀ q, Below_d M Q R_Q Q q S → ¬ Id_bad_d Q R_Q b τ_a ω F_DX J R_X q :=
    (((hD_dec S).mp hSD).2).elim (fun h => False.elim (hnBad ⟨S, hUS, h⟩)) id
  have hSQ := (hU.proper S hUS).1
  have val_eq {A k f f'} (hABel : Below_d M Q R_Q Q A S) (hk : M.mem k ω)
      (hf : M.mem f F_DX) (hf' : M.mem f' F_DX)
      (hv : Value_d M Q R_Q Q b τ_a A k f) (hv' : Value_d M Q R_Q Q b τ_a A k f') : f = f' :=
    Classical.byContradiction fun hne => hNeg A hABel (.inl ⟨k, hk, f, hf, f', hf', hne, hv, hv'⟩)
  have hDenseGood : ∀ n, M.mem n ω → ∀ E_n,
      (∀ q, M.mem q E_n ↔ Id_good_d Q R_Q b τ_a ω F_DX R_X S n q) →
      Dense_d M Q R_Q Q (fun q => M.mem q E_n) S := fun n hn E_n specE r hrS => by
    have ⟨r₁, hr₁r, f₁, hf₁, hv₁⟩ : ∃ q, Below_d M Q R_Q Q q r ∧ ∃ f, M.mem f F_DX ∧
        Value_d M Q R_Q Q b τ_a q n f := Classical.byContradiction fun h =>
      hNeg r hrS (.inr (.inl ⟨n, hn, fun q hq f hf hv => h ⟨q, hq, f, hf, hv⟩⟩))
    have hr₁S : Below_d M Q R_Q Q r₁ S := by balance [below_trans_l]
    obtain_dep ⟨m, hmn, hmω⟩ := hω.1.2 n hn
    have ⟨r₂, hr₂r₁, f₂, hf₂, hv₂⟩ : ∃ q, Below_d M Q R_Q Q q r₁ ∧ ∃ f, M.mem f F_DX ∧
        Value_d M Q R_Q Q b τ_a q m f := Classical.byContradiction fun h =>
      hNeg r₁ hr₁S (.inr (.inl ⟨m, hmω, fun q hq f hf hv => h ⟨q, hq, f, hf, hv⟩⟩))
    have hr₂S : Below_d M Q R_Q Q r₂ S := by balance [below_trans_l]
    have hv₁' : Value_d M Q R_Q Q b τ_a r₂ n f₁ := by balance [value_lower_l, hr₁r.1]
    letₛ Z_good := ⟪x ∈ r₂ |
      ∃ u v, Rd_entry_d(x, u, f₁) ∧ Rd_entry_d(x, v, f₂) ∧ Rd_entry_d(v, u, R_X)⟫ via sep with specZ
    have hZsub : M.MemberSubset Z_good r₂ := fun x hx => ((specZ x).mp hx).1
    have hZD : M.MemberSubset Z_good D := fun x hx => ((hQ r₂).mp hr₂S.1).1 x (hZsub x hx)
    have hZNotJ : ¬ M.mem Z_good J := fun hZJ =>
      hNeg r₂ hr₂S (.inr (.inr ⟨n, hn, m, hmω, hmn, f₁, hf₁, f₂, hf₂, hv₁', hv₂, Z_good, hZJ,
        fun x hxr hxw => (specZ x).mpr ⟨hxr, hxw⟩⟩))
    have hZQ : M.mem Z_good Q := (hQ Z_good).mpr ⟨hZD, hZNotJ⟩
    have hZneQ : Z_good ≠ Q := fun he => KP.mem_irrefl_d kp Q (he ▸ hZQ)
    have hZbelow_r₂ : Below_d M Q R_Q Q Z_good r₂ :=
      ⟨hZQ, hZneQ, (hR Z_good r₂).mpr ⟨hZQ, hr₂S.1, hZsub⟩⟩
    have hZbelow_r : Below_d M Q R_Q Q Z_good r := by balance [below_trans_l, hrS.1]
    have hZsubS : M.MemberSubset Z_good S := fun x hx =>
      ((hR Z_good S).mp (below_trans_l O hSQ hZbelow_r hrS).2.2).2.2 x hx
    refine_pack ⟨Z_good, hZbelow_r, (specE Z_good).mpr ⟨hZQ, hZsubS, f₁, hf₁,
      by balance [value_lower_l, hr₂S.1], fun m' _ hm'n => ?_⟩⟩
    have heqm : m' = m := kp.1.eq_of_same_members m' m fun z => (hm'n z).trans (hmn z).symm
    subst m'
    refine_pack ⟨f₂, hf₂, by balance [value_lower_l, hr₂S.1],
      fun x hx => ((specZ x).mp hx).2⟩
  obtain_dep ⟨P_Q, hPQ⟩ := power Q
  letₛ (point) E_seq := ⟪n ∈ ω ↦ E_n ∈ P_Q | ∀ q, q ∈ E_n ↔ Id_good_d(Q, R_Q, b, τ_a, ω, F_DX, R_X, S, n, q)⟫ using I with hE_seq, readEseq
  case value =>
    intro n _
    letₛ E_n := ⟪q ∈ Q | Id_good_d(Q, R_Q, b, τ_a, ω, F_DX, R_X, S, n, q)⟫ via sep
    have specE q : M.mem q E_n ↔ Id_good_d Q R_Q b τ_a ω F_DX R_X S n q :=
      (hE_n q).trans ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    exact ⟨E_n, (hPQ E_n).mpr fun q hq => (specE q).mp hq |>.1, specE,
      fun E' hE' => kp.1.eq_of_same_members E_n E' fun q => (specE q).trans (hE' q).symm⟩
  obtain_dep ⟨F, hSeqF, refines⟩ := id_part_seq_of_dense_l kp sep power enum hω hPQ hQ hSQ hE_seq (by
      intro n E hn ne B bQ bS
      have hE := (readEseq n E).mp ne |>.2
      have bS' := (id_below_iff_l kp hR hSQ).mpr ⟨bQ, bS⟩
      obtain_dep ⟨a, ab, ae⟩ := hDenseGood n hn E hE B bS'
      exact ⟨a, ae, ((id_below_iff_l kp hR bQ).mp ab).2⟩)
  have hGoodW n Wn A (hn : M.mem n ω) (hnWn : Rd_entry_d n Wn F) (ha : M.mem A Wn) :
      Id_good_d Q R_Q b τ_a ω F_DX R_X S n A := by
    obtain_dep ⟨E, _, ne⟩ := hE_seq.2.2 n hn
    exact ((readEseq n E).mp ne |>.2 A).mp (refines n Wn E hn hnWn ne A ha)
  obtain_dep ⟨B_seq, hB_seq⟩ := hPrec S F hSeqF
  obtain ⟨x₀, hx₀B⟩ := hB_seq.2.2.2.2.2
  have hBGood : ∀ n A, M.mem n ω → Rd_entry_d n A B_seq →
      Id_good_d Q R_Q b τ_a ω F_DX R_X S n A ∧ M.mem A Q ∧ M.MemberSubset A S ∧ M.mem x₀ A := fun n A hn hnA => by
    obtain_dep ⟨Wn, hnWn⟩ := hSeqF.2.2.1 n hn
    have hAWn : M.mem A Wn := by balance [hB_seq.2.2.2.1]
    have hg := hGoodW n Wn A hn hnWn hAWn
    exact_pack ⟨hg, hg.1, hg.2.1, hx₀B n A hn hnA⟩
  letₛ (point) d₀ := ⟪n ∈ ω ↦ u ∈ X |
    ∃ A, Rd_entry_d(n, A, B_seq) ∧ ∃ f ∈ F_DX, Value_d(Q, R_Q, Q, b, τ_a, A, n, f) ∧ Rd_entry_d(x₀, u, f)⟫ using I with hd₀, readD₀
  case value =>
    intro n hn
    obtain_dep ⟨A, hnA⟩ := hB_seq.2.1 n hn
    obtain_dep ⟨hgA, hAQ, hAS, hx₀A⟩ := hBGood n A hn hnA
    obtain_dep ⟨f₁, hf₁, hv₁, _⟩ := hgA.2.2
    have hf1fn := hFDX f₁ hf₁
    have hx₀D : M.mem x₀ D := ((hQ A).mp hAQ).1 x₀ hx₀A
    obtain_dep ⟨u, huX, hx₀u⟩ := hf1fn.2.1 x₀ hx₀D
    refine_pack ⟨u, huX, ⟨A, hnA, f₁, hf₁, hv₁, hx₀u⟩, ?_⟩
    rintro u₂ ⟨A₂, hnA₂, f₂, hf₂, hv₂, hxf₂⟩
    have hA12 : A = A₂ := by balance [hB_seq.2.2.1]
    subst A₂
    have hABel : Below_d M Q R_Q Q A S := ⟨hAQ, fun he => KP.mem_irrefl_d kp Q (he ▸ hAQ), (hR A S).mpr ⟨hAQ, hSQ, hAS⟩⟩
    have hf12 : f₁ = f₂ := val_eq hABel hn hf₁ hf₂ hv₁ hv₂
    subst f₂
    balance [hf1fn.2.2, (hf1fn.bound_l hx₀u).2, (hf1fn.bound_l hxf₂).2]
  have hd0fn : Fn0_d ω X d₀ := fn0_of_function_l kp hd₀
  have hdescD₀ : Wf_desc_d R_X d₀ := fun n m un um hmn hnun hmum => by
    obtain ⟨hnω, _⟩ := hd0fn.bound_l hnun
    obtain ⟨hmω, _⟩ := hd0fn.bound_l hmum
    obtain_dep ⟨An, hnAn, fn, hfn, hvn, hxfn⟩ := ((readD₀ n un).mp hnun).2
    obtain_dep ⟨Am, hmAm, fm, hfm, hvm, hxfm⟩ := ((readD₀ m um).mp hmum).2
    obtain_dep ⟨hgAn, hAnQ, _, _⟩ := hBGood n An hnω hnAn
    obtain_dep ⟨hgAm, hAmQ, hAmS, hx₀Am⟩ := hBGood m Am hmω hmAm
    have hAmSubAn : M.MemberSubset Am An := by balance [hB_seq.2.2.2.2.1]
    have hAmneQ : Am ≠ Q := fun he => KP.mem_irrefl_d kp Q (he ▸ hAmQ)
    have hAmBelS : Below_d M Q R_Q Q Am S := ⟨hAmQ, hAmneQ, (hR Am S).mpr ⟨hAmQ, hSQ, hAmS⟩⟩
    obtain_dep ⟨f₁, hf₁, hv₁, hstep⟩ := hgAn.2.2
    have hAnBelS : Below_d M Q R_Q Q An S :=
      ⟨hAnQ, fun he => KP.mem_irrefl_d kp Q (he ▸ hAnQ), (hR An S).mpr ⟨hAnQ, hSQ, hgAn.2.1⟩⟩
    have hfn1 : fn = f₁ := val_eq hAnBelS hnω hfn hf₁ hvn hv₁
    subst f₁
    obtain_dep ⟨f₂, hf₂, hv₂, hstep2⟩ := hstep m hmω hmn
    have hAmBelAn : Below_d M Q R_Q Q Am An := ⟨hAmQ, hAmneQ, (hR Am An).mpr ⟨hAmQ, hAnQ, hAmSubAn⟩⟩
    have hv₂' : Value_d M Q R_Q Q b τ_a Am m f₂ := by balance [value_lower_l]
    have hfm2 : fm = f₂ := val_eq hAmBelS hmω hfm hf₂ hvm hv₂'
    subst f₂
    obtain_dep ⟨u, v, hxu, hxv, hvu⟩ := hstep2 x₀ (hAmSubAn x₀ hx₀Am)
    have hx₀D : M.mem x₀ D := ((hQ Am).mp hAmQ).1 x₀ hx₀Am
    have hu : u = un := (hFDX fn hfn).2.2 x₀ hx₀D u ((hFDX fn hfn).bound_l hxu).2
      un ((hFDX fn hfn).bound_l hxfn).2 hxu hxfn
    have hv : v = um := (hFDX fm hfm).2.2 x₀ hx₀D v ((hFDX fm hfm).bound_l hxv).2
      um ((hFDX fm hfm).bound_l hxfm).2 hxv hxfm
    exact hu ▸ hv ▸ hvu
  balance [wf_no_desc_sep_l, kp.1]

/-- 实际良基弱源中，任一有界代表列的真实名称求值都不能见证泛型超幂下降。 -/
theoremₛ id_named_val_descent_false_l (kp sep power enum)
    (wf : _root_.WellFounded M.mem) {ω D J Q R b τ X T C}
    (hw : M.IsOmega ω) (ideal : Id_ideal_d D J) (prec : Id_precipitous_d ω D J)
    (O : Cond_order_d M Q R Q) (pos : Id_pos_carrier_d D J Q)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    {U} (gen : Generic_d M Q R Q U) (hb : U b)
    (well : Wf_rel_d X T) (pool : ∀ f, M.mem f C → Fn0_d D X f)
    {A} (val : Val_d M Q U τ A) :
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
      obtain_dep ⟨y,hy,e⟩ := fn.2.1 (i n) (mem.mpr hn)
      obtain ⟨f,ff,rfl⟩ := (full C y).mp hy
      exact ⟨f,ff,(read n f).mpr e⟩)
    (by
      intro n hn f g ff gg hf hg
      exact ii (fn.2.2 (i n) (mem.mpr hn) (i f) (mem.mpr ff) (i g) (mem.mpr gg)
        ((read n f).mp hf) ((read n g).mp hg)))
    (fun n m f g hn hm s ff gg hf hg => desc n m f g hn hm s ff gg ((read n f).mp hf) ((read m g).mp hg))

/-- Precipitous 理想的商扩张对地模型任意内部良基关系的点态代表前商关系仍保持良基。 -/
theoremₛ id_precipitous_rel_wf_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω D J Q R_Q b X R_X F_DX : M.Domain}
    (hω hId hPrec O hQ hR)
    {U : M.Domain → Prop} (hU hb)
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
  have hωE := image_omega_kp_l e hi he hZF hEKP hω
  have hEDC := ZFC.dc_l I_E hEZFC hωE
  apply Classical.byContradiction
  intro hnwf
  have hfail : ¬ ∀ a, Fn0_d (e ω) (e F_DX) a → ¬ Wf_desc_d P_rel a := fun hall => hnwf
    (wf_of_no_desc_l hEZF hEDC hall)
  have ⟨a_E, haE, hdescE⟩ : ∃ a, Fn0_d (e ω) (e F_DX) a ∧ Wf_desc_d P_rel a :=
    Classical.byContradiction fun h => hfail fun a ha hd => h ⟨a, ha, hd⟩
  obtain_dep ⟨τ_a, _, hτa_val⟩ := value_name_l (R := R_Q) (z := Q) (U := U) a_E
  have read n f := value_truth_l O hZF hU hb e he hv hτa_val n f
  exact id_named_descent_false_l hKP (ZF.separates_l hZF) (ZF.exists_powerSet hZF)
    (ZFC.ordinal_enum_l hZFC I) hω hId hPrec O hQ hR hU hw (fun f => (hFDX f).mp) (b := b) (τ_a := τ_a)
    (by
      intro n hn
      obtain_dep ⟨y,hy,ey⟩ := haE.2.1 (e n) ((image_member_l e hi he).mpr hn)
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
      obtain_dep ⟨_,_,A,hA,hrel⟩ := (hPRel (e g) (e f)).mp edge
      obtain ⟨q,hq,rfl⟩ := (hH A).mp hA
      refine ⟨q,hq,fun x hx => ?_⟩
      obtain_dep ⟨vE,vX,uE,uX,vf,uf,vu⟩ := hrel (e x) ((image_member_l e hi he).mpr hx)
      obtain ⟨v,_,rfl⟩ := (he X vE).mp vX
      obtain ⟨u,_,rfl⟩ := (he X uE).mp uX
      have pull a b F := (image_entry_iff_l e hi he (KP.exists_pair hKP) hEZF.1 a b F).mpr
      exact ⟨u,v,pull x u f uf,pull x v g vf,pull v u R_X (by
        obtain_dep ⟨p,code,pr⟩ := vu
        exact ⟨p,code,pr⟩)⟩)

theoremₛ id_precipitous_ultrapower_wf_l {M} (hZFC)
    {ω D J Q R_Q b X R_X F_DX}
    (hω hId hPrec O hQ hR)
    {U} (hU hb e hi he hv)
    (hw : Wf_rel_d X R_X) (hFDX : ∀ f, M.mem f F_DX ↔ Fn0_d D X f)
    {H c p C T}
    (hH)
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
  letₛ P_rel := ⟪f, g ∈ (e F_DX) | Rp_rel_d(⌜e X⌝ₛ, H, ⌜e R_X⌝ₛ, f, g)⟫ using I_E with hP_rel, hPRel
  have hPwf := id_precipitous_rel_wf_l hZFC hω hId hPrec O hQ hR hU hb e hi he hv hw hFDX hH hPRel
  have hpf : Fn0_d (e F_DX) C p := fn0_of_function_l hEKP hMdl.map.projection
  have hpr : ∀ B, E.mem B C → ∃ x, Rd_entry_d x B p := fun B hBC => by
    balance via [hMdl.map.range]
  refine (wf_quotient_l hEZF hpf hpr fun x y B D hxp hyp => ?_).mpr hPwf
  have hxf : E.mem x (e F_DX) := ((hMdl.map.classes x B).mp hxp).1
  have hyf : E.mem y (e F_DX) := ((hMdl.map.classes y D).mp hyp).1
  exact (hMdl.relation x y B D hxp hyp).trans
    ⟨fun h => (hPRel x y).mpr ⟨hxf, hyf, h⟩, fun h => ((hPRel x y).mp h).2.2⟩

private set_predicate Pos_order_rel_priv_d / pos_order_rel_priv_m (Q R_Q) in M :=
  ⟪∀ p q, entry_sat_l(p, q, R_Q) ↔ p ∈ Q ∧ q ∈ Q ∧ p ⊆ q⟫

/-- 在满足商序性质的条件中，`pos_order_rel_m` 编码 `hR`。 -/
noncomputable def pos_order_rel_m {d : Nat} (Q R_Q : Term d) : Formula 1 d :=
  pos_order_rel_priv_m Q R_Q

theorem pos_order_rel_m_freeClosed {d : Nat} (Q R_Q : Term d)
    (hQ : Q.freeSupport = []) (hR : R_Q.freeSupport = []) :
    Definitional.Formula.FreeClosed (pos_order_rel_m Q R_Q) :=
  pos_order_rel_priv_m_freeClosed Q R_Q hQ hR

theoremₛ pos_order_rel_sat_l {M} (hE) {d} (ρ)
    (Q R_Q : Term d) :
    Formula.satisfies ρ (pos_order_rel_m Q R_Q) ↔
      ∀ p q, Entry_d M p q (R_Q.eval ρ) ↔
        M.mem p (Q.eval ρ) ∧ M.mem q (Q.eval ρ) ∧ M.MemberSubset p q :=
  pos_order_rel_priv_sat_l hE ρ Q R_Q

private set_predicate Ord_mem_rel_priv_d / ord_mem_rel_priv_m (θ R_θ) in M :=
  ⟪∀ u v, rd_entry0_sat_l(u, v, R_θ) ↔ u ∈ θ ∧ v ∈ θ ∧ u ∈ v⟫

/-- 序数隶属关系表 `R_θ` 的一阶编码。 -/
noncomputable def ord_mem_rel_m {d : Nat} (θ R_θ : Term d) : Formula 1 d :=
  ord_mem_rel_priv_m θ R_θ

theorem ord_mem_rel_m_freeClosed {d : Nat} (θ R_θ : Term d)
    (hθ : θ.freeSupport = []) (hR : R_θ.freeSupport = []) :
    Definitional.Formula.FreeClosed (ord_mem_rel_m θ R_θ) :=
  ord_mem_rel_priv_m_freeClosed θ R_θ hθ hR

theoremₛ ord_mem_rel_sat_l {M} (hE) {d} (ρ)
    (θ R_θ : Term d) :
    Formula.satisfies ρ (ord_mem_rel_m θ R_θ) ↔
      ∀ u v, Rd_entry_d u v (R_θ.eval ρ) ↔
        M.mem u (θ.eval ρ) ∧ M.mem v (θ.eval ρ) ∧ M.mem u v :=
  ord_mem_rel_priv_sat_l hE ρ θ R_θ

private set_predicate Fn_space_priv_d / fn_space_priv_m (D X F_DX) in M :=
  ⟪∀ f, f ∈ F_DX ↔ fn0_sat_l(D, X, f)⟫

/-- 函数空间 `F_DX` 的一阶编码。 -/
noncomputable def fn_space_m {d : Nat} (D X F_DX : Term d) : Formula 1 d :=
  fn_space_priv_m D X F_DX

theorem fn_space_m_freeClosed {d : Nat} (D X F_DX : Term d)
    (hD : D.freeSupport = []) (hX : X.freeSupport = []) (hF : F_DX.freeSupport = []) :
    Definitional.Formula.FreeClosed (fn_space_m D X F_DX) :=
  fn_space_priv_m_freeClosed D X F_DX hD hX hF

theoremₛ fn_space_sat_l {M} (hE) {d} (ρ)
    (D X F_DX : Term d) :
    Formula.satisfies ρ (fn_space_m D X F_DX) ↔
      ∀ f, M.mem f (F_DX.eval ρ) ↔ Fn0_d (D.eval ρ) (X.eval ρ) f :=
  fn_space_priv_sat_l hE ρ D X F_DX

private set_predicate Dom_g_priv_d / dom_g_priv_m (ω F Dom_G) in M :=
  ⟪∀ p, p ∈ Dom_G ↔ ∃ n ∈ ω, ∃ Wn, rd_entry0_sat_l(n, Wn, F) ∧ ∃ A ∈ Wn, KPair_d(p, n, A)⟫

/-- 无分支分割秩定义域 `Dom_G` 的一阶编码。 -/
noncomputable def dom_g_m {d : Nat} (ω F Dom_G : Term d) : Formula 1 d :=
  dom_g_priv_m ω F Dom_G

theorem dom_g_m_freeClosed {d : Nat} (ω F Dom_G : Term d)
    (hω : ω.freeSupport = []) (hF : F.freeSupport = []) (hDom : Dom_G.freeSupport = []) :
    Definitional.Formula.FreeClosed (dom_g_m ω F Dom_G) :=
  dom_g_priv_m_freeClosed ω F Dom_G hω hF hDom

theoremₛ dom_g_sat_l {M} (hE) {d} (ρ)
    (ω F Dom_G : Term d) :
    Formula.satisfies ρ (dom_g_m ω F Dom_G) ↔
      ∀ p, M.mem p (Dom_G.eval ρ) ↔ ∃ n A Wn,
        M.mem n (ω.eval ρ) ∧ Rd_entry_d n Wn (F.eval ρ) ∧ M.mem A Wn ∧ KPair_d M p n A :=
  (dom_g_priv_sat_l hE ρ ω F Dom_G).trans (forall_congr' fun _ => iff_congr Iff.rfl
    ⟨fun ⟨n, hn, Wn, hW, A, hAW, hkp⟩ => ⟨n, A, Wn, hn, hW, hAW, hkp⟩,
     fun ⟨n, A, Wn, hn, hW, hAW, hkp⟩ => ⟨n, hn, Wn, hW, A, hAW, hkp⟩⟩)

/-- 无分支秩函数 `G` 的逐步严格下降性质（对齐 `id_no_branch_rank_l` 结论）。 -/
noncomputable def Rank_step_d {M : Structure.{u}} (ω F G : M.Domain) : Prop :=
  ∀ n m Wn Wm A B p q g₁ g₂,
    M.mem n ω → M.SuccessorOf m n → Rd_entry_d n Wn F → Rd_entry_d m Wm F →
    M.mem A Wn → M.mem B Wm → M.MemberSubset B A →
    KPair_d M p n A → KPair_d M q m B →
    Rd_entry_d p g₁ G → Rd_entry_d q g₂ G →
    ∀ x, M.mem x B → ∀ y₁ y₂, Rd_entry_d x y₁ g₁ → Rd_entry_d x y₂ g₂ → M.mem y₂ y₁

set_predicate existing Rank_step_d / rank_step_m (ω F G) in M satisfies rank_step_sat_l :=
  ⟪∀ n m Wn Wm A B p q g₁ g₂, n ∈ ω → Formula.satisfies_isSuccessor_iff(m, n) →
    rd_entry0_sat_l(n, Wn, F) → rd_entry0_sat_l(m, Wm, F) →
    A ∈ Wn → B ∈ Wm → B ⊆ A → KPair_d(p, n, A) → KPair_d(q, m, B) →
    rd_entry0_sat_l(p, g₁, G) → rd_entry0_sat_l(q, g₂, G) →
    ∀ x ∈ B, ∀ y₁ y₂, rd_entry0_sat_l(x, y₁, g₁) → rd_entry0_sat_l(x, y₂, g₂) → y₂ ∈ y₁⟫

/-- 在初等子模型 `A` 中反射原强迫关系 `Forces_d`。 -/
theoremₛ forces_submodel_iff_l {M : Structure.{u}} (hZF)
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
theoremₛ part_step_subset_l {M}
    {ω D J Q R_Q S F n m Wn Wm A B}
    (hQ hR)
    {U} (hU)
    (hSeq : Id_part_seq_d ω D J S F)
    (hnω : M.mem n ω) (hmn : M.SuccessorOf m n)
    (hnWn : Rd_entry_d n Wn F) (hmWm : Rd_entry_d m Wm F)
    (hAWn : M.mem A Wn) (hBWm : M.mem B Wm) (hUA : U A) (hUB : U B) :
    M.MemberSubset B A := by
  obtain_dep ⟨r, hUr, hrA, hrB⟩ := hU.directed A B hUA hUB
  have hrQ := (hU.proper r hUr).1
  obtain_dep ⟨A', hA'Wn, hBA'⟩ := hSeq.2.2.2.2.2 n m Wn Wm B hnω hmn hnWn hmWm hBWm
  have hrBsub : M.MemberSubset r B := ((hR r B).mp hrB).2.2
  have hAA' : A = A' := (hSeq.2.2.2.2.1 n Wn hnω hnWn).unique_parent_l
    ((hQ r).mp hrQ) hAWn hA'Wn ((hR r A).mp hrA).2.2 (fun x hx => hBA' x (hrBsub x hx))
  exact hAA' ▸ hBA'

private theorem ult_env_names_l {M : Structure.{u}} (hZF : M.Models ZF) {Q D F R c_F c_R τ_G : M.Domain}
    (hDQ : M.mem D Q) (hcF : Check_d M D F c_F) (hcR : Check_d M D R c_R)
    (hτG : Gname_d (M := M) Q D τ_G) :
    ∀ t : Term 3, Name_d M Q (t.eval ((((⟨Fin.elim0, fun _ => c_F⟩ : Env M 0).push c_F).push τ_G).push c_R)) := by
  intro t
  cases t with
  | free _ => balance [check_name_l, check_range_l]
  | bound i =>
    match i with
    | ⟨0, _⟩ => balance [check_name_l, check_range_l]
    | ⟨1, _⟩ => exact hτG.1
    | ⟨2, _⟩ => balance [check_name_l, check_range_l]

private theorem forces_ult_submodel_l {M : Structure.{u}} (hZF : M.Models ZF)
    (A : Logic.FirstOrder.Substructure_m (model_l M)) (hA : A.Elementary_m)
    (hEN : Extensional (reduct A.structure_m))
    {Q R_Q c_F c_R τ_G r : (reduct A.structure_m).Domain} {φ : Formula 1 3}
    (hFor : Forces_d M Q.val R_Q.val Q.val φ
      ((((⟨Fin.elim0, fun _ => c_F.val⟩ : Env M 0).push c_F.val).push τ_G.val).push c_R.val) r.val)
    (hφ : φ.FreeClosed) :
    Forces_d (reduct A.structure_m) Q R_Q Q φ
      ((((⟨Fin.elim0, fun _ => c_F⟩ : Env _ 0).push c_F).push τ_G).push c_R) r := by
  refine (forces_submodel_iff_l hZF A hA hEN _ hφ).mpr ?_
  refine (forces_env_l hZF.1 φ hφ _ _ ?_ _).mpr hFor
  intro i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

section
local_alias "K" => ZF.modelsKP hZF
local_alias "I" => kp_pair_l K

/-- 任意真理想 J 满足 Precipitous 当且仅当对地模型每个序数 θ，D 强迫超幂隶属关系内部良基。 -/
theoremₛ id_precipitous_iff_ultrapower_wf_l {M} (hZFC)
    {ω D J Q R_Q} (hω hId O hQ hR) :
    Id_precipitous_d ω D J ↔
      ∀ θ R_θ F_Dθ c_F c_R τ_G, M.IsOrdinal θ →
        (∀ u v, Rd_entry_d u v R_θ ↔ M.mem u θ ∧ M.mem v θ ∧ M.mem u v) →
        (∀ f, M.mem f F_Dθ ↔ Fn0_d D θ f) →
        Check_d M D F_Dθ c_F → Check_d M D R_θ c_R → Gname_d (M := M) Q D τ_G →
        Forces_d M Q R_Q Q (ult_wf_m (.bound 2) (.bound 1) (.bound 0))
          (((⟨Fin.elim0, fun _ => c_F⟩ : Env M 0).push c_F).push τ_G |>.push c_R) D := by
  have hZF := ZFC.models_zf_l hZFC
  have hDQ : M.mem D Q := (hQ D).mpr ⟨fun _ h => h, hId.2⟩
  have hDneQ : D ≠ Q := fun he => KP.mem_irrefl_d K Q (he ▸ hDQ)
  let φUlt : Formula 1 3 := ult_wf_m (.bound 2) (.bound 1) (.bound 0)
  have hφUltClosed : φUlt.FreeClosed := ult_wf_m_freeClosed _ _ _ rfl rfl rfl
  constructor
  · intro hPrec θ R_θ F_Dθ c_F c_R τ_G hθ hRθ hFDθ hcF hcR hτG
    classical
    apply Classical.byContradiction
    intro hnFor
    let ρUlt : Env M 3 := (((⟨Fin.elim0, fun _ => c_F⟩ : Env M 0).push c_F).push τ_G).push c_R
    have hρUlt := ult_env_names_l hZF hDQ hcF hcR hτG
    obtain_dep ⟨r, hrBel, hNegFor⟩ :=
      regular_neg_witness_l (forces_regular_l O hZF φUlt ρUlt hρUlt) hDQ hDneQ hnFor
    have hrNeg : Forces_d M Q R_Q Q (.neg φUlt) ρUlt r := by balance [Iff.mpr, forces_neg_l, hZF.1]
    let σ : Env M 12 := (⟨Fin.elim0, fun _ => ω⟩ : Env M 0).push ω |>.push D |>.push J |>.push
      Q |>.push R_Q |>.push θ |>.push R_θ |>.push F_Dθ |>.push c_F |>.push c_R |>.push τ_G |>.push r
    obtain_dep ⟨A, hA, ha, hEN, enumN, henumN⟩ :=
      FirstOrderSemantics.countable_parameters_l M hZF.1 σ.bound
    let N := FirstOrderSemantics.reduct A.structure_m
    have hNZFC : N.Models ZFC := (FirstOrderSemantics.submodel_models_l A hA hZF.1 ZFC).mpr hZFC
    have hNZF : N.Models ZF := ZFC.models_zf_l hNZFC
    have tr {d} (φ : Formula 1 d) (hφ : φ.FreeClosed) (δ : Env N d) :=
      FirstOrderSemantics.submodel_formula_l A hA hZF.1 hEN φ hφ δ
    let g (i : Fin 12) : N.Domain := ⟨σ.bound i, ha i⟩
    let ω' := g 11; let D' := g 10; let J' := g 9; let Q' := g 8; let R_Q' := g 7
    let θ' := g 6; let R_θ' := g 5; let F_Dθ' := g 4
    let c_F' := g 3; let c_R' := g 2; let τ_G' := g 1; let r' := g 0
    have hω' : N.IsOmega ω' := by transferₛ from hω via tr reading Formula.satisfies_isOmega_iff
    have hId' : Id_ideal_d D' J' := by transferₛ from hId via tr
    have hPrec' : Id_precipitous_d ω' D' J' := by transferₛ from hPrec via tr using [hEN, hZF.1]
    have hO' : Cond_order_d N Q' R_Q' Q' := by transferₛ from O via tr using [hEN, hZF.1]
    have hQ' : Id_pos_carrier_d D' J' Q' := by transferₛ from hQ via tr
    have hR' : ∀ p q, Entry_d N p q R_Q' ↔ N.mem p Q' ∧ N.mem q Q' ∧ N.MemberSubset p q := by
      transferₛ from hR via tr using [hEN, hZF.1] reading pos_order_rel_sat_l
    have hw : Wf_rel_d θ R_θ := fun Y hY hne => by
      obtain_dep ⟨m, hmY, hmin⟩ := KP.mem_minimal_exists_d K hne
      exact ⟨m, hmY, fun y hy hrel => hmin y hy ((hRθ y m).mp hrel).2.2⟩
    have hw' : Wf_rel_d θ' R_θ' := by transferₛ from hw via tr using [hEN, hZF.1]
    have hFDθ' : ∀ f, N.mem f F_Dθ' ↔ Fn0_d D' θ' f := by
      transferₛ from hFDθ via tr using [hEN, hZF.1] reading fn_space_sat_l
    have hcF' : Check_d N D' F_Dθ' c_F' := by transferₛ from hcF via tr using [hEN, hZF.1]
    have hcR' : Check_d N D' R_θ' c_R' := by transferₛ from hcR via tr using [hEN, hZF.1]
    have hτG' : Gname_d (M := N) Q' D' τ_G' := by transferₛ from hτG via tr using [hEN, hZF.1]
    have hrBel' : Below_d N Q' R_Q' Q' r' D' := by transferₛ from hrBel via tr using [hEN, hZF.1]
    have hD'Q' : N.mem D' Q' := (hQ' D').mpr ⟨fun _ h => h, hId'.2⟩
    let ρUlt' : Env N 3 := (((⟨Fin.elim0, fun _ => c_F'⟩ : Env N 0).push c_F').push τ_G').push c_R'
    have hρUlt' := ult_env_names_l hNZF hD'Q' hcF' hcR' hτG'
    have hrNeg' : Forces_d N Q' R_Q' Q' (.neg φUlt) ρUlt' r' :=
      forces_ult_submodel_l hZF A hA hEN hrNeg (show Definitional.Formula.FreeClosed (.neg φUlt) from hφUltClosed)
    obtain_dep ⟨U, hU, hr'U⟩ := internal_generic_l hO' enumN henumN hrBel'.1 hrBel'.2.1
    have hUD' : U D' := hU.upward r' D' hr'U hD'Q' ((hR' r' D').mpr ⟨hrBel'.1, hD'Q',
      ((hR' r' D').mp hrBel'.2.2).2.2⟩)
    let E := extension_l N hNZF Q' R_Q' Q' U
    have hEZF := preserves_zf_l hO' hNZF hU
    let I_E := kpair_interpretation_l E (extension_ext_l hO' hNZF hU) (internal_pair_l hO' hNZF hU)
    obtain_dep ⟨e, hv, he, hi⟩ := check_map_l hO' hNZF hU hUD'
    let η : Env E 3 := qenv_l hNZF ρUlt' hρUlt'
    have hη : Env_val_d (R := R_Q') (z := Q') (U := U) hNZF ρUlt' η := by balance [qenv_val_l]
    have hnSat : ¬ Formula.satisfies η φUlt := (Formula.satisfies_neg_iff η φUlt).mp
      ((forcing_truth_l hO' hNZF hU (.neg φUlt) hφUltClosed ρUlt' η hη).mp ⟨r', hr'U, hrNeg'⟩)
    let H := η.bound 1
    have hFeq : (Term.bound 2 : Term 3).eval η = e F_Dθ' :=
      qval_unique_l ⟨hρUlt' (.bound 2), rfl⟩ (hv F_Dθ' c_F' hcF')
    have hReq : (Term.bound 0 : Term 3).eval η = e R_θ' :=
      qval_unique_l ⟨hρUlt' (.bound 0), rfl⟩ (hv R_θ' c_R' hcR')
    have hH : ∀ y, E.mem y H ↔ ∃ q, U q ∧ e q = y :=
      gname_value_l hNZF hO' hU hτG' ⟨hτG'.1, rfl⟩ e hv
    letₛ P_rel := ⟪f, g ∈ (e F_Dθ') | Rp_rel_d(⌜e θ'⌝ₛ, H, ⌜e R_θ'⌝ₛ, f, g)⟫ using I_E with hP_rel, hPRel
    have hPwf := id_precipitous_rel_wf_l hNZFC hω' hId' hPrec' hO' hQ' hR' hU hUD' e hi he hv hw' hFDθ' hH hPRel
    apply hnSat
    rw [ult_wf_sat_l hEZF.1]
    simp only [hFeq, hReq]
    intro Y hYsub hYne
    have hmemE {x y} : N.mem x y ↔ E.mem (e x) (e y) := (image_member_l e hi he).symm
    obtain_dep ⟨a, haY, hmin⟩ := hPwf Y hYsub hYne
    refine ⟨a, haY, fun b hbY ⟨A_E, hAE, hRel⟩ => hmin b hbY ((hPRel b a).mpr
      ⟨hYsub b hbY, hYsub a haY, A_E, hAE, fun y hyA => ?_⟩)⟩
    obtain_dep ⟨u, v, hbu, hav, huv⟩ := hRel y hyA
    obtain ⟨fb, hfb, rfl⟩ := (he F_Dθ' b).mp (hYsub b hbY)
    obtain ⟨fa, hfa, rfl⟩ := (he F_Dθ' a).mp (hYsub a haY)
    obtain_dep ⟨pb, hpbK, hpbF⟩ := hbu
    obtain ⟨pb₀, hpb₀F, rfl⟩ := (he fb pb).mp hpbF
    obtain_dep ⟨xb₀, _, ub₀, hub₀, hkb₀⟩ := ((hFDθ' fb).mp hfb).1 pb₀ hpb₀F
    obtain ⟨_, rfl⟩ := kpair_injective_l E hpbK (image_kpair_l e he hkb₀)
    obtain_dep ⟨pa, hpaK, hpaF⟩ := hav
    obtain ⟨pa₀, hpa₀F, rfl⟩ := (he fa pa).mp hpaF
    obtain_dep ⟨xa₀, _, va₀, hva₀, hka₀⟩ := ((hFDθ' fa).mp hfa).1 pa₀ hpa₀F
    obtain ⟨_, rfl⟩ := kpair_injective_l E hpaK (image_kpair_l e he hka₀)
    exact_pack ⟨e ub₀, hmemE.mp hub₀, e va₀, hmemE.mp hva₀, ⟨e pb₀, hpbK, hpbF⟩, ⟨e pa₀, hpaK, hpaF⟩, huv⟩
  · intro hall
    classical
    apply Classical.byContradiction
    intro hnPrec
    have ⟨S, F, hSeq, hNo⟩ : ∃ S F, Id_part_seq_d ω D J S F ∧ ¬ ∃ B, Id_part_branch_d ω F B :=
      Classical.byContradiction fun h => hnPrec fun S F hSeq =>
        Classical.byContradiction fun hB => h ⟨S, F, hSeq, hB⟩
    obtain_dep ⟨θ, F_Dθ, Dom_G, G, hθ, hFDθ, hGfn, hDomG, hGstep⟩ :=
      id_no_branch_rank_l (ZFC.models_zfdc_l hZFC) hω hSeq hNo
    letₛ R_θ := ⟪u, v ∈ θ | u ∈ v⟫ using I with hR_θ, hRθ
    obtain_dep ⟨c_F, hcF, _, _⟩ := zf_check_l M hZF hDQ F_Dθ
    obtain_dep ⟨c_R, hcR, _, _⟩ := zf_check_l M hZF hDQ R_θ
    obtain ⟨τ_G, hτG⟩ := gname_exists_l hZF hDQ
    have hForD := hall θ R_θ F_Dθ c_F c_R τ_G hθ hRθ hFDθ hcF hcR hτG
    let σ : Env M 15 := (⟨Fin.elim0, fun _ => ω⟩ : Env M 0).push ω |>.push D |>.push J |>.push
      Q |>.push R_Q |>.push S |>.push F |>.push θ |>.push R_θ |>.push F_Dθ |>.push
      Dom_G |>.push G |>.push c_F |>.push c_R |>.push τ_G
    obtain_dep ⟨A, hA, ha, hEN, enumN, henumN⟩ :=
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
    have hω' : N.IsOmega ω' := by transferₛ from hω via tr reading Formula.satisfies_isOmega_iff
    have hId' : Id_ideal_d D' J' := by transferₛ from hId via tr
    have hO' : Cond_order_d N Q' R_Q' Q' := by transferₛ from O via tr using [hEN, hZF.1]
    have hQ' : Id_pos_carrier_d D' J' Q' := by transferₛ from hQ via tr
    have hR' : ∀ p q, Entry_d N p q R_Q' ↔ N.mem p Q' ∧ N.mem q Q' ∧ N.MemberSubset p q := by
      transferₛ from hR via tr using [hEN, hZF.1] reading pos_order_rel_sat_l
    have hSeq' : Id_part_seq_d ω' D' J' S' F' := by transferₛ from hSeq via tr using [hEN, hZF.1]
    have hRθ' : ∀ u v, Rd_entry_d u v R_θ' ↔ N.mem u θ' ∧ N.mem v θ' ∧ N.mem u v := by
      transferₛ from hRθ via tr using [hEN, hZF.1] reading ord_mem_rel_sat_l
    have hFDθ' : ∀ f, N.mem f F_Dθ' ↔ Fn0_d D' θ' f := by
      transferₛ from hFDθ via tr using [hEN, hZF.1] reading fn_space_sat_l
    have hGfn' : Fn0_d Dom_G' F_Dθ' G' := by transferₛ from hGfn via tr using [hEN, hZF.1]
    have hDomG' : ∀ p, N.mem p Dom_G' ↔ ∃ n A Wn,
        N.mem n ω' ∧ Rd_entry_d n Wn F' ∧ N.mem A Wn ∧ KPair_d N p n A := by
      transferₛ from hDomG via tr using [hEN, hZF.1] reading dom_g_sat_l
    have hGstep' : Rank_step_d ω' F' G' := by transferₛ from hGstep via tr using [hEN, hZF.1]
    have hcF' : Check_d N D' F_Dθ' c_F' := by transferₛ from hcF via tr using [hEN, hZF.1]
    have hcR' : Check_d N D' R_θ' c_R' := by transferₛ from hcR via tr using [hEN, hZF.1]
    have hτG' : Gname_d (M := N) Q' D' τ_G' := by transferₛ from hτG via tr using [hEN, hZF.1]
    have hD'Q' : N.mem D' Q' := (hQ' D').mpr ⟨fun _ h => h, hId'.2⟩
    let ρUlt' : Env N 3 := (((⟨Fin.elim0, fun _ => c_F'⟩ : Env N 0).push c_F').push τ_G').push c_R'
    have hρUlt' := ult_env_names_l hNZF hD'Q' hcF' hcR' hτG'
    have hForD' : Forces_d N Q' R_Q' Q' φUlt ρUlt' D' :=
      forces_ult_submodel_l hZF A hA hEN hForD hφUltClosed
    have hS'Q' : N.mem S' Q' := (hQ' S').mpr hSeq'.1
    have hS'neQ' : S' ≠ Q' := fun he => KP.mem_irrefl_d hNKP Q' (he ▸ hS'Q')
    obtain_dep ⟨U, hU, hUS'⟩ := internal_generic_l hO' enumN henumN hS'Q' hS'neQ'
    have hUD' : U D' := hU.upward S' D' hUS' hD'Q' ((hR' S' D').mpr ⟨hS'Q', hD'Q', hSeq'.1.1⟩)
    let E := extension_l N hNZF Q' R_Q' Q' U
    have hEZF := preserves_zf_l hO' hNZF hU
    have hEKP := ZF.modelsKP hEZF
    obtain_dep ⟨e, hv, he, hi⟩ := check_map_l hO' hNZF hU hUD'
    have hmemE {x y} : N.mem x y ↔ E.mem (e x) (e y) := (image_member_l e hi he).symm
    let η : Env E 3 := qenv_l hNZF ρUlt' hρUlt'
    have hη : Env_val_d (R := R_Q') (z := Q') (U := U) hNZF ρUlt' η := by balance [qenv_val_l]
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
    letₛ Y_E := ⟪g ∈ (e F_Dθ') |
      ∃ n ∈ ⌜e ω'⌝ₛ, ∃ W A, A ∈ W ∧ ∃ p, Rd_entry_d(n, W, ⌜e F'⌝ₛ) ∧
        A ∈ H ∧ KPair_d(p, n, A) ∧ Rd_entry_d(p, g, ⌜e G'⌝ₛ)⟫ with specYE
    have hYE_mk : ∀ n Wn A p g₀, N.mem n ω' → Rd_entry_d n Wn F' → N.mem A Wn → U A →
        KPair_d N p n A → Rd_entry_d p g₀ G' → E.mem (e g₀) Y_E := fun n Wn A p g₀ hn hnW hAW hUA hkp hpg => by
      have hg₀F := (hGfn'.bound_l hpg).2
      refine (specYE (e g₀)).mpr ⟨hmemE.mp hg₀F, e n, hmemE.mp hn, e Wn, e A, hmemE.mp hAW, e p, ?_,
        (hH (e A)).mpr ⟨A, hUA, rfl⟩, image_kpair_l e he hkp, ?_⟩
      · obtain_dep ⟨pr, hprK, hprF⟩ := hnW
        exact ⟨e pr, image_kpair_l e he hprK, hmemE.mp hprF⟩
      · obtain_dep ⟨pr, hprK, hprG⟩ := hpg
        exact ⟨e pr, image_kpair_l e he hprK, hmemE.mp hprG⟩
    obtain_dep ⟨o, _, hoω⟩ := hω'.1.1
    obtain_dep ⟨Wo, hWo⟩ := hSeq'.2.2.1 o hoω
    obtain_dep ⟨A₀, hA₀Wo, hUA₀, _⟩ :=
      id_generic_meets_part_l hNZF hQ' hR' hU hUS' (hSeq'.2.2.2.2.1 o Wo hoω hWo)
    obtain ⟨p₀, hp₀K⟩ := I_N.total o A₀
    have hp₀Dom : N.mem p₀ Dom_G' := (hDomG' p₀).mpr ⟨o, A₀, Wo, hoω, hWo, hA₀Wo, hp₀K⟩
    obtain_dep ⟨g₀, _, hp₀g₀⟩ := hGfn'.2.1 p₀ hp₀Dom
    obtain_dep ⟨a, haY, hmin⟩ := hSatUlt Y_E (fun g hg => ((specYE g).mp hg).1)
      ⟨e g₀, by balance [hYE_mk o]⟩
    obtain_dep ⟨haF, nE, hnE, WE, AE, hAEW, pE, hpnW, hAEH, hkpa, hpgG⟩ := (specYE a).mp haY
    obtain ⟨g₁, hg₁F, rfl⟩ := (he F_Dθ' a).mp haF
    obtain ⟨A₀', hUA, rfl⟩ := (hH AE).mp hAEH
    obtain_dep ⟨pr, hprK, hprF⟩ := hpnW
    obtain ⟨pr₀, hpr₀F, rfl⟩ := (he F' pr).mp hprF
    obtain_dep ⟨n, Wn, hnω, hkpr₀⟩ := hSeq'.2.1 pr₀ hpr₀F
    obtain ⟨hnEq, rfl⟩ := kpair_injective_l E hprK (image_kpair_l e he hkpr₀)
    have hAWn : N.mem A₀' Wn := hmemE.mpr hAEW
    have hnWn : Rd_entry_d n Wn F' := ⟨pr₀, hkpr₀, hpr₀F⟩
    obtain_dep ⟨pN, hpNK⟩ := I_N.total n A₀'
    have hpEeq : pE = e pN := by
      refine kpair_unique_l E hEZF.1 ?_ (image_kpair_l e he hpNK)
      exact hnEq ▸ hkpa
    subst hpEeq
    have hpgN : Rd_entry_d pN g₁ G' := by
      balance [Iff.mpr _ hpgG, image_entry_iff_l, KP.exists_pair, hEZF.1]
    obtain_dep ⟨m, hmn, hmω⟩ := hω'.1.2 n hnω
    obtain_dep ⟨Wm, hWm⟩ := hSeq'.2.2.1 m hmω
    obtain_dep ⟨B, hBWm, hUB, _⟩ :=
      id_generic_meets_part_l hNZF hQ' hR' hU hUS' (hSeq'.2.2.2.2.1 m Wm hmω hWm)
    obtain_dep ⟨qN, hqNK⟩ := I_N.total m B
    have hqNDom : N.mem qN Dom_G' := (hDomG' qN).mpr ⟨m, B, Wm, hmω, hWm, hBWm, hqNK⟩
    obtain_dep ⟨g₂, _, hqg₂⟩ := hGfn'.2.1 qN hqNDom
    have hBA : N.MemberSubset B A₀' := by balance [part_step_subset_l]
    refine hmin (e g₂) (hYE_mk m Wm B qN g₂ hmω hWm hBWm hUB hqNK hqg₂)
      ⟨e B, (hH (e B)).mpr ⟨B, hUB, rfl⟩, fun y hyB => ?_⟩
    obtain ⟨x, hxB, rfl⟩ := (he B y).mp hyB
    have hBQ' : N.mem B Q' := (hU.proper B hUB).1
    have hxD' : N.mem x D' := ((hQ' B).mp hBQ').1 x hxB
    have hg₂F := (hGfn'.bound_l hqg₂).2
    obtain_dep ⟨y₁, hy₁θ, hxy₁⟩ := ((hFDθ' g₁).mp hg₁F).2.1 x hxD'
    obtain_dep ⟨y₂, hy₂θ, hxy₂⟩ := ((hFDθ' g₂).mp hg₂F).2.1 x hxD'
    have hy₂₁ : N.mem y₂ y₁ :=
      hGstep' n m Wn Wm A₀' B pN qN g₁ g₂ hnω hmn hnWn hWm hAWn hBWm hBA hpNK hqNK hpgN hqg₂
        x hxB y₁ y₂ hxy₁ hxy₂
    have hry₂₁ : Rd_entry_d y₂ y₁ R_θ' := (hRθ' y₂ y₁).mpr ⟨hy₂θ, hy₁θ, hy₂₁⟩
    exact ⟨e y₂, e y₁,
      by balance [Iff.mp _ hxy₂, image_entry_iff_l, KP.exists_pair, hEZF.1] ,
      by balance [Iff.mp _ hxy₁, image_entry_iff_l, KP.exists_pair, hEZF.1] ,
      by balance [Iff.mp _ hry₂₁, image_entry_iff_l, KP.exists_pair, hEZF.1]⟩

end

end YesMetaZFC.SetTheory.Ideal
