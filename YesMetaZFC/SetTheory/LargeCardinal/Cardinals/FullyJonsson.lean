import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonMeasure
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonReflection
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureNormalization

/-! # 可测基数的完全 Jónsson 性及测度一反射

评价壳完整内部初等性、实际 κ 长连续链、普通正规超幂及共同 Vκ+1 判据在此
接合。主入口从原始可测性定义出发，实际给出正规测度与它所包含的完全 Jónsson
点集；源完全 Jónsson 性、目标正确性和反射点存在都不作为输入。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- 已给定正规测度时，长链与反射消费同一测度，不再另选超滤。 -/
theorem nm_fully_jonsson_reflect_l {ω κ U : M.Domain} (hω : M.IsOmega ω) (above : M.mem ω κ)
    (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (nonprincipal : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U) :
    FullyJonsson_d I ω κ ∧ ∃ C, M.mem C U ∧
      (∀ α, M.mem α C ↔ M.mem α κ ∧ FullyJonsson_d I ω α) ∧
      ∀ β, M.mem β κ → ∃ α, M.mem α C ∧ M.mem β α := by
  have full := nm_fully_jonsson_l hZFC hω above hκ hU nonprincipal complete
  exact ⟨full, fully_jonsson_reflect_l hZFC hU nonprincipal complete normal full⟩

/-- 原可测性实际产生完全 Jónsson 性及正规测度一、严格无界的反射集合。 -/
theorem measurable_fully_jonsson_reflect_l {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
    {ω κ : M.Domain} (hω : M.IsOmega ω) (measurable : Measurable_d J κ) :
    FullyJonsson_d I ω κ ∧ ∃ U C, FilterZF.Maximal_d (ℳ := M) κ U ∧ Ed_nonprincipal_d U ∧
      Ed_complete_d κ κ U ∧ Nm_normal_d κ U ∧ M.mem C U ∧
      (∀ α, M.mem α C ↔ M.mem α κ ∧ FullyJonsson_d I ω α) ∧
      ∀ β, M.mem β κ → ∃ α, M.mem α C ∧ M.mem β α := by
  obtain ⟨U, hU, nonprincipal, complete, normal⟩ :=
    measurable_normal_l J (ZFC.models_zfdc_l hZFC) measurable
  obtain ⟨card, ω', _, hω', above, _, _, _⟩ := measurable
  have eq : ω' = ω := Z.1.eq_of_same_members ω' ω
    (fun x => ⟨hω'.2 ω hω.1 x, hω.2 ω' hω'.1 x⟩)
  subst ω'
  obtain ⟨full, C, large, points, unbounded⟩ :=
    nm_fully_jonsson_reflect_l hZFC hω above card.1 hU nonprincipal complete normal
  exact ⟨full, U, C, hU, nonprincipal, complete, normal, large, points, unbounded⟩

end YesMetaZFC.SetTheory.LargeCardinal
