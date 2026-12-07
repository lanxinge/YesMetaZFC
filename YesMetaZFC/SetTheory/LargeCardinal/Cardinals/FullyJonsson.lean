import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonEnvironment
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonTest
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChain
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainInitial
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainClosed
import YesMetaZFC.SetTheory.Stationary.FullSupportDense
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonReflection
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureNormalization

section _merged_0_FullyJonssonMeasure
/-! # 可测基数的完全 Jónsson 性

给定实际平稳条件和任意闭包函数，先在其支撑上取得低秩大小界，再真实构造
包含全部参数的正则 Hχ、保持平稳迹的小初等壳及 κ 长连续扩壳链。最终迹既对
指定函数闭合，又有恰好 κ 大的序数迹；没有预设初始壳、长链或完全 Jónsson 性。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel Stationary
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- 同一个非主 κ 完备超滤足以产生全部完全 Jónsson 闭点，不要求正规性。 -/
theorem nm_fully_jonsson_l {ω κ U : M.Domain} (hω : M.IsOmega ω) (hωκ : M.mem ω κ)
    (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (nonprincipal : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U) : FullyJonsson_d I ω κ := by
  have measurable : Measurable_d I κ :=
    ⟨ed_cardinal_l I hZF hκ hU nonprincipal complete, ω, U, hω, hωκ, hU, nonprincipal, complete⟩
  have regular := measurable.regular_l I hZF
  have strong := measurable.strong_limit_l I hZFC
  refine ⟨hω, hωκ, regular, strong, fun L A X S rankL hA stationary => ?_⟩
  have unionX := stationary.union_l I hZF hω
  have hXL := ft_support_mem_l I hZF rankL hA unionX
  obtain_dep ⟨ρ, W, hρ, rankW, subXW⟩ := (ZF.v_unfold_l I hZF rankL X).mp hXL
  obtain_dep ⟨ν, hν, sizeW⟩ := ZFC.inaccessible_level_small_l I hZFC hω hωκ regular strong hρ rankW
  obtain_dep ⟨μ, hμ, infiniteμ, sizeν, _⟩ := ZF.common_cardinal_l I hZF hκ hωκ hν hν
  obtain_dep ⟨i, hi⟩ := ZF.exists_inclusionInjection hZF I subXW
  obtain_dep ⟨j, hj⟩ := sizeW
  obtain_dep ⟨e, he⟩ := ZF.exists_compositionInjection hZF I hi hj
  obtain_dep ⟨k, hk⟩ := sizeν
  have sizeX := ZF.exists_compositionInjection hZF I he hk
  obtain_dep ⟨T, space⟩ := ZF.fseq_space_exists_l I hZF hω L
  apply (fj_positive_test_l I hZF space ⟨ω, ZF.v_ordinal_mem_l I hZF rankL hωκ⟩).mpr
  intro F fn
  -- 四个固定参数真实进入环境及初始壳；支撑迹由原平稳条件提供。
  obtain_dep ⟨χ, H, B, hχ, hωχ, hH, subBH, sizeB, hκB, hUB, hWB, hFB, hLH⟩ :=
    fj_environment_l hZFC hω κ U W F L
  have transH := ZF.h_transitive_l I hZF hH
  have subXL := (v_transitive_l I rankL) X hXL
  have subXH : M.MemberSubset X H := fun x hx => transH L hLH x (subXL x hx)
  obtain_dep ⟨c, R, mdl, member⟩ := smdl_membership_l I hZF ⟨κ, subBH κ hκB⟩
  have model : Smem_d I c H R := ⟨mdl, member⟩
  obtain_dep ⟨X₀, d₀, S₀, sub₀, elem₀, subB₀, size₀, a, ha, cap₀⟩ :=
    mh_stationary_initial_l I hZFC hω infiniteμ model.1 subBH sizeB subXH (fun a ha => by
      obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection hZF I (stationary.2.1 a ha)
      obtain_dep ⟨g,hg⟩ := sizeX
      exact ZF.exists_compositionInjection hZF I hf hg) stationary
  have base : Mc_hull_d I ω κ c H R W X₀ X₀ :=
    ⟨fun _ h => h, d₀, S₀, μ, sub₀, elem₀, hμ, size₀, fun _ => Iff.rfl⟩
  -- 每个后继实际增加一个序数，极限取并；大小结论来自链的严格递增选择图。
  obtain_dep ⟨_, _, N, d, Q, _, subN, elemN, sub₀N, low, q, capκ, sizeq⟩ :=
    mc_chain_exists_l hZFC hω hχ hωχ hH model (subB₀ κ hκB) (subB₀ U hUB) (subB₀ W hWB)
      hωκ hκ hU nonprincipal complete hρ rankW base
  obtain_dep ⟨Z, capZ⟩ := KP.intersection_exists_d (ZF.modelsKP hZF) N L
  have subZ : M.MemberSubset Z L := fun x hx => ((capZ x).mp hx).2
  have trace : Sp_inter_d X Z a := by
    intro x
    refine (cap₀ x).trans ⟨?_, ?_⟩
    · intro hx
      exact ⟨(capZ x).mpr ⟨sub₀N x hx.1, subXL x hx.2⟩, hx.2⟩
    · intro hx
      exact ⟨((low x).mp ⟨((capZ x).mp hx.1).1, subXW x hx.2⟩).1, hx.2⟩
  have ordinals : Sp_inter_d κ Z q := by
    intro x
    refine (capκ x).trans ⟨?_, ?_⟩
    · intro hx
      exact ⟨(capZ x).mpr ⟨hx.1, ZF.v_ordinal_subset_l I hZF rankL x hx.2⟩, hx.2⟩
    · exact fun hx => ⟨((capZ x).mp hx.1).1, hx.2⟩
  have closed := mh_trace_closed_l hZFC hω hχ hωχ hH model subN elemN
    (sub₀N F (subB₀ F hFB)) (fn0_of_function_l (ZF.modelsKP hZF) fn) capZ
  exact ⟨Z, ⟨subZ, a, q, trace, ha, ordinals, sizeq⟩, closed⟩

/-- 原始可测性定义的直接实例；内部 ω 由其最小性唯一对齐。 -/
theorem measurable_fully_jonsson_l {𝒞 : OrderedPairConvention} {J : 𝒞.Interpretation M} {ω κ : M.Domain}
    (hω : M.IsOmega ω) (measurable : Measurable_d J κ) : FullyJonsson_d I ω κ := by
  obtain_dep ⟨card, ω', U, hω', above, hU, nonprincipal, complete⟩ := measurable
  have eq : ω' = ω := hZF.1.eq_of_same_members ω' ω
    (fun x => ⟨hω'.2 ω hω.1 x, hω.2 ω' hω'.1 x⟩)
  subst ω'
  exact nm_fully_jonsson_l hZFC hω above card.1 hU nonprincipal complete

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_FullyJonssonMeasure

section _merged_1_FullyJonsson
/-! # 可测基数的完全 Jónsson 性及测度一反射

评价壳完整内部初等性、实际 κ 长连续链、普通正规超幂及共同 Vκ+1 判据在此
接合。主入口从原始可测性定义出发，实际给出正规测度与它所包含的完全 Jónsson
点集；源完全 Jónsson 性、目标正确性和反射点存在都不作为输入。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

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
  obtain_dep ⟨U, hU, nonprincipal, complete, normal⟩ :=
    measurable_normal_l J (ZFC.models_zfdc_l hZFC) measurable
  obtain_dep ⟨card, ω', _, hω', above, _, _, _⟩ := measurable
  have eq : ω' = ω := Z.1.eq_of_same_members ω' ω
    (fun x => ⟨hω'.2 ω hω.1 x, hω.2 ω' hω'.1 x⟩)
  subst ω'
  obtain_dep ⟨full, C, large, points, unbounded⟩ :=
    nm_fully_jonsson_reflect_l hZFC hω above card.1 hU nonprincipal complete normal
  exact_pack ⟨full, U, C, hU, nonprincipal, complete, normal, large, points, unbounded⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_FullyJonsson
