import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullLow
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.RankMeasureFiber
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullGrowth
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullElementary

section _merged_0_MeasureHullRank
/-! # 原测度统一给出保持低秩片段的实际评价集合

低秩小性由同一个非主完备测度推出，函数族和共同大集也由该测度构造。
对大集中的每一点都实际存在评价集合，且包含旧壳并精确保留指定 Vρ 片段。
本模块尚不宣称评价集合具有完整内部初等性。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem mh_rank_evaluation_l {ω χ c d H R X S κ U ρ V μ j : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hκX : M.mem κ X) (hUX : M.mem U X) (hVX : M.mem V X)
    (hωκ : M.mem ω κ) (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (nonprincipal : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U)
    (hρ : M.mem ρ κ) (rank : V_d I ρ V) (hμ : M.mem μ κ) (smallX : M.IsSetInjectionFromTo I j X μ) :
    ∃ E, M.mem E U ∧ ∀ α, M.mem α E → ∃ Y, Mh_eval_d κ H X α Y ∧
      M.MemberSubset X Y ∧ M.MemberSubset Y H ∧
      ∀ y, M.mem y Y ∧ M.mem y V ↔ M.mem y X ∧ M.mem y V := by
  obtain_dep ⟨J, C, E, family, _, table, values, hEU, common⟩ :=
    nm_rank_source_fibers_l hZFC hω hωκ hκ hU nonprincipal complete hρ rank hμ smallX
  refine ⟨E, hEU, fun α hαE => ?_⟩
  obtain ⟨hα, same⟩ := (common α).mp hαE
  obtain_dep ⟨Y, eval⟩ := mh_eval_exists_l hZF κ H X α
  exact ⟨Y, eval, eval.contains_l hZFC hω hχ hωχ hH model sub elem hκX hα, eval.subset_l,
    mh_eval_low_l hZFC hω hχ hωχ hH model sub elem hκX hUX hVX hα hU.1 hU.2.1 family table values same eval⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasureHullRank

section _merged_1_MeasureHullStep
/-! # 原测度给出的真实增长后继

旧壳的正则基数迹有界；同一共同测度一集严格无界，因而可选高于整个旧迹的
评价点。恒等图、新壳大小和低秩片段保持都来自已经构造的实际对象。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

theorem mh_rank_growth_l {ω χ c d H R X S κ U ρ V μ j : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hκX : M.mem κ X) (hUX : M.mem U X) (hVX : M.mem V X)
    (hωκ : M.mem ω κ) (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (nonprincipal : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U)
    (hρ : M.mem ρ κ) (rank : V_d I ρ V) (hμ : M.mem μ κ) (smallX : M.IsSetInjectionFromTo I j X μ) :
    ∃ α Y, M.mem α κ ∧ M.mem α Y ∧ Mh_eval_d κ H X α Y ∧
      M.MemberSubset X Y ∧ M.MemberSubset Y H ∧ M.CardinalLessOrEqual I Y μ ∧
      (∀ ξ, M.mem ξ X → M.mem ξ κ → M.mem ξ α) ∧
      ∀ y, M.mem y Y ∧ M.mem y V ↔ M.mem y X ∧ M.mem y V := by
  have measurable : Measurable_d I κ :=
    ⟨ed_cardinal_l I hZF hκ hU nonprincipal complete, ω, U, hω, hωκ, hU, nonprincipal, complete⟩
  obtain_dep ⟨β, hβ, bound⟩ := mh_trace_bound_l hZF (measurable.regular_l I hZF) hμ smallX
  obtain_dep ⟨E, hEU, evaluations⟩ := mh_rank_evaluation_l hZFC hω hχ hωχ hH model sub elem
    hκX hUX hVX hωκ hκ hU nonprincipal complete hρ rank hμ smallX
  obtain_dep ⟨α, hαE, hβα⟩ := nm_large_unbounded_l hZF hκ hU nonprincipal complete hEU β hβ
  have hα := hU.1.1 E hEU α hαE
  obtain_dep ⟨Y, eval, subXY, subYH, low⟩ := evaluations α hαE
  exact_pack ⟨α, Y, hα, eval.point_l hZFC hω hχ hωχ hH model sub elem hκX hα, eval, subXY, subYH,
    eval.small_l hZF hα (hκ.mem hμ) smallX,
    fun ξ hξX hξκ => (bound ξ hξX hξκ).elim (fun eq => eq.symm ▸ hβα)
      (fun hξβ => (hκ.mem hα).transitive β hβα ξ hξβ), low⟩

/-- 完整初等、保持低片段且严格增加旧序数迹的实际后继，供长链直接调用。 -/
theorem mh_rank_extension_l {ω χ c d H R X S κ U ρ V μ j : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hκX : M.mem κ X) (hUX : M.mem U X) (hVX : M.mem V X)
    (hωκ : M.mem ω κ) (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (nonprincipal : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U)
    (hρ : M.mem ρ κ) (rank : V_d I ρ V) (hμ : M.mem μ κ) (smallX : M.IsSetInjectionFromTo I j X μ) :
    ∃ Y d' S' α, Ssub_d I c d' H R Y S' ∧ Selem_d I ω c d' ∧
      M.MemberSubset X Y ∧ M.CardinalLessOrEqual I Y μ ∧ M.mem α κ ∧ M.mem α Y ∧
      (∀ ξ, M.mem ξ X → M.mem ξ κ → M.mem ξ α) ∧
      ∀ y, M.mem y Y ∧ M.mem y V ↔ M.mem y X ∧ M.mem y V := by
  obtain_dep ⟨α, Y, hακ, hαY, eval, subXY, _, smallY, growth, low⟩ :=
    mh_rank_growth_l hZFC hω hχ hωχ hH model sub elem hκX hUX hVX
      hωκ hκ hU nonprincipal complete hρ rank hμ smallX
  obtain_dep ⟨d', S', modelY, elemY⟩ :=
    mh_eval_elementary_l hZFC hω hχ hωχ hH model sub elem hκX hακ eval
  exact_pack ⟨Y, d', S', α, modelY, elemY, subXY, smallY, hακ, hαY, growth, low⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasureHullStep
