import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullLow
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.RankMeasureFiber

/-! # 原测度统一给出保持低秩片段的实际评价集合

低秩小性由同一个非主完备测度推出，函数族和共同大集也由该测度构造。
对大集中的每一点都实际存在评价集合，且包含旧壳并精确保留指定 Vρ 片段。
本模块尚不宣称评价集合具有完整内部初等性。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "hZF" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP hZF)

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
  obtain ⟨J, C, E, family, _, table, values, hEU, common⟩ :=
    nm_rank_source_fibers_l hZFC hω hωκ hκ hU nonprincipal complete hρ rank hμ smallX
  refine ⟨E, hEU, fun α hαE => ?_⟩
  obtain ⟨hα, same⟩ := (common α).mp hαE
  obtain ⟨Y, eval⟩ := mh_eval_exists_l hZF κ H X α
  exact ⟨Y, eval, eval.contains_l hZFC hω hχ hωχ hH model sub elem hκX hα, eval.subset_l,
    mh_eval_low_l hZFC hω hχ hωχ hH model sub elem hκX hUX hVX hα hU.1 hU.2.1 family table values same eval⟩

end YesMetaZFC.SetTheory.LargeCardinal
