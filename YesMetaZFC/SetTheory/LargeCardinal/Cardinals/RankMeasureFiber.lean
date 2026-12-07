import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SmallRangeFiber
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep
import YesMetaZFC.SetTheory.InaccessibleHierarchy

/-! # 同一个可测见证上的低秩共同纤维

由原 U 的非主性与完备性推出 κ 的正则强极限性，实际取得 Vρ 的小注入，
再分离 X 内所有 κ→Vρ 函数及其同时大纤维。此处未使用 X 的初等性，
也不声称已证明常值属于 X 或完成保持低片段的扩壳。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

/-- OUT§1 的实际低秩函数族、常值表及共同测度一集合。 -/
theorem nm_rank_source_fibers_l (hZFC : M.Models ZFC) {ω κ U ρ V X μ j : M.Domain}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (nonprincipal : Ed_nonprincipal_d U)
    (complete : Ed_complete_d κ κ U) (hρ : M.mem ρ κ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ρ V) (hμ : M.mem μ κ)
    (smallX : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) j X μ) :
    ∃ J C E, (∀ f, M.mem f J ↔ M.mem f X ∧ Fn0_d κ V f) ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) J μ ∧ Fn0_d J V C ∧
      (∀ f c, Rd_entry_d f c C → Mf_value_d κ U f c) ∧ M.mem E U ∧
      ∀ x, M.mem x E ↔ M.mem x κ ∧ ∀ f c, Rd_entry_d f c C → Rd_entry_d x c f := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  have measurable : Measurable_d I κ :=
    ⟨ed_cardinal_l I hZF hκ hU nonprincipal complete, ω, U, hω, hωκ, hU, nonprincipal, complete⟩
  obtain_dep ⟨ν, hν, a, smallV⟩ := ZFC.inaccessible_level_small_l I hZFC hω hωκ
    (measurable.regular_l I hZF) (measurable.strong_limit_l I hZFC) hρ rank
  exact nm_source_fibers_l hZF hU complete hμ hν smallX smallV

end YesMetaZFC.SetTheory.LargeCardinal
