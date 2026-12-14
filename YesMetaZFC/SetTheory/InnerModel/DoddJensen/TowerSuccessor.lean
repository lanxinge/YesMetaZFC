import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerRecovery
import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationMicro

/-! # 沿模型内部的有限构造逐层恢复全部低阶关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_tower_d
variable {A T : M.Domain} (t : Dj_tower_d k Λ ω κ L U δ V j X Y H)
  (bound : ∀ z, M.mem z A → M.MemberSubset z κ) (cut : Ra_cut_d A X U) (step : Ja_step_d A L T)
include t bound cut step

/-- 允许谓词来自外部。只要它在底层的迹给出该扩张序列，宏后继就不产生
承载层之外的 κ 子集或 κ 上的二元关系。 -/
theoremₛ low_l {Q x} (sq : M.IsCartesianProduct I Q κ κ) (xt : M.mem x T)
    (small : M.MemberSubset x κ ∨ M.MemberSubset x Q) : M.mem x Λ := by
  obtain_dep ⟨D, cd, xd⟩ := (t.algebra_l Z).successor_l Z t.omega
    (fun h => h.trace_l Z t bound cut) (by
      intro F
      obtainₛ B, sep := ⟪i ∈ ω | ∀ S, rd_entry0_sat_l(i,S,F) → ∃ D,
        (Formula.satisfies_isTransitive_iff(D) ∧ L ⊆ D ∧ ∃ R T,
          Dj_good_d(Λ,ω,δ,j,H,R) ∧ Dj_good_d(Λ,ω,δ,j,H,T) ∧ Rj_table_d(L,D,R,T)) ∧ S ∈ D⟫
      exact ⟨B,sep⟩) step xt
  obtain ⟨h⟩ := cd.chart_l
  exact small.elim (h.subset_l Z t xd) (h.relation_l Z t sq xd)

end Dj_tower_d

end YesMetaZFC.SetTheory.InnerModel
