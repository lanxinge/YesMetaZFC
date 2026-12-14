import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerSuccessor
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffTower

/-! # 首次出现新关系的前一层没有落入 K 的迭代
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l


include hw

/-- 首个缺失关系出现在宏后继。如果前一层有任意一个完整迭代落在 K 内，
扩张序列会将这个关系也拉回 K，与反例的选取矛盾。 -/
theoremₛ Dj_break_d.no_placement_l {d} {Q a X i δ L P}
    (wk : M.mem ω d.val) (card : D.IsCardinal J d)
    (sq : M.IsCartesianProduct I Q d.val d.val) (bound : ∀ z, M.mem z U → M.MemberSubset z d.val)
    (cut : Dj_cutoff_d k ω d.val U V b Y) (br : Dj_break_d k ω d.val Q U a X V)
    (cc : Dj_cc_d ω d.val V) (p : Dj_iterate_d k d.val X V i δ L P)
    (cl : Dj_core_d k ω L) (cp : Dj_core_d k ω P) : False := by
  obtain_dep ⟨_, _, _, tower⟩ := br.tower_l C hw wk card cut cc p cl cp
  obtain_dep ⟨_, _, _, step, xt, small, fresh, _⟩ := br.fresh
  exact fresh (tower.low_l Z bound cut.trace step sq xt small)

end YesMetaZFC.SetTheory.InnerModel
