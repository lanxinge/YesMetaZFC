import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffFunctions
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureClosedIteration

/-! # 首个缺口的完整测度迹与前驱层同步迭代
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


/-- 在任意长度的迭代中，完整迹所在层与前驱层拥有同一测度和临界点。
因此只需计算小层的测度，便可重建大层的谓词。 -/
theoremₛ Dj_break_d.cutoff_iterate_l {d} {a X Q i δ H P}
    (wk : M.mem ω d.val) (card : D.IsCardinal J d)
    (cut : Dj_cutoff_d k ω d.val U V b Y) (br : Dj_break_d k ω d.val Q U a X V)
    (move : Dj_iterate_d k d.val X V i δ H P) :
    ∃ T, Dj_iterate_d k d.val Y V i δ T P ∧ (T = H ∨ M.mem T H) ∧ Dj_low_closed_d δ T H := by
  rcases KP.ordinal_trichotomy_l k cut.limit.1 br.ordinal with eq | lt | gt
  · have same := ja_value_unique_l K (eq ▸ cut.layer) br.level
    subst X
    exact ⟨H, move, .inl rfl, fun _ hx _ => hx⟩
  · have yx := ja_value_mem_l K lt cut.layer br.level
    have init := dj_initial_of_cut_l Z cut.limit.1 br.ordinal (br.ordinal.transitive b lt)
      cut.layer br.level cut.trace br.cut
    obtain_dep ⟨α, L, Q', G, D', F, c, R, si, hist, last⟩ := move
    have o := ((dj_history0_iff_l k).mp hist).diagram.order.ordinal
    obtain_dep ⟨l₀, q₀, g₀, k₀, v₀, h₀⟩ := cut.iterable α o
    obtain_dep ⟨r, T, N, e, S, end'⟩ := ((dj_history0_iff_l k).mp h₀).at_l si.predecessor_mem
    have left : Dj_iterate_d k d.val Y V i r T N := ⟨α, l₀, q₀, g₀, k₀, v₀, e, S, si, h₀, end'⟩
    have right : Dj_iterate_d k d.val X V i δ H P := ⟨α, L, Q', G, D', F, c, R, si, hist, last⟩
    obtain ⟨rfl, rfl, th, closed⟩ := left.closed_l Z init yx (br.closed_l C hw wk card cut yx) right
    exact ⟨T, left, .inr th, closed⟩
  · exact (br.large (cut.before a gt X br.level)).elim

end YesMetaZFC.SetTheory.InnerModel
