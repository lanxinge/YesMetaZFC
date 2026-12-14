import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePlacement
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffIteration

/-! # 覆盖反例的整个前驱层有同时落在 K 中的迭代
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


/-- 反过来，指定小层的迭代，前一层的同长迭代具有相同临界点和谓词。 -/
theoremₛ Dj_break_d.full_iterate_l {Q a X i θ T B} {d}
    (wk : M.mem ω d.val) (card : D.IsCardinal J d)
    (cut : Dj_cutoff_d k ω d.val U V b Y) (br : Dj_break_d k ω d.val Q U a X V)
    (it : Dj_iterable_d k d.val X V) (oi : M.IsOrdinal i)
    (move : Dj_iterate_d k d.val Y V i θ T B) : ∃ H, Dj_iterate_d k d.val X V i θ H B := by
  obtain_dep ⟨α, L, Q', G, D', F, suc, h⟩ := it.at_l oi
  obtain_dep ⟨u, H, P, c, R, last⟩ := h.at_l suc.predecessor_mem
  have full : Dj_iterate_d k d.val X V i u H P :=
    ⟨α, L, Q', G, D', F, c, R, suc, (dj_history0_iff_l k).mpr h, last⟩
  obtain_dep ⟨S, small, _⟩ := br.cutoff_iterate_l C hw wk card cut full
  obtain ⟨eq, _, bp⟩ := small.unique_l Z move
  subst u P
  exact ⟨H, full⟩

/-- 极限层的像给出测度，大层的像则由这一测度和自己的序数高度恢复。 -/
theoremₛ Dj_break_d.placement_l {μ Q a X} {d} {r : M.Domain}
    (no : ¬ Im_measurable_d Z) (wk card)
    (ym : M.CardinalLessOrEqual I Y μ) (mr : M.mem μ r)
    (wr : M.mem ω r) (reg : M.IsRegularCardinal I r)
    (cut br it) :
    ∃ θ H P, (r = θ ∨ M.mem r θ) ∧ M.IsLimitOrdinal θ ∧
      Dj_iterate_d k d.val X V θ θ H P ∧ Dj_core_d k ω H ∧ Dj_core_d k ω P := by
  let q : D.Domain := ⟨r,dj_core_ordinal_l Z r reg.isCardinal.1⟩
  obtain_dep ⟨t,next⟩ := ZF.exists_hartogsNumber W J q
  obtain_dep ⟨F,club⟩ := Ideal.oc_club_filter_exists_l Z r
  obtain_dep ⟨θ,T,B,le,lim,move,_,cb⟩ := (cut.iterable.diagonal_l C hw ym mr wr reg next club
    (cut.enumerable_l C hw wk card)).resolve_right (fun p => no p.1)
  obtain_dep ⟨H, full⟩ := br.full_iterate_l C hw wk card cut it lim.1 move
  obtain_dep ⟨v, ov, lv⟩ := full.stage_l.level
  exact ⟨θ, H, B, le, lim, full, cb.jensen_l Z hw ov lv, cb⟩

end YesMetaZFC.SetTheory.InnerModel
