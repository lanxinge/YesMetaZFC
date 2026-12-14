import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClubSplit
import YesMetaZFC.Model.SetTheory.EM.ShiftClubTruth

/-! # 有限支撑的临界点移位使闭无界滤子越过一个 Jensen 后继层
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X H S F a Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
open Ideal

variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
  (club : Oc_club_filter_d κ F) (s : Fs_layer_d k ω κ X H S)
include hw wk reg club s

/-- 对整个后继层取迹，包括有限闭包中刚出现的集合的测度截面。 -/
theoremₛ fs_step_stationary_l (step : Ja_step_d F X Y) {B} (by' : M.mem B Y)
    (st : Oc_stationary_d κ B) : M.mem B F := by
  obtain_dep ⟨D, cd, bd⟩ := (s.algebra_l C hw wk reg).successor_l Z hw
    (fun h => s.trace_l C hw wk reg h club) (by
      intro T
      obtainₛ A, read := ⟪i ∈ ω | ∀ B, rd_entry0_sat_l(i,B,T) → ∃ D,
        (Formula.satisfies_isTransitive_iff(D) ∧ X ⊆ D ∧ ∃ R Q,
          Fs_good_d(κ,H,R) ∧ Fs_good_d(κ,H,Q) ∧ Rj_table_d(X,D,R,Q)) ∧ B ∈ D⟫
      exact ⟨A,read⟩) step by'
  obtain ⟨h⟩ := cd.chart_l
  exact s.stationary_l C hw wk reg h club bd st

theoremₛ fs_step_iterable_l (oa : M.IsOrdinal a) (lx : Ja_value_d F a X) (step) :
    ∃ U, Ra_cut_d F Y U ∧ Dj_iterable_d k κ Y U := by
  obtain_dep ⟨b, ob, ab⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨B, lb⟩ := ja_value_exists_l K F b
  obtain rfl := ja_step_unique_l K step (ja_successor_l K oa ab lx lb)
  obtain_dep ⟨U, cut⟩ := ra_cut_exists_l k F Y
  have ky := (ja_step_spec_l K step).2.1 κ s.index
  exact ⟨U,cut,dj_club_of_stationary_l C hw wk reg club ob lb ky cut
    (fun _ by' st => fs_step_stationary_l C hw wk reg club s step by' st)⟩

end YesMetaZFC.SetTheory.InnerModel
