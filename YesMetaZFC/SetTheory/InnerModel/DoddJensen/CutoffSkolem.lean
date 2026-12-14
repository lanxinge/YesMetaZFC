import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCutoff
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHullBounded
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull

/-! # 逃逸测度的初段与规范壳
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_cutoff_d
variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (cut : Dj_cutoff_d k ω κ U V b Y)
include hw wk cut

omit hw wk in
theoremₛ level_l : Ja_value_d V b Y := ja_value_trace_l K cut.limit.1 cut.layer cut.trace

/-- 任意参数的第一核都是严格初段，否则完整测度迹被一个 K 小集容纳。 -/
theoremₛ core_l {p} (py : M.mem p Y) :
    ∃ H T W j d u, Ra_c1_d k ω V b Y κ p H T W j d ∧ M.mem d b ∧ Ja_value_d V d T ∧
      Ra_cut_d V T W ∧ Rd_entry_d κ κ j ∧ Rd_entry_d u p j ∧ Ra_generated_d k ω W T κ u := by
  have ly := cut.level_l C
  obtain_dep ⟨A, H, T, W, j, d, u, tr, core, fixed, up, lt, trace, it, gen⟩ :=
    cut.iterable.critical_core_l Z hw cut.limit.1 ly py
  have vv : Ra_cut_d V Y V := ⟨fun x xv => ⟨(cut.trace.1 x xv).1, xv⟩, fun _ _ xv => xv⟩
  obtain rfl := ra_cut_unique_l Z.1 vv tr
  obtain_dep ⟨x, xv, miss⟩ := cut.escape T (it.critical_small_l C hw wk gen)
  have db : M.mem d b := by
    rcases KP.ordinal_trichotomy_l k core.level.1 cut.limit.1 with eq | lt' | gt
    · exact (miss (ja_value_unique_l K ly (eq ▸ lt) ▸ (cut.trace.1 x xv).1)).elim
    · exact lt'
    · exact (KP.mem_irrefl_d k b (core.level.2.2 b gt)).elim
  exact ⟨H, T, W, j, d, u, core, db, lt, trace, fixed, up, gen⟩

/-- 给定任意集合，先在它上面选择一个新的测度一集，再取这个参数的核。
参数被逐点固定，故得到包含原集合且由 κ 及单一参数生成的真初段。 -/
theoremₛ generated_l {x} (xy : M.mem x Y) :
    ∃ T W p a L S, M.mem T Y ∧ M.TransitiveSet T ∧ M.mem x T ∧ M.mem W Y ∧ M.mem L Y ∧ M.mem p Y ∧
      M.IsOrdinal a ∧ Ra_order_value_d W a T L ∧ (∀ z, M.mem z S ↔ M.mem z κ ∨ z = p) ∧
      Ra_sw_hull_d k ω W T L S T := by
  have ly := cut.level_l C
  have cl := ja_value_closed_l K cut.limit.1 ly
  have ty := ja_value_trans_l K ly
  obtain_dep ⟨c, cb, B, lb, xb⟩ := (ja_limit_l K cut.limit cut.layer x).mp xy
  obtain_dep ⟨p, pv, miss⟩ := cut.escape B (cut.before c cb B lb)
  have py := (cut.trace.1 p pv).1
  obtain_dep ⟨H, T, W, j, d, u, core, db, lt, trace, fixed, up, R, a, L, S, tr, oa, order, seed, hull⟩ :=
    cut.core_l C hw wk py
  obtain_dep ⟨_, _, _, _, s, t, f⟩ := core.embedding
  have ww : Ra_cut_d W T W := ⟨fun z hz => ⟨s.2.1 z hz, hz⟩, fun _ _ hz => hz⟩
  obtain rfl := ra_cut_unique_l Z.1 ww tr
  have tt := ja_value_trans_l K lt
  have eq := (f.s0_l I).low_subset_l Z s t tt ty core.fixed fixed up
    (.inr ((cut.iterable.stage_l Z).ultra.base.bounds p pv))
  subst u
  have ty' := ja_value_mem_l K db lt ly
  have wy := cl.2 T ty' W trace
  have by' := ja_value_mono_l K (cut.limit.1.transitive c cb) lb cut.layer
  have lc := ja_value_congr_l K (cut.limit.1.mem cb) lb fun z hz =>
    ((ra_cut_iff_l.mp cut.trace z).trans (and_iff_right (by' z hz))).symm
  have pt := f.inject.1.input_mem_of_pairMember up
  have xt : M.mem x T := by
    rcases cut.limit.1.compare_eq_l Z.1 cb db with eq | cd | dc
    · exact (miss (ja_value_unique_l K lt (eq ▸ lc) ▸ pt)).elim
    · exact ja_value_mono_l K (core.level.1.transitive c cd) lc lt x xb
    · exact (miss (ja_value_mono_l K ((cut.limit.1.mem cb).transitive d dc) lt lc p pt)).elim
  exact ⟨T, W, p, a, L, S, ty', tt, xt, wy, order.mem_l K cl.1 ty wy ty' oa, py, oa, order, seed, hull⟩

end Dj_cutoff_d

end YesMetaZFC.SetTheory.InnerModel
