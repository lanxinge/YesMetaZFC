import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverExclusion
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureIndexLimit
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreComplement
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinality

/-! # 反例的所有高正则迭代都给出精确的遗传小集合层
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


open Ideal
namespace Dj_break_d
variable {Q a X : M.Domain} {d : D.Domain} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
  (sq : M.IsCartesianProduct I Q d.val d.val) (bound : ∀ z, M.mem z U → M.MemberSubset z d.val)
  (cut : Dj_cutoff_d k ω d.val U V b Y) (br : Dj_break_d k ω d.val Q U a X V)
  (cc : Dj_cc_d ω d.val V)
include hw wk card sq bound cut br cc

theoremₛ no_trace_l {i θ T P} (oi : M.IsOrdinal i) (move : Dj_iterate_d k d.val Y V i θ T P) :
    ¬ Dj_core_d k ω P := by
  intro cp
  have it := br.stage.countable_iterable_l C hw cc
  obtain_dep ⟨H, full⟩ := br.full_iterate_l C hw wk card cut it oi move
  obtain_dep ⟨_, ov, lv⟩ := full.stage_l.level
  exact br.no_placement_l C hw wk card sq bound cut cc full (cp.jensen_l Z hw ov lv) cp

/-- 迭代像缺少任何一个低部子集，较高的生成鼠模型就会把后续测度带进 K。 -/
theoremₛ low_l {θ T P x} (move : Dj_iterate_d k d.val Y V θ θ T P) (xk : M.MemberSubset x θ) :
    M.mem x T ↔ Dj_lower_d k x := by
  constructor
  · intro xt
    have it := move.iterable_l Z cut.iterable
    obtain_dep ⟨_, _, _, _, _, lt, _, p, _⟩ := dj_compare_l Z move.stage_l.ordinal it it
    obtain_dep ⟨e, B, A, m, ke, xb, _⟩ := (p.iterable_l Z it).ordinal_subset_mouse_l Z hw lt
      ((p.subsets_l Z xk).mp xt) xk
    exact (dj_lower_ordinal_subset_iff_l Z hw move.stage_l.ordinal xk).mpr (.inr ⟨e, B, A, m, ke, xb⟩)
  · intro low
    apply Classical.byContradiction
    intro miss
    obtain_dep ⟨_, _, _, _, lim, p, cp⟩ := move.missing_l C hw cut.iterable low xk miss
    exact br.no_trace_l C hw wk card sq bound cut cc lim.1 p cp

theoremₛ tail_l {μ F} {r t H} (mr : M.mem μ r.val) (wr : M.mem ω r.val)
    (size : M.CardinalLessOrEqual I Y μ) (reg : M.IsRegularCardinal I r.val)
    (next : D.IsHartogsNumber J t r) (hh : H_d J t H) (club : Oc_club_filter_d r.val F) :
    ∃ P, Dj_iterate_d k d.val Y V r.val r.val H.val P ∧
      Dj_cutoff_d k ω r.val F P t.val H.val ∧ ¬ Dj_core_d k ω P := by
  have im := dj_core_inner_l Z ω
  have card' := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := r) reg.isCardinal
  obtain_dep ⟨T, P, move, it, trace, u, ou, lev⟩ :=
    cut.iterable.regular_iterate_l C hw reg wr mr size club
  have miss := br.no_trace_l C hw wk card sq bound cut cc reg.isCardinal.1 move
  have lim := move.limit_level_l Z hw (fun x xv => (cut.trace.1 x xv).1) cut.limit (cut.level_l C) ou
    (ja_value_trace_l K ou lev trace)
  obtain_dep ⟨A, power⟩ := dj_lower_power_l W r
  have abs := dj_lower_power_core_l Z hw card'.1 power
  have read x : M.mem x A.val ↔ M.MemberSubset x r.val ∧ M.mem x T :=
    (abs x).trans (and_congr_right fun sub => (br.low_l C hw wk card sq bound cut cc move sub).symm)
  obtain_dep ⟨en, j, fn, cof⟩ := move.enumerable_l Z hw (cut.enumerable_l C hw wk card)
  have dest : Dj_cutoff_d k ω r.val F P u T := by
    refine ⟨lim, lev, trace, it, ?_, ?_⟩
    · intro v vu B lb
      exact it.small_member_l C hw wr en (ja_value_mem_l K vu lb lev)
    · intro B small
      apply Classical.byContradiction
      intro no
      have pb : M.MemberSubset P B := fun x xp => Classical.byContradiction fun nx => no ⟨x, xp, nx⟩
      have sm := move.stage_l.power_small_l C hw wr card' A.property (fun x => (read x).mp) small pb
      exact miss (dj_club_recover_l C hw wr reg club trace it read mr size fn cof en sm)
  have ht := dest.height_l C hw wr card' next
  have eq := dest.hereditary_l C hw wr card' next hh
  subst u T
  exact ⟨P, move, dest, miss⟩

end Dj_break_d

end YesMetaZFC.SetTheory.InnerModel
