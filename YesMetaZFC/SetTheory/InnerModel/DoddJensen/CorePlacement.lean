import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ClubRecovery
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSmallCover
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreIterates

/-! # 高共尾度窗口中的迭代测度落在 K
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ D X U κ Y V : M.Domain} (C : M.Models ZFC)
open Ideal
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "N" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

/-- 若某个低部子集尚未出现，取保留它的生成鼠模型作比较。
原迭代必须严格较短，比较阶段的测度也是 K 中测度的一个截面。 -/
theoremₛ Dj_iterate_d.missing_l {x} (it : Dj_iterable_d k D X U)
    (move : Dj_iterate_d k D X U κ κ Y V) (low : Dj_lower_d k x)
    (xk : M.MemberSubset x κ) (miss : ¬ M.mem x Y) :
    ∃ θ T B, M.mem κ θ ∧ M.IsLimitOrdinal θ ∧ Dj_iterate_d k D X U θ θ T B ∧ Dj_core_d k ω B := by
  have ok := move.stage_l.ordinal
  obtain_dep ⟨d, A, P, H, src, rk, xa, xh⟩ := (dj_lower_iff_l Z it).mp low
  obtain_dep ⟨_, _, _, _, _, ku, _, p, _⟩ := dj_compare_l Z ok src src
  obtain_dep ⟨b, S, F, mouse, kb, xs, _⟩ := (p.iterable_l Z src).ordinal_subset_mouse_l Z hw ku
    ((p.low_rank_l Z (.inr rfl) rk x xh).mp xa) xk
  obtain_dep ⟨θ, T, B, R, A', kt, lim, first, second, cmp⟩ := dj_compare_l Z ok it mouse.2.1
  have xr := (second.subsets_l Z (fun i hi =>
    (mouse.2.1.stage_l Z).ordinal.transitive κ kb i (xk i hi))).mp xs
  have notT : ¬ M.mem x T := fun xt => miss ((move.later_subsets_l Z kt first xk).mpr xt)
  obtain_dep ⟨_, _, oa, _, _, lt, _, cut⟩ := cmp.resolve_right (by
    rintro ⟨_, _, _, _, le, lr, lt, _⟩
    exact notT (ja_value_mono_l K le lr lt x xr))
  have ca := (mouse.iterate_core_l Z hw lim.1 second).2
  exact ⟨θ, T, B, kt, lim, first, ca.cut_l Z hw (ca.jensen_l Z hw oa lt) cut⟩

/-- 先迭代到正则 κ。若已含低部的全部 κ 子集，利用后继处的共尾度和单列判别
恢复测度。否则较大鼠模型在更高阶段直接给出所需的谓词。 -/
theoremₛ Dj_iterable_d.placement_l {d t} (om : M.IsOrdinal μ)
    (size : M.CardinalLessOrEqual I X μ) (mk : M.mem μ d.val) (wk : M.mem ω d.val)
    (reg : M.IsRegularCardinal I d.val) (next : N.IsHartogsNumber J t d)
    (high : Fc_high_d I μ t.val) (it) (en : Ra_enumerable_d D X) :
    ∃ θ T B, (d.val = θ ∨ M.mem d.val θ) ∧ M.IsLimitOrdinal θ ∧ Dj_iterate_d k D X U θ θ T B ∧
      Dj_core_d k ω T ∧ Dj_core_d k ω B := by
  have im := dj_core_inner_l Z ω
  have card := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) reg.isCardinal
  obtain_dep ⟨F, club⟩ := oc_club_filter_exists_l Z d.val
  obtain_dep ⟨Y, V, move, dest, cut, _⟩ := it.regular_iterate_l C hw reg wk mk size club
  obtain_dep ⟨P, power⟩ := dj_lower_power_l W d
  have abs := dj_lower_power_core_l Z hw card.1 power
  suffices step : ∃ θ T B, (d.val = θ ∨ M.mem d.val θ) ∧ M.IsLimitOrdinal θ ∧
      Dj_iterate_d k D X U θ θ T B ∧ Dj_core_d k ω B by
    obtain_dep ⟨θ, T, B, le, lim, p, cb⟩ := step
    obtain_dep ⟨a, oa, lt⟩ := p.stage_l.level
    exact ⟨θ, T, B, le, lim, p, cb.jensen_l Z hw oa lt, cb⟩
  by_cases all : M.MemberSubset P.val Y
  · obtain_dep ⟨enum, j, fn, cof⟩ := move.enumerable_l Z hw en
    have sm := dj_core_cover_small_l C hw card wk next om high size fn cof
      (fun _ => dest.small_member_l C hw wk enum) all
    have read x : M.mem x P.val ↔ M.MemberSubset x d.val ∧ M.mem x Y := by
      refine ⟨fun hx => ⟨((abs x).mp hx).1, all x hx⟩, ?_⟩
      rintro ⟨xk, xy⟩
      obtain_dep ⟨_, _, _, _, _, kd, _, p, _⟩ := dj_compare_l Z reg.isCardinal.1 dest dest
      obtain_dep ⟨a, B, E, m, ka, xb, _⟩ := (p.iterable_l Z dest).ordinal_subset_mouse_l Z hw kd
        ((p.subsets_l Z xk).mp xy) xk
      exact (abs x).mpr ⟨xk, (dj_lower_ordinal_subset_iff_l Z hw reg.isCardinal.1 xk).mpr
        (.inr ⟨a, B, E, m, ka, xb⟩)⟩
    exact ⟨d.val, Y, V, .inl rfl, reg.isLimitOrdinal, move,
      dj_club_recover_l C hw wk reg club cut dest read mk size fn cof enum sm⟩
  · have miss : ∃ x, M.mem x P.val ∧ ¬ M.mem x Y := Classical.byContradiction fun no =>
      all fun x hx => Classical.byContradiction fun ny => no ⟨x, hx, ny⟩
    obtain_dep ⟨x, xp, ny⟩ := miss
    obtain ⟨xk, low⟩ := (abs x).mp xp
    obtain_dep ⟨θ, T, B, kt, lim, p, cb⟩ := move.missing_l C hw it low xk ny
    exact ⟨θ, T, B, .inr kt, lim, p, cb⟩

end YesMetaZFC.SetTheory.InnerModel
