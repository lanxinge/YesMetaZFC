import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClubSplit

/-! # 最大 club 层的大小

对首次分裂滤子的集合取含 κ 及其元素的壳。若坍塌高度不超过最大层，
分裂集合就已属于最大层，矛盾。这给出最大层以及低部在 H(κ) 中的精确基数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC) {ω κ F b B W : M.Domain}
local_alias "z" => ZFC.models_zf_l Z
local_alias "k" => ZF.modelsKP z
local_alias "I" => kp_pair_l k

/-- 取壳后的层号不能下降，因此紧邻后继本身也有 κ 大小界。 -/
theorem Dj_club_top_d.successor_bound_l (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal I κ) (club : Oc_club_filter_d κ F)
    (top : Dj_club_top_d k κ F b B W) :
    ∃ s Y, M.SuccessorOf s b ∧ M.IsOrdinal s ∧ Ja_value_d F s Y ∧ M.CardinalLessOrEqual I Y κ := by
  let K := ZF.models_kpi_l z
  obtain_dep ⟨Y, A, _, step, ay, fresh, _, _, _, stat, _⟩ := top.split_l Z hw wk reg club
  obtain ⟨ob, lb, _, ib, _⟩ := top
  have kb := (ib.stage_l z).index
  have ky := (ja_step_spec_l K step).2.1 κ kb
  obtain_dep ⟨s, os, bs⟩ := KP.ordinal_successor_l k ob
  obtain_dep ⟨Y', ly⟩ := ja_value_exists_l K F s
  obtain rfl := ja_step_unique_l K step (ja_successor_l K ob bs lb ly)
  have ok := reg.isCardinal.1
  have inf : M.IsInfiniteCardinal I ω κ := ⟨reg.isCardinal, ZF.exists_inclusionInjection z I (ok.transitive ω wk)⟩
  obtain_dep ⟨a, X, oa, asub, lx, _, ax, small, _⟩ := ja_subset_hull_l Z hw inf ok
    (ZF.exists_inclusionInjection z I (fun _ h => h)) (fun x hx => ((club x).mp hx).1) os ly ky ay (.inl stat.1)
  have ba : M.mem b a := by
    rcases KP.ordinal_trichotomy_l k oa ob with rfl | ab | ba
    · exact (fresh (ja_value_unique_l K lx lb ▸ ax)).elim
    · exact (fresh (ja_value_mono_l K (ob.transitive a ab) lx lb A ax)).elim
    · exact ba
  have eq : a = s := by
    refine z.1.eq_of_same_members a s fun i => ⟨asub i, fun h => ?_⟩
    exact ((bs i).mp h).elim (oa.transitive b ba i) (fun hi => (z.1.eq_of_same_members i b hi).symm ▸ ba)
  subst a
  exact ⟨s, X, bs, os, lx, small⟩

theorem Dj_club_top_d.cardinal_l (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal I κ) (club : Oc_club_filter_d κ F)
    (top : Dj_club_top_d k κ F b B W) : M.IsCardinalOf I κ B := by
  let K := ZF.models_kpi_l z
  obtain_dep ⟨s, X, bs, os, lx, _, inj⟩ := top.successor_bound_l Z hw wk reg club
  obtain ⟨_, lb, _, ib, _⟩ := top
  have kb := (ib.stage_l z).index
  obtain_dep ⟨_, bx⟩ := ZF.exists_inclusionInjection z I
    (ja_value_mono_l K (os.transitive b bs.predecessor_mem) lb lx)
  exact ⟨reg.isCardinal, ZF.equinumerous_of_cardinalLessOrEqual z I
    (ZF.exists_inclusionInjection z I (ja_value_trans_l K lb κ kb)) (ZF.exists_compositionInjection z I bx inj)⟩

/-- 这里的等势在背景宇宙中计算，低部成员的判定没有使用内部幂集公理。 -/
theorem Dj_club_top_d.hereditary_cardinal_l {H : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (club : Oc_club_filter_d κ F) (top : Dj_club_top_d k κ F b B W) (hh : H_d I κ H) :
    ∃ T, M.IsCardinalOf I κ T ∧ ∀ x, M.mem x T ↔ Hmem_d I κ x ∧ Dj_lower_d k x := by
  obtain_dep ⟨T, cut⟩ := KP.intersection_exists_d k H B
  have read x : M.mem x T ↔ Hmem_d I κ x ∧ Dj_lower_d k x :=
    (cut x).trans ((and_congr (hh x) Iff.rfl).trans (and_congr_right fun hx =>
      top.hereditary_l Z hw wk reg club hx))
  have sub : M.MemberSubset κ T := fun x xk => (read x).mpr
    ⟨(hh x).mp (ZF.h_ordinal_l I z reg.isLimitOrdinal hh xk), dj_lower_ordinal_l z (reg.isCardinal.1.mem xk)⟩
  obtain_dep ⟨_, tb⟩ := ZF.exists_inclusionInjection z I (source := T) (target := B) (fun x hx => ((cut x).mp hx).2)
  obtain_dep ⟨_, bk⟩ := (top.cardinal_l Z hw wk reg club).2.symm z I
  exact ⟨T, ⟨reg.isCardinal, ZF.equinumerous_of_cardinalLessOrEqual z I
    (ZF.exists_inclusionInjection z I sub) (ZF.exists_compositionInjection z I tb bk.1)⟩, read⟩

end YesMetaZFC.SetTheory.InnerModel
