import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClubBound

/-! # 低部的秩切片与最大层的迭代

若一个精确读出低部秩段的层还有真延长，延长层内的秩表就能把该秩段收为一个集合。
迭代不改变临界点以下的秩段，故缺少一个秩切片就迫使所有更高正则基数处的
最大层都来自同一个前鼠模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}}

structure Dj_club_tail_d (k : M.Models KP) (ω κ F b B W : M.Domain) : Prop where
  above : M.mem ω κ
  regular : M.IsRegularCardinal (kp_pair_l k) κ
  club : Oc_club_filter_d κ F
  top : Dj_club_top_d k κ F b B W
  higher : ∀ δ P, M.mem κ δ → M.IsRegularCardinal (kp_pair_l k) δ → Oc_club_filter_d δ P →
    ∃ a Y U, Dj_iterate_d k κ B W δ δ Y U ∧ Dj_club_top_d k δ P a Y U

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

/-- 有真延长时只用下一层中的秩表，不需要在前鼠模型中预设分离或幂集公理。 -/
private theorem dj_lower_cut_or_top_l {r V κ F b B W : M.Domain}
    (rank : V_d I r V) (rk : M.mem r κ) (ob : M.IsOrdinal b) (lb : Ja_value_d F b B)
    (cb : Ra_cut_d F B W) (ib : Dj_iterable_d k κ B W)
    (read : ∀ x, M.mem x V → (M.mem x B ↔ Dj_lower_d k x)) :
    (∃ T, Dj_lower_d k T ∧ ∀ x, M.mem x T ↔ M.mem x V ∧ Dj_lower_d k x) ∨
      Dj_club_top_d k κ F b B W := by
  classical
  by_cases ext : ∃ a, Dj_club_wit_d k κ F κ a ∧ M.mem b a
  · obtain_dep ⟨a, ⟨oa, Y, U, iy, _, ly, ky⟩, ba⟩ := ext
    have by' := ja_value_mem_l K ba lb ly
    obtain_dep ⟨T, ty, cut⟩ := ja_rank_cut_l Z oa ly by' (ja_value_trans_l K ly κ ky r rk) rank
    obtain_dep ⟨H, hh⟩ := ZF.v_exists_l I Z (iy.stage_l Z).ordinal
    have th := (ZF.v_unfold_l I Z hh T).mpr ⟨r, V, rk, rank, fun x hx => ((cut x).mp hx).1⟩
    exact .inl ⟨T, .inr ⟨κ, Y, U, H, iy, hh, ty, th⟩,
      fun x => (cut x).trans (and_congr_right (read x))⟩
  · refine .inr ⟨ob, lb, cb, ib, fun a ha => ?_⟩
    rcases KP.ordinal_trichotomy_l k ha.1 ob with rfl | ab | ba
    · exact fun _ h => h
    · exact ob.transitive a ab
    · exact (ext ⟨a, ha, ba⟩).elim

private theorem dj_lower_pure_cut_l {r V : M.Domain} (rank : V_d I r V)
    (no : ¬ ∃ D X U, Dj_iterable_d k D X U) :
    ∃ T, Dj_lower_d k T ∧ ∀ x, M.mem x T ↔ M.mem x V ∧ Dj_lower_d k x := by
  obtain_dep ⟨E, empty⟩ := KP.exists_empty k
  have eq x : Ja_member_d E x ↔ Dj_lower_d k x := by
    constructor
    · rintro ⟨a, X, oa, lev, xx⟩
      exact .inl ⟨a, X, ⟨oa, ja_empty_l K empty lev⟩, xx⟩
    · rintro (⟨a, X, ⟨oa, lev⟩, xx⟩ | ⟨D, X, U, _, it, _⟩)
      · obtain_dep ⟨Y, ly⟩ := ja_value_exists_l K E a
        exact ⟨a, Y, oa, ly, jh_value_unique_l K lev (ja_empty_l K empty ly) ▸ xx⟩
      · exact (no ⟨D, X, U, it⟩).elim
  obtain_dep ⟨T, ht, cut⟩ := ja_member_rank_cut_l Z E rank
  exact ⟨T, (eq T).mp ht, fun x => (cut x).trans (and_congr Iff.rfl (eq x))⟩

section
variable (C : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l C
local_alias "l" => ZF.modelsKP z
local_alias "J" => kp_pair_l l

/-- 缺少一个秩切片时，同一源层的迭代在其后每个正则基数上都是最大层。 -/
theorem dj_lower_rank_or_tail_l {ω r V : M.Domain} (hw : M.IsOmega ω) (rank : V_d J r V) :
    (∃ T, Dj_lower_d l T ∧ ∀ x, M.mem x T ↔ M.mem x V ∧ Dj_lower_d l x) ∨
      ∃ κ F b B W, M.mem r κ ∧ Dj_club_tail_d l ω κ F b B W := by
  classical
  by_cases has : ∃ D X U, Dj_iterable_d l D X U
  · obtain_dep ⟨_, _, _, it⟩ := has
    obtain_dep ⟨κ, F, b, B, W, rk, wk, reg, club, ob, lb, cb, ib, read⟩ := dj_lower_club_stage_l C hw rank it
    apply Classical.or_iff_not_imp_left.mpr
    intro miss
    have top := (dj_lower_cut_or_top_l z rank rk ob lb cb ib read).resolve_left miss
    obtain_dep ⟨_, eq⟩ := (top.cardinal_l C hw wk reg club).2.symm z J
    refine ⟨κ, F, b, B, W, rk, wk, reg, club, top, fun δ P kd rd cp => ?_⟩
    have down := rd.isCardinal.1.transitive κ kd
    obtain_dep ⟨Y, U, move, iy, cy, a, oa, ly⟩ :=
      ib.regular_iterate_l C hw rd (down ω wk) kd ⟨_, eq.1⟩ cp
    have trace x (xv : M.mem x V) := (move.low_rank_l z (.inl rk) rank x xv).symm.trans (read x xv)
    exact ⟨a, Y, U, move, (dj_lower_cut_or_top_l z rank (down r rk) oa ly cy iy trace).resolve_left miss⟩
  · exact .inl (dj_lower_pure_cut_l z rank has)

end
end YesMetaZFC.SetTheory.InnerModel
