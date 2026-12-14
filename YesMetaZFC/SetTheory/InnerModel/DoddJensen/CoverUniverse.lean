import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTail
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerUniverse

/-! # 完整迹反例下核心模型等于全体低部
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

/-- 临界点取到超过传递闭包的 K 基数和原模型大小的正则基数。
此时目标既包含给定集合，该集合的背景秩也在新临界点以下。 -/
theoremₛ capture_l {x} (i : M.Domain) (oi : M.IsOrdinal i) (cx : Dj_core_d k ω x) :
    ∃ ρ T P B, M.mem i ρ ∧ Dj_iterate_d k d.val Y V ρ ρ T P ∧ V_d I ρ B ∧ M.mem x T ∧ M.mem x B := by
  let u : D.Domain := ⟨x, cx⟩
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨T, tc⟩ := ZF.tc_exists_l J W u
  obtain_dep ⟨γ, cγ, _, bij⟩ := ZFC.cardinal_rep_l J (dj_core_zfc_l C hw) T
  obtain_dep ⟨_, inj, _⟩ := ZF.exists_inverseBijectionWithPairs W J bij
  have og := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp cγ.1
  obtain_dep ⟨r₀, o₀, gi, ii⟩ : ∃ r, M.IsOrdinal r ∧ M.MemberSubset γ.val r ∧ M.MemberSubset i r := by
    rcases KP.ordinal_trichotomy_l k og oi with eq | lt | gt
    · exact ⟨i, oi, eq ▸ fun _ h => h, fun _ h => h⟩
    · exact ⟨i, oi, oi.transitive _ lt, fun _ h => h⟩
    · exact ⟨γ.val, og, fun _ h => h, og.transitive i gt⟩
  obtain_dep ⟨ρ, A, F, high, wr, reg, ha, club, ya⟩ := dj_club_above_l C hw o₀ Y
  have gr := ordinal_down_l k og reg.isCardinal.1 gi high
  obtain_dep ⟨μ, mr, sm⟩ := ZF.hmem_size_l I Z ((ha Y).mp ya)
  let r : D.Domain := ⟨ρ, dj_core_ordinal_l Z ρ reg.isCardinal.1⟩
  have cr := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := r) reg.isCardinal
  obtain_dep ⟨t, next⟩ := ZF.exists_hartogsNumber W J r
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l J W (next.isCardinal W J)
  obtain_dep ⟨P, move, _, _⟩ := br.tail_l C hw wk card sq bound cut cc mr wr sm reg next hh club
  have rt := (next.2 r cr.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  have gt := next.1.transitive r rt γ gr
  have xh : M.mem x H.val := (hh u).mpr ⟨T, γ, tc, gt, _, inj.1⟩
  obtain_dep ⟨B, rank⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  have tr := (tc.image_l (ZF.models_kpi_l W) K Subtype.val im.inj im.full).1
  have ext := KP.kp_bijection_image_l l k Subtype.val im.inj im.full inj
  exact ⟨ρ, H.val, P, B, ordinal_down_l k oi reg.isCardinal.1 ii high, move, rank, xh,
    ZF.rk_transitive_bound_l I Z tr reg.isCardinal gr ⟨_, ext.1⟩ rank x tc.2.1⟩

/-- 迭代到足够高处即可见到任意给定的 K 集合。 -/
theoremₛ core_lower_l .. (cx) : Dj_lower_d k x := by
  obtain_dep ⟨ρ, T, P, B, _, move, rank, xt, xb⟩ :=
    br.capture_l C hw wk card sq bound cut cc b cut.limit.1 cx
  exact .inr ⟨ρ, T, P, B, move.iterable_l Z cut.iterable, rank, xt, xb⟩

theoremₛ universe_l (x : M.Domain) : Dj_lower_d k x ↔ Dj_core_d k ω x :=
  dj_lower_eq_l C hw (fun _ => br.core_lower_l C hw wk card sq bound cut cc) x

/-- 每一阶段都容纳 K 中由该临界点以下秩的对象组成的任意集合。 -/
theoremₛ read_l {i r T P H x} (move : Dj_iterate_d k d.val Y V i r T P)
    (rank : V_d I r H) (cx) (sub : M.MemberSubset x H) : M.mem x T := by
  have oi : M.IsOrdinal i := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, step, rec, _⟩ := move
    exact ((dj_history0_iff_l k).mp rec).diagram.order.ordinal.mem step.predecessor_mem
  obtain_dep ⟨_, _, _, _, ij, later, _, xt, _⟩ := br.capture_l C hw wk card sq bound cut cc i oi cx
  exact move.later_rank_l Z ij later rank sub xt

end Dj_break_d

end YesMetaZFC.SetTheory.InnerModel
