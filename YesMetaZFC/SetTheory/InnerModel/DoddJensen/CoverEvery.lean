import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverUniverse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffInaccessible
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRegular

/-! # 完整迹反例的每个迭代阶段都是 K 中精确的遗传片段

过渡图逐点固定低秩对象，故任意较晚阶段的低秩关系已经在该阶段内。
先排除短共尾函数，再用 Cantor 定理排除完整测度迹落进小集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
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

variable {i T P : M.Domain} {r : D.Domain} (p : Dj_iterate_d k d.val Y V i r.val T P)
include p

theoremₛ reg_l : D.IsRegularCardinal J r := by
  have st := p.stage_l
  apply Dj_lift_d.core_regular_l Z hw st.limit_l
  intro α f ar cf fn un
  obtain_dep ⟨R, rank⟩ := ZF.v_exists_l I Z st.ordinal
  have small : M.MemberSubset f R := by
    intro z zf
    obtain_dep ⟨x, y, tag⟩ := fn.1.1 z zf
    have xy : Rd_entry_d x y f := ⟨z, tag, zf⟩
    have xr := st.ordinal.transitive α ar x (fn.input_mem_of_pairMember xy)
    exact ZF.v_kpair_mem_l Z st.limit_l rank (ZF.v_ordinal_mem_l I Z rank xr)
      (ZF.v_ordinal_mem_l I Z rank (fn.output_mem_of_pairMember xy)) tag
  have ft := br.read_l C hw wk card sq bound cut cc p rank cf small
  obtain_dep ⟨z, zr, bd⟩ := st.bounded_l Z ar ft (fn0_of_function_l k fn)
  obtain_dep ⟨x, _, y, _, xy, zy⟩ := un z zr
  exact KP.mem_irrefl_d k z ((st.ordinal.mem zr).transitive y (bd _ _ xy) z zy)

theoremₛ stage_cut_l {t} (next : D.IsHartogsNumber J t r) :
    M.mem ω r.val ∧ Dj_cutoff_d k ω r.val P P t.val T := by
  have cr := (br.reg_l C hw wk card sq bound cut cc p).isCardinal
  obtain_dep ⟨f, leg⟩ := p.leg_l Z
  obtain ⟨base, pt, _, fix⟩ := leg.base_l Z (fun x xv => (cut.trace.1 x xv).1)
  obtain_dep ⟨_, _, _, _, src, dst, emb⟩ := base.graph
  have wr := (emb.mem_l k src dst (fix ω wk) base.move).mp wk
  have it := p.iterable_l Z cut.iterable
  obtain_dep ⟨a', oa, lt⟩ := p.stage_l.level
  have lim := p.limit_level_l Z hw (fun x xv => (cut.trace.1 x xv).1) cut.limit (cut.level_l C) oa lt
  have en := (p.enumerable_l Z hw (cut.enumerable_l C hw wk card)).1
  have dest : Dj_cutoff_d k ω r.val P P a' T := by
    refine ⟨lim, lt, ⟨fun x xp => ⟨pt x xp, xp⟩, fun _ _ xp => xp⟩, it, ?_, ?_⟩
    · intro u ua A la
      exact it.small_member_l C hw wr en (ja_value_mem_l K ua la lt)
    · intro A small
      apply Classical.byContradiction
      intro no
      have pa : M.MemberSubset P A := fun x xp => Classical.byContradiction fun nx => no ⟨x, xp, nx⟩
      obtainₛ H, pow := ⟪𝒫(r)⟫ via W
      obtain_dep ⟨B, rank⟩ := ZF.v_exists_l I Z p.stage_l.ordinal
      have all x (xh : M.mem x H.val) : M.MemberSubset x r.val ∧ M.mem x T := by
        have cx := H.property.transitive_l Z xh
        have sub : M.MemberSubset x r.val := fun y yx => (pow ⟨x, cx⟩).mp xh ⟨y, cx.transitive_l Z yx⟩ yx
        exact ⟨sub, br.read_l C hw wk card sq bound cut cc p rank cx
          (fun y yx => ZF.v_ordinal_mem_l I Z rank (sub y yx))⟩
      have low := p.stage_l.power_small_l C hw wr cr H.property all small pa
      have bad := ZF.cardinalLess_powerSet W J pow
      exact bad.2 (ZF.equinumerous_of_cardinalLessOrEqual W J bad.1 (dj_small_core_l Z hw low))
  have eq := dest.height_l C hw wr cr next
  exact ⟨wr, eq ▸ dest⟩

theoremₛ stage_l {t H} (next) (hh : H_d J t H) :
    D.IsRegularCardinal J r ∧ D.IsStrongLimitCardinal J r ∧ T = H.val ∧
    Dj_cutoff_d k ω r.val P P t.val T ∧ ¬ Dj_core_d k ω P := by
  have reg := br.reg_l C hw wk card sq bound cut cc p
  obtain ⟨wr, dest⟩ := br.stage_cut_l C hw wk card sq bound cut cc p next
  have oi : M.IsOrdinal i := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, step, rec, _⟩ := p
    exact ((dj_history0_iff_l k).mp rec).diagram.order.ordinal.mem step.predecessor_mem
  exact ⟨reg, dest.strong_limit_l C hw wr reg.isCardinal, dest.hereditary_l C hw wr reg.isCardinal next hh,
    dest, br.no_trace_l C hw wk card sq bound cut cc oi p⟩

/-- 后继的共尾度界来自原层到这个目标的共尾箭头，不要求目标临界点在背景中正则。 -/
theoremₛ small_cof_l {μ} {u}
    (next : D.IsHartogsNumber J u r) (om : M.IsOrdinal μ) (size : M.CardinalLessOrEqual I Y μ) :
    ¬ Fc_high_d I μ u.val := by
  intro high
  obtain ⟨wr, dest⟩ := br.stage_cut_l C hw wk card sq bound cut cc p next
  have cr := (br.reg_l C hw wk card sq bound cut cc p).isCardinal
  obtainₛ L, pow := ⟪𝒫(r)⟫ via W
  have sub : M.MemberSubset L.val T := by
    intro x xl
    have cx := L.property.transitive_l Z xl
    exact (dest.power_l C hw wr cr (x := x) (fun y yx =>
      (pow ⟨x, cx⟩).mp xl ⟨y, cx.transitive_l Z yx⟩ yx)).mpr cx
  obtain_dep ⟨en, f, fn, cof⟩ := p.enumerable_l Z hw (cut.enumerable_l C hw wk card)
  have sm := dj_core_cover_small_l C hw (P := L) cr wr next om high size fn cof
    (fun _ => dest.iterable.small_member_l C hw wr en) sub
  have bad := ZF.cardinalLess_powerSet W J pow
  exact bad.2 (ZF.equinumerous_of_cardinalLessOrEqual W J bad.1 (dj_small_core_l Z hw sm))

omit p in
/-- 包括背景中的奇异基数。它们和后继基数都只能在 K 中表现为不可达基数。 -/
theoremₛ cardinal_l .. (om size)
    (mr : M.mem μ r.val) (wr : M.mem ω r.val) (cr : M.IsCardinal I r.val) :
    D.IsRegularCardinal J r ∧ D.IsStrongLimitCardinal J r ∧
    (∀ u : D.Domain, D.IsHartogsNumber J u r → ¬ Fc_high_d I μ u.val) ∧
    ∃ B A, Dj_iterate_d k d.val Y V r.val r.val B A := by
  obtain_dep ⟨α, L, Q', G, R, H, step, rec, row⟩ := cut.iterable.cardinal_fixed_l C hw wr cr mr size
  obtain_dep ⟨B, A, c, S, loc⟩ := ((dj_history0_iff_l k).mp rec).at_index_l row
  have it : Dj_iterate_d k d.val Y V r.val r.val B A := ⟨α, L, Q', G, R, H, c, S, step, rec, loc⟩
  obtain_dep ⟨t, next⟩ := ZF.exists_hartogsNumber W J r
  obtain_dep ⟨E, hh⟩ := ZF.h_exists_l J W (next.isCardinal W J)
  obtain ⟨reg, strong, _⟩ := br.stage_l C hw wk card sq bound cut cc it next hh
  exact ⟨reg, strong, (fun _ h => br.small_cof_l C hw wk card sq bound cut cc it h om size), B, A, it⟩

end Dj_break_d

end YesMetaZFC.SetTheory.InnerModel
