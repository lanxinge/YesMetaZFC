import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetHull

/-! # 在临界点上保留给定子集或二元关系的初段

取 κ 和给定关系生成的 Σ₁ 壳。坍塌逐点固定 κ，并且把 κ 送到 κ，
因而谓词在坍塌层上恰为原来的迹。所得初段和测度迹都在 K。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω κ X U : M.Domain}

/-- 从 κ 和任意一个参数取壳。临界点原像既不可能在 κ 以下，也不可能在其上，
故坍塌谓词就是原谓词的迹，整个坍塌是一个可迭代初段。 -/
theoremₛ Dj_iterable_d.critical_core_l {a p} (hw : M.IsOmega ω)
    (it : Dj_iterable_d k κ X U) (oa : M.IsOrdinal a) (lx : Ja_value_d U a X) (px : M.mem p X) :
    ∃ A H Y V f b u, Ra_cut_d U X A ∧ Ra_c1_d k ω A a X κ p H Y V f b ∧
      Rd_entry_d κ κ f ∧ Rd_entry_d u p f ∧ Ja_value_d U b Y ∧ Ra_cut_d U Y V ∧
      Dj_iterable_d k κ Y V ∧ Ra_generated_d k ω V Y κ u := by
  have st := it.stage_l Z
  have tx := ja_value_trans_l K lx
  obtain_dep ⟨c, A, R, src⟩ := dj_stage_model_exists_l Z st
  have lev := ja_value_trace_l K oa lx src.1
  obtain_dep ⟨H, Y, V, f, b, core⟩ := ra_c1_exists_l Z hw oa lev src.2 st.ordinal.transitive
    (tx κ st.index) px
  obtain ⟨ob, ly, ba⟩ := core.level
  obtain_dep ⟨u, d, S, β, L, T, sy, m, up, seed, oβ, order, hull⟩ := core.generated_l Z hw oa lev src.2
  obtain_dep ⟨γ, dst, gk⟩ := st.pullback_l Z src ob ly sy m
  have g := m.s0_l I
  have ty := ja_value_trans_l K ly
  have kg : M.MemberSubset κ γ := fun i ik => (g.mem_l k sy src.2 (core.fixed i ik) gk).mpr ik
  have eq : γ = κ := by
    rcases KP.ordinal_trichotomy_l k dst.ordinal st.ordinal with eq | lt | gt
    · exact eq
    · exact (KP.mem_irrefl_d k γ (kg γ lt)).elim
    · obtain_dep ⟨i, _, ki⟩ := g.inject.1.2.2 κ (ty γ dst.index κ gt)
      have ik := (g.mem_l k sy src.2 ki gk).mp gt
      exact (KP.mem_irrefl_d k κ ((g.inject.2 κ i i ki (core.fixed i ik)).symm ▸ ik)).elim
  subst γ
  have same {x y} (xy : Rd_entry_d x y f) := g.low_subset_l Z sy src.2 ty tx core.fixed gk xy
  have test x (hx : M.mem x Y) : M.mem x V ↔ M.mem x U := by
    obtain_dep ⟨y, yx, xy⟩ := g.inject.1.2.2 x hx
    have iff' := (g.pred_l k sy src.2 xy).trans ((ra_cut_iff_l.mp src.1 y).trans (and_iff_right yx))
    constructor
    · intro xv
      have e := same xy (.inl (dst.ultra.base.bounds x xv))
      exact e.symm ▸ iff'.mp xv
    · intro xu
      have e := same xy (.inl (st.ultra.base.bounds x xu))
      exact iff'.mpr (e ▸ xu)
  have level := ja_value_congr_l K ob ly test
  have cut : Ra_cut_d U Y V := ⟨fun x xv => ⟨sy.2.1 x xv, (test x (sy.2.1 x xv)).mp xv⟩,
    fun x hx => (test x hx).mpr⟩
  have inner := it.initial_l Z ⟨b, a, ob, oa, ba, level, lx, cut⟩ dst.index
  have vv : Ra_cut_d V Y V := ⟨fun x hx => ⟨sy.2.1 x hx, hx⟩, fun _ _ hx => hx⟩
  exact ⟨A, H, Y, V, f, b, u, src.1, core, gk, up, level, cut, inner, V, β, L, T, vv, oβ, order, seed, hull⟩

/-- 返回实际初段索引及携带给定关系的生成层，而不要求原层可枚举。 -/
theoremₛ Dj_iterable_d.critical_segment_l {a Q p} (hw it oa lx)
    (sq : M.IsCartesianProduct I Q κ κ) (px)
    (small : M.MemberSubset p κ ∨ M.MemberSubset p Q) :
    ∃ b Y V, M.IsOrdinal b ∧ M.MemberSubset b a ∧ Ja_value_d U b Y ∧ Ra_cut_d U Y V ∧
      M.mem κ Y ∧ M.mem p Y ∧ Dj_core_d k ω Y ∧ Dj_core_d k ω V ∧ Ra_generated_d k ω U Y κ p := by
  obtain_dep ⟨A, H, Y, V, f, b, u, _, core, gk, up, level, cut, inner, W, β, L, T, tr, oβ, order,
    seed, hull⟩ := it.critical_core_l Z hw oa lx px
  obtain_dep ⟨_, _, _, _, sy, sx, m⟩ := core.embedding
  have vv : Ra_cut_d V Y V := ⟨fun x hx => ⟨sy.2.1 x hx, hx⟩, fun _ _ hx => hx⟩
  obtain rfl := ra_cut_unique_l Z.1 vv tr
  have g := m.s0_l I
  have ty := ja_value_trans_l K level
  have tx := ja_value_trans_l K lx
  have pu : u = p := small.elim (fun pk => g.low_subset_l Z sy sx ty tx core.fixed gk up (.inr pk))
    (g.low_relation_l Z sy sx ty tx core.fixed (ja_value_closed_l K core.level.1 level).1 sq up)
  subst u
  obtain_dep ⟨s, mouse, base, trace⟩ := inner.critical_hull_l Z hw sy.2.1 oβ order seed hull
  exact ⟨b, Y, V, core.level.1, core.level.2.2, level, cut, (inner.stage_l Z).index,
    g.inject.1.input_mem_of_pairMember up, dj_core_of_single_l Z (.inr ⟨s, mouse, base⟩),
    dj_core_of_single_l Z (.inr ⟨s, mouse, trace⟩), V, β, L, T, cut, oβ, order, seed, hull⟩

end YesMetaZFC.SetTheory.InnerModel
