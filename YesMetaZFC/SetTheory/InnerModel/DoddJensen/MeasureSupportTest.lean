import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSupportSeed
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureFiniteGeneration

/-! # 坍塌前的有限支撑检验

已形成的阶段使用临界点列。若下一阶段只有原商，就在末坐标上使用
当前测度的实际见证。两种检验都能把有界关系拉回原层的同一测度一集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

def Dj_probe_d (Z : M.Models ZF) (K j b W m : M.Domain) (test : M.Domain → Prop) : Prop :=
  (∃ t, Dj_seeds_d Z K j b m t ∧ test t) ∨
  ∃ n s A, M.SuccessorOf m n ∧ Dj_seeds_d Z K j b n s ∧ M.mem A W ∧
    ∀ a, M.mem a A → ∀ t, Ra_fs_append_d n s t a → test t

namespace Dj_history_d
variable (Z : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l Z
local_alias "k" => ZF.modelsKP z
local_alias "I" => kp_pair_l k
variable {ω κ X U α L Q G K V o c R j b Y W d S f : M.Domain}
  (h : Dj_history_d k κ X U α L Q G K V)
  (hw : M.IsOmega ω) (sample : Nm_sample_d I ω κ U) (zero : ∀ x, ¬ M.mem x o)
  (so : Dj_at_d Q K V o κ X U c R) (sj : Dj_at_d Q K V j b Y W d S) (oj : It_map_d G o j f)
include h hw sample zero so sj oj

/-- 原商中的最后一次测度量化由第 j 层直接读取。 -/
theorem measure_probe_l {m E E' : M.Domain} (hm : M.mem m ω) (ee : Rd_entry_d E E' f)
    (probe : Dj_probe_d z K j b W m (fun t => M.mem t E')) : Nm_large_d z m E U := by
  rcases probe with ⟨t, seeds, te⟩ | ⟨n, s, A, succ, seeds, aw, test⟩
  · balance [Iff.mp, h.measure_seed_l, sj.1]
  have hn := hw.transitive k m hm n succ.predecessor_mem
  have src := (h.stages o κ X U c R so).1
  have dst := (h.stages j b Y W d S sj).1
  obtain_dep ⟨β, ob, lev⟩ := src.level
  obtain_dep ⟨_, _, lev'⟩ := dst.level
  have tr := ja_value_trans_l (ZF.models_kpi_l z) lev
  have nk := hw.subset_limitOrdinal k src.limit_l n hn
  have fn := h.arrow_function_l oj so sj
  obtain_dep ⟨P, px, space⟩ := ja_finite_space_l z hw ob lev src.index hn
  obtain_dep ⟨H, J, B, hx, jx, bx, cut, tab⟩ := ja_last_table_l z ob lev src.index
    (tr κ src.index n nk) px (fn.input_mem_of_pairMember ee)
  obtain_dep ⟨P', _, pp⟩ := fn.2.2 P px
  obtain_dep ⟨H', hy, hh⟩ := fn.2.2 H hx
  obtain_dep ⟨J', _, jj⟩ := fn.2.2 J jx
  obtain_dep ⟨B', _, bb⟩ := fn.2.2 B bx
  have sp := (h.tuple_space_l z oj so sj hw hn space pp s).mpr (fn0_function_l k seeds.1)
  have row := h.last_table_l z oj so sj nk pp ee hh jj bb tab
  obtain_dep ⟨D, dh, db, fiber, mark⟩ := row.2 s sp
  have dy := ja_value_trans_l (ZF.models_kpi_l z) lev' H' hy D dh
  have dw := dst.ultra.upward A D aw dy db (by
    intro a ha
    have ab := dst.ultra.base.bounds A aw a ha
    obtain_dep ⟨t, app, _⟩ := nm_append_full_l z (hw.members_areOrdinals k n hn) succ seeds.1 ab
    have add := ra_fs_append_of_l k (fn0_function_l k seeds.1).1.1 app.1.1 app.2
    exact (fiber a ab).mpr ⟨t, test a ha t add, add⟩)
  have sb := mark.mpr ((h.cut_image_l z oj so sj hh jj cut).2 D dh dw)
  exact (tab.measure_l Z hw src sample hn succ space bx (fn.input_mem_of_pairMember ee) (tr H hx) cut).mpr
    ((h.measure_seed_l Z hw sample zero hn sj.1 oj bb seeds).mp sb)

/-- 任一固定有界式若通过种子检验，在原层就有一个统一的测度一见证。 -/
theorem measure_test_l {m : M.Domain} (hm : M.mem m ω) {r} (φ : Delta0UnarySchema r)
    (ρ η : Env M r) (params : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) f)
    (probe : Dj_probe_d z K j b W m (fun t => Fn0_d m b t → φ.toUnarySchema.denote η t)) :
    ∃ H, M.mem H U ∧ ∀ t, Fn0_d m H t → M.IsIncreasingOrdinalSequence I t m →
      φ.toUnarySchema.denote ρ t := by
  obtain_dep ⟨src, C, sm⟩ := h.stages o κ X U c R so
  obtain_dep ⟨dst, D, tm⟩ := h.stages j b Y W d S sj
  obtain_dep ⟨β, ob, lev⟩ := src.level
  obtain_dep ⟨_, _, lev'⟩ := dst.level
  have tx := ja_value_trans_l (ZF.models_kpi_l z) lev
  have ty := ja_value_trans_l (ZF.models_kpi_l z) lev'
  have g := (h.elementary_l z).arrows o j f c X C R d Y D S oj so.2.2.1 sj.2.2.1 sm.2 tm.2
  have fn := g.inject.1
  obtain_dep ⟨P, px, space⟩ := ja_finite_space_l z hw ob lev src.index hm
  obtain_dep ⟨E, ex, sep⟩ := ja_separation_l z ob lev px φ ρ (fun i => fn.input_mem_of_pairMember (params i))
  obtain_dep ⟨P', _, pp⟩ := fn.2.2 P px
  obtain_dep ⟨E', _, ee⟩ := fn.2.2 E ex
  have sp := h.tuple_space_l z oj so sj hw hm space pp
  have sep' := ((g.s0_l I).separates_l I k sm.2 tm.2 tx ty φ ρ η params ee pp).mp sep
  have take t (ft : Fn0_d m b t) (test : Fn0_d m b t → φ.toUnarySchema.denote η t) :=
    (sep' t).mpr ⟨(sp t).mpr (fn0_function_l k ft), test ft⟩
  have hit : Dj_probe_d z K j b W m (fun t => M.mem t E') := by
    rcases probe with ⟨t, seeds, test⟩ | ⟨n, s, A, succ, seeds, aw, test⟩
    · exact .inl ⟨t, seeds, take t seeds.1 test⟩
    · refine .inr ⟨n, s, A, succ, seeds, aw, fun a ha t app => ?_⟩
      have hn := hw.transitive k m hm n succ.predecessor_mem
      obtain_dep ⟨u, add, fu⟩ := nm_append_full_l z (hw.members_areOrdinals k n hn) succ seeds.1
        (dst.ultra.base.bounds A aw a ha)
      have same := (ra_fs_append_of_l k (fn0_function_l k seeds.1).1.1 add.1.1 add.2).unique_l z.1 app
      exact take t (same ▸ fu) (test a ha t app)
  obtain_dep ⟨H, hf, all⟩ := h.measure_probe_l Z hw sample zero so sj oj hm ee hit
  exact ⟨H, hf, fun t ft inc => ((sep t).mp (all t ft inc)).2⟩

end Dj_history_d
end YesMetaZFC.SetTheory.InnerModel
