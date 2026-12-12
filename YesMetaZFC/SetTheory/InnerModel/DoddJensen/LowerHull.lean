import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerRank
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureIterableCopy
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetHull

/-! # 低部的小型前鼠模型见证

用传递种子与原临界点取规范 Σ₁ 壳。坍塌固定种子，测度和可迭代性则沿
坍塌的逆图拉回。壳的大小由同一偏 Skolem 图的内部有限元闭包控制。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 传递种子中的低秩集合可以同时保留在一个受种子大小控制的可迭代低部中。 -/
theorem Dj_iterable_d.lower_hull_l (Z : M.Models ZFC) {ω μ D X U S r V : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) ω μ)
    (it : Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l Z)) D X U)
    (tr : M.TransitiveSet S) (sub : M.MemberSubset S X)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) S μ)
    (hr : M.mem r S) (rd : M.mem r D) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) r V) :
    let k := ZF.modelsKP (ZFC.models_zf_l Z)
    ∃ d Y W E, Dj_iterable_d k d Y W ∧ M.CardinalLessOrEqual (kp_pair_l k) Y μ ∧
      V_d (kp_pair_l k) d E ∧ M.MemberSubset S Y ∧ M.MemberSubset V E := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l z
  have stage := it.stage_l z
  obtain_dep ⟨a, oa, lev⟩ := stage.level
  obtain_dep ⟨c, A, R, src⟩ := dj_stage_model_exists_l z stage
  have la := ja_value_trace_l K oa lev src.1
  obtain_dep ⟨H, Y, W, j, b, core⟩ := ra_c1_exists_l z hw oa la src.2 tr sub stage.index
  obtain_dep ⟨e, Q, c', R', dst, src', f⟩ := core.embedding
  obtain ⟨rfl, rfl⟩ := spred_unique_l I z.1 src.2 src'
  obtain ⟨ob, ly, _⟩ := core.level
  obtain_dep ⟨d, st, dd⟩ := stage.pullback_l z src ob ly dst f
  have my : Dj_stage_model_d I Y W e W Q :=
    ⟨ra_cut_iff_l.mpr fun x => ⟨fun hx => ⟨dst.2.1 x hx, hx⟩, And.right⟩, dst⟩
  have g := f.s0_l I
  have it' := it.pullback_l z st stage my src g dd
  have rlow := (g.mem_l k dst src.2 (core.fixed r hr) dd).mpr rd
  obtain_dep ⟨E, hE⟩ := ZF.v_exists_l I z st.ordinal
  exact ⟨d, Y, W, E, it', core.bound_l Z hw inf small, hE,
    fun x hx => core.range.1.1.input_mem_of_pairMember (core.fixed x hx),
    ZF.v_mono_l I z rank hE (st.ordinal.transitive r rlow)⟩

end YesMetaZFC.SetTheory.InnerModel
