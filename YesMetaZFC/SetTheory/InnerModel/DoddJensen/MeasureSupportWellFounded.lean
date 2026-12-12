import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryRecursion
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSupportLimit
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSupportSuccessor

/-! # 可数个测度一集有不可数公共部分时的可迭代性

第一超幂可直接用可数交。对任意长度，首个停点只能是后继原商或
极限原商，两者都由同一原层上的有限支撑比较排除。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 任一可数族的公共部分能容纳不可数递增列，就有任意序数长的规范历史。 -/
theorem Dj_stage_d.iterable_l (Z : M.Models ZFC) {ω κ X U : M.Domain}
    (hw : M.IsOmega ω) (st : Dj_stage_d κ X U)
    (sample : Nm_sample_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) ω κ U) :
    Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l Z)) κ X U := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  apply (dj_iterable_iff_l z st).mpr
  rintro ⟨α, L, Q, G, K, V, h, stop⟩
  have ne : ∃ i, M.mem i α := by
    rcases stop with ⟨i, _, _, _, _, _, succ, _⟩ | ⟨lim, _⟩
    · exact ⟨i, succ.predecessor_mem⟩
    · exact lim.2.1
  obtain_dep ⟨o, zero, _⟩ := hw.1.1
  have ord := h.diagram.order.ordinal
  have ho := ord.empty_mem_of_nonempty k ne zero
  obtain_dep ⟨a, Y, W, c, R, so⟩ := h.at_l ho
  obtain ⟨ea, ey, ew⟩ := h.root o a Y W c R zero so
  subst a Y W
  rcases stop with ⟨j, b, T, N, d, S, _, sj, R', c', G', p, A, E, raw, fail⟩ |
    ⟨_, A, p, H, R', q, c', C, S, E, raw, fail⟩
  · have hj := (h.index_domain j).mpr ⟨b, sj.1⟩
    obtain_dep ⟨f, oj⟩ := h.map_l ho hj ((ord.compare_eq_l z.1 ho hj).imp_right fun t => t.resolve_right (zero j))
    balance [fail, h.sample_successor_wf_l]
  · balance [fail, h.sample_limit_wf_l]

end YesMetaZFC.SetTheory.InnerModel
