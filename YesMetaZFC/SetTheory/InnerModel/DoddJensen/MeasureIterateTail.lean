import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureComparison
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCopySyntax
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryTail
import YesMetaZFC.SetTheory.Ord.AdditionTail

/-! # 任意迭代阶段仍然可迭代 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 从实际迭代历史读取目标层的测度及 Jensen 层证书。 -/
theorem Dj_iterate_d.stage_l {k : M.Models KP} {D X U i a Y W : M.Domain}
    (s : Dj_iterate_d k D X U i a Y W) : Dj_stage_d a Y W := by
  obtain_dep ⟨_, _, Q, _, K, V, c, R, _, h, si⟩ := s
  exact ((dj_history0_iff_l k).mp h).stages i a Y W c R si |>.1

theorem Dj_iterable_d.stage_l (Z : M.Models ZF) {D X U : M.Domain}
    (it : Dj_iterable_d (ZF.modelsKP Z) D X U) : Dj_stage_d D X U := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨z, zero⟩ := KP.exists_empty k
  obtain_dep ⟨α, oa, sa⟩ := KP.ordinal_successor_l k (Structure.IsOrdinal.of_no_members zero)
  obtain_dep ⟨L, Q, G, K, V, p⟩ := it α oa
  have h := (dj_history0_iff_l k).mp p
  obtain_dep ⟨a, A, W, c, R, sz⟩ := h.at_l sa.predecessor_mem
  obtain ⟨rfl, rfl, rfl⟩ := h.root z a A W c R zero sz
  exact (h.stages z a A W c R sz).1

/-- 在原历史中取足够长的尾段，再截成所需长度。 -/
theorem Dj_iterate_d.iterable_l (Z : M.Models ZF) {D X U i a Y W : M.Domain}
    (s : Dj_iterate_d (ZF.modelsKP Z) D X U i a Y W)
    (it : Dj_iterable_d (ZF.modelsKP Z) D X U) : Dj_iterable_d (ZF.modelsKP Z) a Y W := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨ν, L, Q, G, K, V, c, R, sn, h, si⟩ := s
  have old := (dj_history0_iff_l k).mp h
  have oi := old.diagram.order.ordinal.mem sn.predecessor_mem
  intro β ob
  obtain_dep ⟨γ, og, sg⟩ := KP.ordinal_successor_l k ob
  obtain_dep ⟨α, sum, _⟩ := ZF.ordinalAddition_existsUnique Z I i og
  have oa := ZF.ordinalAddition_isOrdinal Z I oi og sum
  obtain_dep ⟨z, zero⟩ := KP.exists_empty k
  have hz := og.empty_mem_of_nonempty k ⟨β, sg.predecessor_mem⟩ zero
  have add : M.IsOrdinalAddition I i i z := (ZF.ordinalAddition_zero_iff Z I zero).mpr rfl
  have hi := (ZF.ordinalAddition_mem_iff Z I og sum).mpr (.inr ⟨z, hz, add⟩)
  obtain_dep ⟨l, q, g, b, u, hh⟩ := it α oa
  have long := (dj_history0_iff_l k).mp hh
  have sub : M.MemberSubset ν α := by
    intro t ht
    exact ((sn t).mp ht).elim (fun ti => oa.transitive i hi t ti)
      (fun eq => Z.1.eq_of_same_members t i eq ▸ hi)
  have at_i := ((long.compare_prefix_l Z old sub).at_iff_l sn.predecessor_mem).mp si
  obtain_dep ⟨e, re⟩ := ot_addition_tail_l Z I oi og sum
  obtain_dep ⟨l', q', g', b', u', tail, _⟩ := long.tail_l Z re at_i
  obtain_dep ⟨l'', q'', g'', b'', u'', p⟩ := dj_prefix_exists_l Z β l' q' g' b' u'
  exact ⟨l'', q'', g'', b'', u'', (dj_history0_iff_l k).mpr
    (tail.prefix_l ob (og.transitive β sg.predecessor_mem) p)⟩

end YesMetaZFC.SetTheory.InnerModel
