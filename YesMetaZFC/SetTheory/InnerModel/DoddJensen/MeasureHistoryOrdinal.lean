import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCritical
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryRecursion
import YesMetaZFC.SetTheory.Ord.Normal

/-! # 可迭代单测度层的正规临界点函数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_index_value_d / dj_index_value_m (D X U i a) in M using k, k.1 :=
  ⟪∃ β L Q G K V, KP.succ0_sat_l(β, i) ∧ Dj_history0_d(D, X, U, β, L, Q, G, K, V) ∧ rd_entry0_sat_l(i, a, K)⟫

/-- 临界点类函数的值可从任何包含该点的实际历史读取。 -/
theorem Dj_history_d.index_value_iff_l (Z : M.Models ZF) {D X U α L Q G K V i a : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (hi : M.mem i α) :
    Dj_index_value_d (ZF.modelsKP Z) D X U i a ↔ Rd_entry_d i a K := by
  let k := ZF.modelsKP Z
  have sub {β : M.Domain} (hb : M.SuccessorOf β i) : M.MemberSubset β α := fun x hx =>
    ((hb x).mp hx).elim (h.diagram.order.ordinal.transitive i hi x) (fun eq => Z.1.eq_of_same_members x i eq ▸ hi)
  constructor
  · rintro ⟨β, l, q, g, b, u, hb, p, ia⟩
    exact (((h.compare_prefix_l Z ((dj_history0_iff_l k).mp p) (sub hb)).2.2.2.2.1.2 i a).mp ia).2
  · intro ia
    obtain_dep ⟨β, ob, hb⟩ := KP.ordinal_successor_l k (h.diagram.order.ordinal.mem hi)
    obtain_dep ⟨l, q, g, b, u, p⟩ := dj_prefix_exists_l Z β L Q G K V
    exact ⟨β, l, q, g, b, u, hb, (dj_history0_iff_l k).mpr (h.prefix_l ob (sub hb) p),
      (p.2.2.2.2.1.2 i a).mpr ⟨hb.predecessor_mem, ia⟩⟩

theorem Dj_iterable_d.at_l {k : M.Models KP} {D X U i : M.Domain}
    (h : Dj_iterable_d k D X U) (oi : M.IsOrdinal i) :
    ∃ α L Q G K V, M.SuccessorOf α i ∧ Dj_history_d k D X U α L Q G K V := by
  obtain_dep ⟨α, oα, ha⟩ := KP.ordinal_successor_l k oi
  obtain_dep ⟨L, Q, G, K, V, p⟩ := h α oα
  exact ⟨α, L, Q, G, K, V, ha, (dj_history0_iff_l k).mp p⟩

/-- 临界点类函数在各序数处全定义、严格递增，且在非零极限处连续。 -/
theorem dj_index_normal_l (Z : M.Models ZF) {D X U : M.Domain} (it : Dj_iterable_d (ZF.modelsKP Z) D X U) :
    M.IsNormalOrdinalFunction (Dj_index_value_d (ZF.modelsKP Z) D X U) := by
  let k := ZF.modelsKP Z
  have ord {α L Q G K V i a : M.Domain} (h : Dj_history_d k D X U α L Q G K V)
      (ia : Rd_entry_d i a K) : M.IsOrdinal a := by
    obtain_dep ⟨Y, W, c, R, st⟩ := h.at_index_l ia
    exact (h.stages i a Y W c R st).1.ordinal
  have total i (oi : M.IsOrdinal i) : ∃ a, Dj_index_value_d k D X U i a ∧
      ∀ b, Dj_index_value_d k D X U i b → b = a := by
    obtain_dep ⟨α, L, Q, G, K, V, ha, h⟩ := it.at_l oi
    obtain_dep ⟨a, ia⟩ := (h.index_domain i).mp ha.predecessor_mem
    have read b := h.index_value_iff_l Z (a := b) ha.predecessor_mem
    exact ⟨a, (read a).mpr ia, fun b hb => h.index_function.2 i b a ((read b).mp hb) ia⟩
  refine ⟨⟨total, ?_⟩, ?_, ?_⟩
  · intro i a oi ia
    obtain_dep ⟨α, L, Q, G, K, V, ha, h⟩ := it.at_l oi
    exact ord h ((h.index_value_iff_l Z ha.predecessor_mem).mp ia)
  · intro i j _ oj ij a b va vb
    obtain_dep ⟨α, L, Q, G, K, V, ha, h⟩ := it.at_l oj
    exact h.index_lt_l Z ij ((h.index_value_iff_l Z ((ha i).mpr (.inl ij))).mp va)
      ((h.index_value_iff_l Z ha.predecessor_mem).mp vb)
  · intro j b hb
    have ⟨lim, vb⟩ := hb
    obtain_dep ⟨α, L, Q, G, K, V, ha, h⟩ := it.at_l lim.1
    have jb := (h.index_value_iff_l Z ha.predecessor_mem).mp vb
    let φ : BinarySchema 3 := {code := closedₛ dj_index_value_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
    let ρ : Env M 3 := ⟨fun i => [D, X, U].get i, fun _ => j⟩
    have sat i a : φ.denote ρ i a ↔ Dj_index_value_d k D X U i a := by
      simp only [φ, schema_eval, dj_index_value_sat_l k]; rfl
    have ht i (hi : M.mem i j) := (total i (lim.1.mem hi)).imp fun a h => (sat i a).mpr h.1
    have hu i (hi : M.mem i j) a b (ia : φ.denote ρ i a) (ib : φ.denote ρ i b) : a = b := by
      obtain_dep ⟨_, _, eq⟩ := total i (lim.1.mem hi)
      exact (eq a ((sat i a).mp ia)).trans (eq b ((sat i b).mp ib)).symm
    obtain_dep ⟨C, hc⟩ := ZF.exists_functionalImageOn Z φ ρ j ht hu
    have read a : M.mem a C ↔ ∃ i, M.mem i j ∧ Dj_index_value_d k D X U i a :=
      (hc a).trans (exists_congr fun i => and_congr_right fun _ => sat i a)
    refine ⟨C, read, fun x => (h.index_limit_l Z lim jb x).trans ⟨?_, ?_⟩⟩
    · rintro ⟨i, a, hi, ia, hx⟩
      exact ⟨a, (read a).mpr ⟨i, hi, (h.index_value_iff_l Z ((ha i).mpr (.inl hi))).mpr ia⟩, hx⟩
    · rintro ⟨a, ca, hx⟩
      obtain_dep ⟨i, hi, ia⟩ := (read a).mp ca
      exact ⟨i, a, hi, (h.index_value_iff_l Z ((ha i).mpr (.inl hi))).mp ia, hx⟩

end YesMetaZFC.SetTheory.InnerModel
