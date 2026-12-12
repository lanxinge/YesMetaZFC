import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureComparison
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistorySubsets

/-! # 低部的序数幂集迹

比较后得到的包含关系可以拉回到两个源层。在共同临界点界以下，所比较的
都是源层中的实际集合，迭代本身不会改变这些子集的成员资格。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 临界点以下的内部幂集一旦在源层中成集，迭代图就固定这个幂集本身。 -/
theorem Dj_history_d.fixed_power_l (Z : M.Models ZF)
    {D X U α L Q G K V i j a A N c R b B W d S f r P : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (ij : It_map_d G i j f)
    (si : Dj_at_d Q K V i a A N c R) (sj : Dj_at_d Q K V j b B W d S)
    (ra : M.mem r a) (hP : M.mem P A) (pow : ∀ x, M.mem x P ↔ M.mem x A ∧ M.MemberSubset x r) :
    Rd_entry_d P P f ∧ ∀ x, M.mem x P ↔ M.mem x B ∧ M.MemberSubset x r := by
  let k := ZF.modelsKP Z
  let Kp := ZF.models_kpi_l Z
  obtain_dep ⟨st, C, src⟩ := h.stages i a A N c R si
  obtain_dep ⟨en, E, dst⟩ := h.stages j b B W d S sj
  obtain_dep ⟨_, _, hA⟩ := st.level
  obtain_dep ⟨_, _, hB⟩ := en.level
  have move := (h.elementary_l Z).arrows i j f c A C R d B E S ij si.2.2.1 sj.2.2.1 src.2 dst.2
  obtain_dep ⟨P', hP', pp⟩ := move.inject.1.2.2 P hP
  have tx := ja_value_trans_l Kp hA
  have ty := ja_value_trans_l Kp hB
  have rr := h.fixed_l Z ij si.1 ra
  have image := (spred_s1_power_l (kp_pair_l k) k src.2 dst.2 move tx ty pp rr).mp
    (fun x hx => (pow x).trans (and_iff_right hx))
  have eq' x : M.mem x P' ↔ M.mem x B ∧ M.MemberSubset x r :=
    ⟨fun hx => ⟨ty P' hP' x hx, (image x (ty P' hP' x hx)).mp hx⟩,
      fun ⟨hx, sub⟩ => (image x hx).mpr sub⟩
  have le := h.diagram.order.forward i j (h.diagram.map_bound_l ij)
  have same x (sub : M.MemberSubset x r) := h.subsets_l Z le si sj
    (fun y hy => st.ordinal.transitive r ra y (sub y hy))
  have eq : P' = P := Z.1.eq_of_same_members P' P fun x => by
    rw [eq' x, pow x]
    exact ⟨fun ⟨hx, sx⟩ => ⟨(same x sx).mpr hx, sx⟩, fun ⟨hx, sx⟩ => ⟨(same x sx).mp hx, sx⟩⟩
  exact ⟨eq ▸ pp, fun x => eq ▸ eq' x⟩

theorem Dj_iterate_d.subsets_l (Z : M.Models ZF) {D X U i a Y W C : M.Domain}
    (p : Dj_iterate_d (ZF.modelsKP Z) D X U i a Y W) (sub : M.MemberSubset C D) :
    M.mem C X ↔ M.mem C Y := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨α, L, Q, G, K, V, c, R, ha, p, si⟩ := p
  have h := (dj_history0_iff_l k).mp p
  have oa := h.diagram.order.ordinal
  obtain_dep ⟨z, zero⟩ := KP.exists_empty k
  have hi := ha.predecessor_mem
  have hz := oa.empty_mem_of_nonempty k ⟨i, hi⟩ zero
  have zi : z = i ∨ M.mem z i :=
    (oa.compare_eq_l Z.1 hz hi).elim Or.inl (fun t => t.elim Or.inr (fun h => (zero i h).elim))
  obtain_dep ⟨b, A, B, d, S, sz⟩ := h.at_l hz
  obtain ⟨rfl, rfl, rfl⟩ := h.root z b A B d S zero sz
  balance [h.subsets_l]

/-- 对两个可迭代源层，共同临界点界以下的子集在源层中已经按包含关系可比。 -/
theorem dj_bounded_subsets_compare_l (Z : M.Models ZF) {D X U E Y V : M.Domain}
    (p : Dj_iterable_d (ZF.modelsKP Z) D X U) (q : Dj_iterable_d (ZF.modelsKP Z) E Y V) :
    (∀ C, M.MemberSubset C D → M.MemberSubset C E → M.mem C X → M.mem C Y) ∨
      (∀ C, M.MemberSubset C D → M.MemberSubset C E → M.mem C Y → M.mem C X) := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨o, zero⟩ := KP.exists_empty (ZF.modelsKP Z)
  obtain_dep ⟨δ, X', U', Y', V', _, _, s, t, a⟩ :=
    dj_compare_l Z (Structure.IsOrdinal.of_no_members zero) p q
  rcases a with ⟨_, _, _, _, le, hx, hy, _⟩ | ⟨_, _, _, _, le, hy, hx, _⟩
  · exact .inl fun C cd ce cx => (t.subsets_l Z ce).mpr (ja_value_mono_l K le hx hy C ((s.subsets_l Z cd).mp cx))
  · exact .inr fun C cd ce cy => (s.subsets_l Z cd).mpr (ja_value_mono_l K le hy hx C ((t.subsets_l Z ce).mp cy))

/-- 给定共同界，收集两份低部幂集迹并实际比较这两个集合。 -/
theorem dj_lower_powers_l (Z : M.Models ZF) {D X U E Y V r : M.Domain}
    (p : Dj_iterable_d (ZF.modelsKP Z) D X U) (q : Dj_iterable_d (ZF.modelsKP Z) E Y V)
    (rd : M.MemberSubset r D) (re : M.MemberSubset r E) :
    ∃ A B, (∀ C, M.mem C A ↔ M.MemberSubset C r ∧ M.mem C X) ∧
      (∀ C, M.mem C B ↔ M.MemberSubset C r ∧ M.mem C Y) ∧
      (M.MemberSubset A B ∨ M.MemberSubset B A) := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨P, hp⟩ := ZF.exists_powerSet Z r
  obtain_dep ⟨A, ha⟩ := KP.intersection_exists_d k P X
  obtain_dep ⟨B, hb⟩ := KP.intersection_exists_d k P Y
  have ax C := (ha C).trans (and_congr (hp C) Iff.rfl)
  have by' C := (hb C).trans (and_congr (hp C) Iff.rfl)
  refine ⟨A, B, ax, by', ?_⟩
  rcases dj_bounded_subsets_compare_l Z p q with f | g
  · exact .inl fun C hc => (by' C).mpr
      ⟨((ax C).mp hc).1, f C (fun x hx => rd x (((ax C).mp hc).1 x hx))
        (fun x hx => re x (((ax C).mp hc).1 x hx)) ((ax C).mp hc).2⟩
  · exact .inr fun C hc => (ax C).mpr
      ⟨((by' C).mp hc).1, g C (fun x hx => rd x (((by' C).mp hc).1 x hx))
        (fun x hx => re x (((by' C).mp hc).1 x hx)) ((by' C).mp hc).2⟩

end YesMetaZFC.SetTheory.InnerModel
