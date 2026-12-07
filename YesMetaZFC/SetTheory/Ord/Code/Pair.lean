import YesMetaZFC.SetTheory.Ord.CanonicalPairing
import YesMetaZFC.Tactic.ObtainDep
import YesMetaZFC.SetTheory.Definitional.Project.Predicate
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Transport
/-! # 良序端延拓中的坍塌值不变

初段的旧坍塌图已经满足大关系上的同一方程，故不必重新递归。
典范序数方块正是这一通用传输定理的实际实例。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem Structure.IsWellOrderCollapseValue.end_l {R S X Y p c}
    (h : M.IsWellOrderCollapseValue I R X p c) (hp : M.mem p X)
    (hx : M.IsRelationInitialSegment I X S Y)
    (hr : ∀ a b, M.mem a X → M.mem b X → (M.PairMember I a b R ↔ M.PairMember I a b S)) :
    M.IsWellOrderCollapseValue I S Y p c := by
  obtain_dep ⟨P, F, hP, hF, hc⟩ := h
  have hPX : M.MemberSubset P X := fun x hx => ((hP x).mp hx).1
  have pred : M.IsPredecessorSet I P S Y p := by
    intro x
    exact (hP x).trans ⟨fun ⟨h, hxp⟩ => ⟨hx.1 x h, (hr x p h hp).mp hxp⟩,
      fun ⟨h, hxp⟩ => ⟨hx.2 p hp x h hxp, (hr x p (hx.2 p hp x h hxp) hp).mpr hxp⟩⟩
  refine ⟨P, F, pred, ⟨hF.1, hF.2.1, ⟨fun x h => hx.1 x (hPX x h), ?_⟩, ?_⟩, hc⟩
  · intro x hxp y hy hyx
    have hyX := hx.2 x (hPX x hxp) y hy hyx
    exact hF.2.2.1.2 x hxp y hyX ((hr y x hyX (hPX x hxp)).mpr hyx)
  · intro x hxp y hxy z
    exact (hF.2.2.2 x hxp y hxy z).trans (exists_congr fun a => and_congr_right fun ha =>
      and_congr (hr a x (hPX a ha) (hPX x hxp)) Iff.rfl)

/-- 小序数方块在任意大方块中都是同一典范序的初段。 -/
theorem oc_square_end_l {a b X Y R S} (ha : M.IsOrdinal a)
    (h : M.IsCanonicalOrdinalPairOrder I R X a) (g : M.IsCanonicalOrdinalPairOrder I S Y b)
    (hab : M.MemberSubset a b) : M.IsRelationInitialSegment I X S Y ∧
      ∀ p q, M.mem p X → M.mem q X → (M.PairMember I p q R ↔ M.PairMember I p q S) := by
  have sub : M.MemberSubset X Y := by
    intro p hp
    obtain_dep ⟨x, hx, y, hy, hc⟩ := (h.1 p).mp hp
    exact (g.1 p).mpr ⟨x, hab x hx, y, hab y hy, hc⟩
  have agree p q (hp : M.mem p X) (hq : M.mem q X) :
      M.PairMember I p q R ↔ M.PairMember I p q S :=
    ⟨fun hr => (g.2.2 p q).mpr ⟨sub p hp, sub q hq, ((h.2.2 p q).mp hr).2.2⟩,
      fun hr => (h.2.2 p q).mpr ⟨hp, hq, ((g.2.2 p q).mp hr).2.2⟩⟩
  refine ⟨⟨sub, ?_⟩, agree⟩
  intro p hp q _ hqp
  obtain_dep ⟨x, hx, y, hy, hp⟩ := (h.1 p).mp hp
  obtain_dep ⟨_, _, u, v, x', y', m, n, hq, hp', hm, hn, lt⟩ := (g.2.2 q p).mp hqp
  obtain ⟨rfl, rfl⟩ := I.injective hp hp'
  have hnA := hn.mem hx hy
  have hmA : M.mem m a := lt.elim (ha.transitive n hnA m) (fun h => h.1.symm ▸ hnA)
  have bound z (hz : M.mem z m ∨ z = m) : M.mem z a :=
    hz.elim (ha.transitive m hmA z) (fun he => he.symm ▸ hmA)
  exact (h.1 q).mpr ⟨u, bound u hm.left_mem_or_eq, v, bound v hm.right_mem_or_eq, hq⟩

end YesMetaZFC.SetTheory
end _merged_0_Transport

section _merged_1_Pair
/-! # 不依赖方块界的规范序数配对

编码是典范序数对良序中的位置。任一容纳输入的序数方块都算出同一结果；
存在性、唯一性及单射性均由实际集合编码坍塌图给出。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def Oc_at_d (a p c : M.Domain) : Prop := M.IsOrdinal a ∧ ∃ X R,
  M.IsCanonicalOrdinalPairOrder I R X a ∧ M.mem p X ∧ M.IsWellOrderCollapseValue I R X p c

set_predicate Oc_order_fields_d / oc_order_m (a X R) in M using I satisfies oc_order_read_l :=
  ⟪Formula.satisfies_isCartesianProduct_iff(X,a,a) ∧ Formula.satisfies_isRelation_iff(R) ∧
    (∀ p q, Formula.satisfies_orderedPairMem_iff(p,q,R) ↔
      p ∈ X ∧ q ∈ X ∧
      binary_pred_anchor_l[(BinarySchema.canonicalOrdinalPairLess 𝒞)](constₛ(0,p),p,q,p))⟫

theorem oc_order_sat_l (hE : Extensional M) {n} (ρ : Env M n) (a X R : Term n) :
    Formula.satisfies ρ (oc_order_m (𝒞 := 𝒞) a X R) ↔
      M.IsCanonicalOrdinalPairOrder I (R.eval ρ) (X.eval ρ) (a.eval ρ) := by
  rw [oc_order_read_l I]
  simp only [Oc_order_fields_d, Formula.denote_canonicalOrdinalPairLess_iff I hE]
  exact ⟨fun h => ⟨h.1, ⟨h.2.1, fun p q hp => ⟨((h.2.2 p q).mp hp).1, ((h.2.2 p q).mp hp).2.1⟩⟩, h.2.2⟩,
    fun h => ⟨h.1, h.2.1.1, h.2.2⟩⟩

set_predicate oc_at_native_d / oc_at_m (a p c) in M using I satisfies oc_at_native_sat_l :=
  ⟪Formula.satisfies_isOrdinal_iff(a) ∧ ∃ X R, oc_order_sat_l(a, X, R) ∧ p ∈ X ∧
    Formula.satisfies_isWellOrderCollapseValue_iff(R, X, p, c)⟫

theorem oc_at_sat_l (hE : Extensional M) {n} (ρ : Env M n) (a p c : Term n) :
    Formula.satisfies ρ (oc_at_m (𝒞 := 𝒞) a p c) ↔ Oc_at_d I (a.eval ρ) (p.eval ρ) (c.eval ρ) := by
  simp only [oc_at_m, Oc_at_d, Formula.satisfies_conj_iff, Formula.satisfies_isOrdinal_iff,
    Formula.satisfies_exists_iff, oc_order_sat_l I hE, Formula.satisfies_mem_iff,
    Formula.satisfies_isWellOrderCollapseValue_iff I hE, Definitional.Term.eval_weaken]
  rfl

set_predicate Oc_pair_d / oc_pair_m (a b c) in M using I :=
  ⟪∃ t p, OrderedPairConvention.Interpretation.satisfies_code_iff(p, a, b) ∧ oc_at_sat_l(t, p, c)⟫

theorem oc_bound_l (hZF : M.Models ZF) {a b : M.Domain} (ha : M.IsOrdinal a) (hb : M.IsOrdinal b) :
    ∃ t, M.IsOrdinal t ∧ M.mem a t ∧ M.mem b t := by
  have upper {x y : M.Domain} (hy : M.IsOrdinal y) (hxy : x = y ∨ M.mem x y) :
      ∃ t, M.IsOrdinal t ∧ M.mem x t ∧ M.mem y t := by
    obtain_dep ⟨t, ht⟩ := KP.exists_successor (ZF.modelsKP hZF) y
    exact ⟨t, KP.successor_isOrdinal (ZF.modelsKP hZF) hy ht,
      hxy.elim (fun he => he.symm ▸ ht.predecessor_mem) (fun h => (ht x).mpr (Or.inl h)), ht.predecessor_mem⟩
  rcases ha.trichotomy hZF.1 hb (KP.difference_exists_d (ZF.modelsKP hZF))
      (KP.intersection_exists_d (ZF.modelsKP hZF) a b) with he | hab | hba
  · exact upper hb (Or.inl (hZF.1.eq_of_same_members a b he))
  · exact upper hb (Or.inr hab)
  · obtain_dep ⟨t, ht, hb, ha⟩ := upper ha (Or.inr hba)
    exact ⟨t, ht, ha, hb⟩

theorem oc_at_unique_l (hZF : M.Models ZF) {a b p c d} (h : Oc_at_d I a p c) (g : Oc_at_d I b p d) : c = d := by
  obtain_dep ⟨ha, X, R, hr, hp, hc⟩ := h
  obtain_dep ⟨hb, Y, S, hs, hq, hd⟩ := g
  obtain_dep ⟨t, ht, hat, hbt⟩ := oc_bound_l hZF ha hb
  obtain_dep ⟨W, hw⟩ := ZF.exists_cartesianProduct hZF I t t
  obtain_dep ⟨T, hT, ho⟩ := ZF.exists_canonicalOrdinalPairWellOrder hZF I ht hw
  have ex := oc_square_end_l I ha hr hT (ht.transitive a hat)
  have ey := oc_square_end_l I hb hs hT (ht.transitive b hbt)
  obtain_dep ⟨_, _, hu⟩ := ZF.wellOrderCollapseValue_existsUnique hZF I ho p (ex.1.1 p hp)
  exact (hu c (hc.end_l I hp ex.1 ex.2)).trans (hu d (hd.end_l I hq ey.1 ey.2)).symm

/-- 任意方块的整张坍塌图都实现同一全局编码。 -/
theorem oc_at_function_l (hZF : M.Models ZF) {a b X R F p c} (ha : M.IsOrdinal a)
    (hr : M.IsCanonicalOrdinalPairOrder I R X a) (hf : M.IsWellOrderCollapseFunction I F R X X)
    (hp : M.mem p X) (hc : Oc_at_d I b p c) : M.PairMember I p c F := by
  obtain_dep ⟨d, hd⟩ := (hf.2.1 p).mp hp
  have eq := oc_at_unique_l I hZF hc ⟨ha, X, R, hr, hp,
    hf.collapseValue_of_pairMember hZF I (hr.isSetCodedWellOrder hZF ha) hp hd⟩
  exact eq.symm ▸ hd

theorem oc_at_value_l (hZF : M.Models ZF) {a b X R p c} (ha : M.IsOrdinal a)
    (hr : M.IsCanonicalOrdinalPairOrder I R X a) (hp : M.mem p X) (hc : Oc_at_d I b p c) :
    M.IsWellOrderCollapseValue I R X p c := by
  obtain_dep ⟨d, hd, _⟩ := ZF.wellOrderCollapseValue_existsUnique hZF I (hr.isSetCodedWellOrder hZF ha) p hp
  exact (oc_at_unique_l I hZF hc ⟨ha, X, R, hr, hp, hd⟩).symm ▸ hd

theorem oc_at_ordinal_l (hZF : M.Models ZF) {a p c} (h : Oc_at_d I a p c) : M.IsOrdinal c := by
  obtain_dep ⟨ha, X, R, hr, hp, hc⟩ := h
  have ho := hr.isSetCodedWellOrder hZF ha
  obtain_dep ⟨t, ht, _⟩ := ZF.wellOrderType_existsUnique hZF I ho
  obtain_dep ⟨F, hf, hF⟩ := ht
  have hh := oc_at_function_l I hZF ha hr hf hp ⟨ha, X, R, hr, hp, hc⟩
  exact (show M.IsWellOrderType I R X t from ⟨F, hf, hF⟩).isOrdinal hZF I ho |>.mem ((hF c).mpr ⟨p, hh⟩)

theorem oc_pair_types_l (hZF : M.Models ZF) {a b c} (h : Oc_pair_d I a b c) :
    M.IsOrdinal a ∧ M.IsOrdinal b ∧ M.IsOrdinal c := by
  obtain_dep ⟨t, p, hp, ht⟩ := h
  have hc := oc_at_ordinal_l I hZF ht
  obtain_dep ⟨hot, X, R, hr, hx, _⟩ := ht
  obtain_dep ⟨a', ha, b', hb, hp'⟩ := (hr.1 p).mp hx
  obtain ⟨rfl, rfl⟩ := I.injective hp hp'
  exact ⟨hot.mem ha, hot.mem hb, hc⟩

theorem oc_pair_exists_l (hZF : M.Models ZF) {a b} (ha : M.IsOrdinal a) (hb : M.IsOrdinal b) :
    ∃ c, Oc_pair_d I a b c := by
  obtain_dep ⟨t, ht, ha, hb⟩ := oc_bound_l hZF ha hb
  obtain_dep ⟨X, hX⟩ := ZF.exists_cartesianProduct hZF I t t
  obtain_dep ⟨R, hr, ho⟩ := ZF.exists_canonicalOrdinalPairWellOrder hZF I ht hX
  obtain_dep ⟨p, hp⟩ := I.total a b
  have hx := (hX p).mpr ⟨a, ha, b, hb, hp⟩
  obtain_dep ⟨c, hc, _⟩ := ZF.wellOrderCollapseValue_existsUnique hZF I ho p hx
  exact_pack ⟨c, t, p, hp, ht, X, R, hr, hx, hc⟩

theorem oc_pair_unique_l (hZF : M.Models ZF) {a b c d} (h : Oc_pair_d I a b c) (g : Oc_pair_d I a b d) : c = d := by
  obtain_dep ⟨t, p, hp, hc⟩ := h
  obtain_dep ⟨s, q, hq, hd⟩ := g
  have eq := I.unique hp hq; subst q
  exact oc_at_unique_l I hZF hc hd

theorem oc_pair_injective_l (hZF : M.Models ZF) {a b x y c}
    (h : Oc_pair_d I a b c) (g : Oc_pair_d I x y c) : a = x ∧ b = y := by
  obtain_dep ⟨t, p, hp, ht, X, R, hr, hpx, hc⟩ := h
  obtain_dep ⟨s, q, hq, hs, Y, S, hS, hqy, hd⟩ := g
  obtain_dep ⟨u, hu, htu, hsu⟩ := oc_bound_l hZF ht hs
  obtain_dep ⟨W, hW⟩ := ZF.exists_cartesianProduct hZF I u u
  obtain_dep ⟨T, hT, ho⟩ := ZF.exists_canonicalOrdinalPairWellOrder hZF I hu hW
  obtain_dep ⟨_, ⟨F, hf, _⟩, _⟩ := ZF.wellOrderType_existsUnique hZF I ho
  have px := (oc_square_end_l I ht hr hT (hu.transitive t htu)).1.1 p hpx
  have qy := (oc_square_end_l I hs hS hT (hu.transitive s hsu)).1.1 q hqy
  have hpc := oc_at_function_l I hZF hu hT hf px ⟨ht, X, R, hr, hpx, hc⟩
  have hqc := oc_at_function_l I hZF hu hT hf qy ⟨hs, Y, S, hS, hqy, hd⟩
  have eq := hf.isSetInjective hZF I ho p q c hpc hqc; subst q
  exact I.injective hp hq

/-- 〈0,0〉是典范序的首项，其代码恰为 0。 -/
theorem oc_pair_zero_l (hZF : M.Models ZF) {e} (he : ∀ z, ¬ M.mem z e) : Oc_pair_d I e e e := by
  obtain_dep ⟨c, hc⟩ := oc_pair_exists_l I hZF (Structure.IsOrdinal.of_no_members he) (Structure.IsOrdinal.of_no_members he)
  have empty : ∀ z, ¬ M.mem z c := by
    obtain_dep ⟨t, p, hp, _, X, R, hr, _, P, F, hP, hf, hF⟩ := hc
    intro z hz
    obtain_dep ⟨q, hq⟩ := (hF z).mp hz
    have hqp := ((hP q).mp ((hf.2.1 q).mpr ⟨z, hq⟩)).2
    obtain_dep ⟨_, _, u, v, a, b, m, n, _, hp', _, hn, lt⟩ := (hr.2.2 q p).mp hqp
    obtain ⟨rfl, rfl⟩ := I.injective hp hp'
    have eq : n = e := hn.elim (fun h => h.1) (fun h => h.1)
    subst n
    rcases lt with h | ⟨_, h | ⟨_, h⟩⟩ <;> exact he _ h
  exact hZF.1.eq_of_same_members c e (fun z => iff_of_false (empty z) (he z)) ▸ hc

end YesMetaZFC.SetTheory
end _merged_1_Pair
