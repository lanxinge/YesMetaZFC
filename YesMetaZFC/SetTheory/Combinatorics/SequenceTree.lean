import YesMetaZFC.SetTheory.Ord.Recursion
import YesMetaZFC.SetTheory.Ord.DefinableMinimum
import YesMetaZFC.SetTheory.FunctionSpaceConstruction
import YesMetaZFC.SetTheory.Card.Basic

/-! # 集合字母表上的超限序列树

节点是内部序数上的实际函数图。前缀序就是函数图包含，
分歧、极限并和链覆盖均以同一表示读出。取二元字母表即得到二叉树。
-/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Tr_node_d / tr_node_m (κ D s) in M using I :=
  ⟪∃ a ∈ κ, Formula.satisfies_isFunctionFromTo_iff(s, a, D)⟫

set_predicate Tr_chain_d / tr_chain_m (C) in M :=
  ⟪∀ s ∈ C, ∀ t ∈ C, s ⊆ t ∨ t ⊆ s⟫

set_predicate Tr_antichain_d / tr_antichain_m (C) in M :=
  ⟪∀ s ∈ C, ∀ t ∈ C, s ⊆ t → Formula.satisfies_extensionalEq_iff_eq(s, t)⟫

set_predicate Tr_diff_d / tr_diff_m (s t i) in M using I :=
  ⟪∃ x y, Formula.satisfies_orderedPairMem_iff(i, x, s) ∧
    Formula.satisfies_orderedPairMem_iff(i, y, t) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x, y)⟫

set_predicate Tr_index_d / tr_index_m (H s i) in M using I :=
  ⟪∃ C, Formula.satisfies_orderedPairMem_iff(i, C, H) ∧ s ∈ C⟫

/-- 序列树的全部节点从乘积的幂集一次分离。 -/
theoremₛ tr_space_l (Z : M.Models ZF) {κ} (hκ : M.IsOrdinal κ) (D : M.Domain) :
    ∃ T, ∀ s, M.mem s T ↔ Tr_node_d I κ D s := by
  obtainₛ P, hP := ⟪κ × D⟫ using I
  obtainₛ Q, hQ := ⟪𝒫(P)⟫
  obtainₛ T, hT := ⟪s ∈ Q | Tr_node_d(κ, D, s)⟫ using I
  refine ⟨T, fun s => (hT s).trans ?_⟩
  refine ⟨And.right, fun ⟨a, ha, hs⟩ => ⟨(hQ s).mpr ?_, ⟨a, ha, hs⟩⟩⟩
  intro p hp
  obtain ⟨i, x, h⟩ := hs.1.1 p hp
  have hix : M.PairMember I i x s := ⟨p, h, hp⟩
  exact (hP p).mpr ⟨i, hκ.transitive a ha i (hs.input_mem_of_pairMember hix),
    x, hs.output_mem_of_pairMember hix, h⟩

/-- 取实际函数图的前缀，同时保留字母表和限制方程。 -/
theoremₛ tr_restrict_l (Z) {s a b D} (ha : M.IsOrdinal a)
    (hb : M.mem b a) (hs : M.IsSetFunctionFromTo I s a D) :
    ∃ t, M.IsSetFunctionFromTo I t b D ∧ M.IsRestrictionOf I t s b ∧ M.MemberSubset t s := by
  obtainₛ t, ht := ⟪s ↾ b⟫ using I
  exact ⟨t, ht.isSetFunctionFromTo hs (ha.transitive b hb), ht, fun p hp => by
    obtain ⟨i, x, h⟩ := ht.1 p hp
    obtain ⟨q, hq, hqs⟩ := ((ht.2 i x).mp ⟨p, h, hp⟩).2
    exact I.unique hq h ▸ hqs⟩

/-- 末端写入字母得到同一字母表上的后继长度前缀。 -/
theoremₛ tr_append_l (K : M.Models KP) {s a b D x} (ha)
    (hb : M.SuccessorOf b a) (hs) (hx : M.mem x D) :
    ∃ t, M.IsSetFunctionFromTo I t b D ∧ ∀ i y,
      M.PairMember I i y t ↔ M.PairMember I i y s ∨ (i = a ∧ y = x) := by
  obtain ⟨t, ht, h⟩ := (show M.IsSequenceOfLength I s a from ⟨ha, hs.1, hs.2.1⟩).exists_append
    K I (KP.successor_isOrdinal K ha hb) hb (value := x)
  refine ⟨t, ⟨ht.2.1, ht.2.2, fun i hi => ?_⟩, h⟩
  rcases (hb i).mp hi with hi | he
  · obtain ⟨y, hy, hi⟩ := hs.2.2 i hi
    exact ⟨y, hy, (h i y).mpr (Or.inl hi)⟩
  · exact ⟨x, hx, (h i x).mpr (Or.inr ⟨K.1.eq_of_same_members i a he, rfl⟩)⟩

/-- 在共同坐标上已有分歧时，继续延长任一序列都会保留不可比较性。 -/
theoremₛ tr_diff_incomp_l {s t i} (hs : M.IsSetFunction I s) (ht : M.IsSetFunction I t)
    (h : Tr_diff_d I s t i) : ¬ M.MemberSubset s t ∧ ¬ M.MemberSubset t s := by
  obtain ⟨x, y, ⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩, h⟩ := h
  exact ⟨fun e => h (ht.2 i x y ⟨p, hp, e p hp'⟩ ⟨q, hq, hq'⟩),
    fun e => h (hs.2 i x y ⟨p, hp, hp'⟩ ⟨q, hq, e q hq'⟩)⟩

/-- 两个不可比较的内部序列有实际的首次分歧坐标。 -/
theoremₛ tr_first_diff_l (Z) {s t a b D} (ha) (hb : M.IsOrdinal b)
    (hs : M.IsSetFunctionFromTo I s a D) (ht : M.IsSetFunctionFromTo I t b D)
    (hst : ¬ M.MemberSubset s t) (hts : ¬ M.MemberSubset t s) :
    ∃ i, M.mem i a ∧ M.mem i b ∧ Tr_diff_d I s t i ∧
      ∀ j, M.mem j i → ¬ Tr_diff_d I s t j := by
  let K := ZF.modelsKP Z
  have sub {u v c d} (hu : M.IsSetFunctionFromTo I u c D) (hv : M.IsSetFunctionFromTo I v d D)
      (hcd : M.MemberSubset c d) (h : ∀ i, ¬ Tr_diff_d I u v i) : M.MemberSubset u v := by
    intro p hp
    obtain ⟨i, x, hix⟩ := hu.1.1 p hp
    have e : M.PairMember I i x u := ⟨p, hix, hp⟩
    obtain ⟨y, _, hiy⟩ := hv.2.2 i (hcd i (hu.input_mem_of_pairMember e))
    have he : x = y := Classical.byContradiction (fun hn => h i ⟨x, y, e, hiy, hn⟩)
    obtain ⟨q, hq, hqv⟩ := hiy
    exact I.unique (he ▸ hix) hq ▸ hqv
  have he : ∃ i, Tr_diff_d I s t i := Classical.byContradiction fun h => by
    have H i (hi : Tr_diff_d I s t i) : False := h ⟨i, hi⟩
    rcases KP.ordinal_trichotomy_l K ha hb with e | hab | hba
    · exact hst (sub hs ht (e ▸ fun _ h => h) H)
    · exact hst (sub hs ht (hb.transitive a hab) H)
    · exact hts (sub ht hs (ha.transitive b hba) (fun i ⟨x, y, hx, hy, hn⟩ => H i ⟨y, x, hy, hx, Ne.symm hn⟩))
  obtainₛ P, read := ⟪i ∈ a | Tr_diff_d(s, t, i)⟫ using I
  obtain ⟨i, hi⟩ := he
  have hia : M.mem i a := by
    obtain ⟨x, _, hx, _, _⟩ := hi
    exact hs.input_mem_of_pairMember hx
  obtain ⟨j, hj, hm⟩ := KP.mem_minimal_exists_d K ⟨i, (read i).mpr ⟨hia, hi⟩⟩
  obtain ⟨hja, hjd⟩ := (read j).mp hj
  have hjb : M.mem j b := by
    obtain ⟨_, y, _, hy, _⟩ := hjd
    exact ht.input_mem_of_pairMember hy
  exact ⟨j, hja, hjb, hjd, fun i hi h =>
    hm i ((read i).mpr ⟨ha.transitive j hja i hi, h⟩) hi⟩

set_predicate Tr_domain_d / tr_domain_m (C i) in M using I :=
  ⟪∃ s ∈ C, ∃ x, Formula.satisfies_orderedPairMem_iff(i, x, s)⟫

/-- 前缀链的极限是其函数图之并，定义域为各节点长度的上确界。 -/
theoremₛ tr_chain_union_l (Z) {κ D C} (hκ)
    (hc : Tr_chain_d C) (ht : ∀ s, M.mem s C → Tr_node_d I κ D s) :
    ∃ U a, M.IsUnionOf U C ∧ M.MemberSubset a κ ∧ M.IsOrdinal a ∧
      M.IsSetFunctionFromTo I U a D ∧ (∀ i, M.mem i a ↔ Tr_domain_d I C i) := by
  obtainₛ a, ha := ⟪i ∈ κ | Tr_domain_d(C, i)⟫ using I
  have read i : M.mem i a ↔ Tr_domain_d I C i := by
    refine (ha i).trans ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨s, hs, x, hix⟩ := h
    obtain ⟨b, hb, hf⟩ := ht s hs
    balance [hκ.transitive, hf.input_mem_of_pairMember]
  have sub : M.MemberSubset a κ := fun i hi => ((ha i).mp hi).1
  have ao := hκ.of_transitive_subset sub (fun i hi j hj => by
    obtain ⟨s, hs, x, hix⟩ := (read i).mp hi
    obtain ⟨b, hb, hf⟩ := ht s hs
    obtain ⟨y, _, hjy⟩ := hf.2.2 j ((hκ.mem hb).transitive i (hf.input_mem_of_pairMember hix) j hj)
    exact (read j).mpr ⟨s, hs, y, hjy⟩)
  obtainₛ U, hU := ⟪⋃C⟫
  have pair i x : M.PairMember I i x U ↔ ∃ s, M.mem s C ∧ M.PairMember I i x s := by
    refine ⟨fun ⟨p, h, hp⟩ => ?_, fun ⟨s, hs, p, h, hp⟩ => ⟨p, h, (hU p).mpr ⟨s, hs, hp⟩⟩⟩
    obtain ⟨s, hs, hp⟩ := (hU p).mp hp
    exact ⟨s, hs, p, h, hp⟩
  refine ⟨U, a, hU, sub, ao, ⟨⟨?_, ?_⟩, ?_, ?_⟩, read⟩
  · intro p hp
    obtain ⟨s, hs, hp⟩ := (hU p).mp hp
    obtain ⟨_, _, f⟩ := ht s hs
    balance [f.1.1]
  · intro i x y hx hy
    obtain ⟨s, hs, hx⟩ := (pair i x).mp hx
    obtain ⟨t, ht', hy⟩ := (pair i y).mp hy
    obtain ⟨_, _, sf⟩ := ht s hs
    obtain ⟨_, _, tf⟩ := ht t ht'
    rcases hc s hs t ht' with h | h
    · obtain ⟨p, hp, hp'⟩ := hx
      exact tf.1.2 i x y ⟨p, hp, h p hp'⟩ hy
    · obtain ⟨p, hp, hp'⟩ := hy
      exact sf.1.2 i x y hx ⟨p, hp, h p hp'⟩
  · intro i
    exact (read i).trans ⟨fun ⟨s, hs, x, h⟩ => ⟨x, (pair i x).mpr ⟨s, hs, h⟩⟩,
      fun ⟨x, h⟩ => ((pair i x).mp h).imp fun s hs => ⟨hs.1, x, hs.2⟩⟩
  · intro i hi
    obtain ⟨s, hs, x, h⟩ := (read i).mp hi
    obtain ⟨_, _, f⟩ := ht s hs
    exact ⟨x, f.output_mem_of_pairMember h, (pair i x).mpr ⟨s, hs, h⟩⟩

/-- 以序数编号的链覆盖把反链单射到链的下标。 -/
theoremₛ tr_chain_cover_bound_l (Z) {A κ P H} (hκ)
    (hH : M.IsSetFunctionFromTo I H κ P) (h : Tr_antichain_d A)
    (hc : ∀ i C, M.PairMember I i C H → Tr_chain_d C)
    (cover : ∀ s, M.mem s A → ∃ i, Tr_index_d I H s i) : M.CardinalLessOrEqual I A κ := by
  let ρ : Env M 1 := ⟨fun _ => H, fun _ => H⟩
  have idx {s i} (h : Tr_index_d I H s i) : M.mem i κ := by
    obtain ⟨_, h, _⟩ := h
    exact hH.input_mem_of_pairMember h
  obtainₛ g₀, fn, edge := ⟪s ∈ A ↦ i ∈ κ | Tr_index_d(H, s, i) ∧ ∀ j ∈ i, ¬ Tr_index_d(H, s, j)⟫ using I
  case total =>
    intro s hs
    let ψ : UnarySchema 2 := {code := closedₛ (tr_index_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
    have sat i : ψ.denote (ρ.push s) i ↔ Tr_index_d I H s i := readₛ tr_index_sat_l I _ _ _ _
    obtain ⟨i, hi⟩ := cover s hs
    obtain ⟨j, _, hj, hm⟩ := ZF.ordinal_min_l Z ψ (ρ.push s) (hκ.mem (idx hi)) ((sat i).mpr hi)
    exact ⟨j, ⟨(sat j).mp hj, fun k hk h => hm k hk ((sat k).mpr h)⟩⟩
  case unique =>
    intro s _ i j hi hj
    obtain ⟨hi, hii⟩ := hi
    obtain ⟨hj, hjj⟩ := hj
    exact (hκ.compare_eq_l Z.1 (idx hi) (idx hj)).elim id
      (fun e => (e.elim (fun e => hjj i e hi) (fun e => hii j e hj)).elim)
  refine ⟨g₀, fn, ?_⟩
  intro s t i e₁ e₂
  obtain ⟨hs, hi⟩ := (edge s i).mp e₁
  obtain ⟨ht, hj⟩ := (edge t i).mp e₂
  obtain ⟨C, hC, hsC⟩ := hi.1
  obtain ⟨D, hD, htD⟩ := hj.1
  have eq := hH.1.2 i C D hC hD
  subst D
  exact (hc i C hC s hsC t htD).elim (h s hs t ht) (fun e => (h t ht s hs e).symm)

end YesMetaZFC.SetTheory.Combinatorics
