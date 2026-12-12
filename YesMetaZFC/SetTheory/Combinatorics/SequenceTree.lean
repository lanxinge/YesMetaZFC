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
theorem tr_space_l (Z : M.Models ZF) {κ} (hκ : M.IsOrdinal κ) (D : M.Domain) :
    ∃ T, ∀ s, M.mem s T ↔ Tr_node_d I κ D s := by
  obtain ⟨P, hP⟩ := ZF.exists_cartesianProduct Z I κ D
  obtain ⟨Q, hQ⟩ := ZF.exists_powerSet Z P
  let φ : UnarySchema 2 := {code := closedₛ (tr_node_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => κ, fun _ => κ⟩ : Env M 1).push D
  obtain ⟨T, hT⟩ := ZF.separation_exists_d Z φ ρ Q
  refine ⟨T, fun s => (hT s).trans ?_⟩
  have r : φ.denote ρ s ↔ Tr_node_d I κ D s := readₛ tr_node_sat_l I Z.1 _ _ _ _
  refine ⟨fun h => r.mp h.2, fun ⟨a, ha, hs⟩ => ⟨(hQ s).mpr ?_, r.mpr ⟨a, ha, hs⟩⟩⟩
  intro p hp
  obtain ⟨i, x, h⟩ := hs.1.1 p hp
  have hix : M.PairMember I i x s := ⟨p, h, hp⟩
  exact (hP p).mpr ⟨i, hκ.transitive a ha i (hs.input_mem_of_pairMember hix),
    x, hs.output_mem_of_pairMember hix, h⟩

/-- 取实际函数图的前缀，同时保留字母表和限制方程。 -/
theorem tr_restrict_l (Z : M.Models ZF) {s a b D} (ha : M.IsOrdinal a)
    (hb : M.mem b a) (hs : M.IsSetFunctionFromTo I s a D) :
    ∃ t, M.IsSetFunctionFromTo I t b D ∧ M.IsRestrictionOf I t s b ∧ M.MemberSubset t s := by
  obtain ⟨t, ht⟩ := ZF.exists_restriction Z I s b
  exact ⟨t, ht.isSetFunctionFromTo hs (ha.transitive b hb), ht, fun p hp => by
    obtain ⟨i, x, h⟩ := ht.1 p hp
    obtain ⟨q, hq, hqs⟩ := ((ht.2 i x).mp ⟨p, h, hp⟩).2
    exact I.unique hq h ▸ hqs⟩

/-- 末端写入字母得到同一字母表上的后继长度前缀。 -/
theorem tr_append_l (K : M.Models KP) {s a b D x} (ha : M.IsOrdinal a)
    (hb : M.SuccessorOf b a) (hs : M.IsSetFunctionFromTo I s a D) (hx : M.mem x D) :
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
theorem tr_diff_incomp_l {s t i} (hs : M.IsSetFunction I s) (ht : M.IsSetFunction I t)
    (h : Tr_diff_d I s t i) : ¬ M.MemberSubset s t ∧ ¬ M.MemberSubset t s := by
  obtain ⟨x, y, ⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩, h⟩ := h
  exact ⟨fun e => h (ht.2 i x y ⟨p, hp, e p hp'⟩ ⟨q, hq, hq'⟩),
    fun e => h (hs.2 i x y ⟨p, hp, hp'⟩ ⟨q, hq, e q hq'⟩)⟩

/-- 两个不可比较的内部序列有实际的首次分歧坐标。 -/
theorem tr_first_diff_l (Z : M.Models ZF) {s t a b D} (ha : M.IsOrdinal a) (hb : M.IsOrdinal b)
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
  let φ : UnarySchema 2 := {code := closedₛ (tr_diff_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => s, fun _ => s⟩ : Env M 1).push t
  obtain ⟨P, hP⟩ := ZF.separation_exists_d Z φ ρ a
  have read i : M.mem i P ↔ M.mem i a ∧ Tr_diff_d I s t i :=
    (hP i).trans (and_congr_right fun _ => by exact readₛ tr_diff_sat_l I Z.1 _ _ _ _)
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
theorem tr_chain_union_l (Z : M.Models ZF) {κ D C} (hκ : M.IsOrdinal κ)
    (hc : Tr_chain_d C) (ht : ∀ s, M.mem s C → Tr_node_d I κ D s) :
    ∃ U a, M.IsUnionOf U C ∧ M.MemberSubset a κ ∧ M.IsOrdinal a ∧
      M.IsSetFunctionFromTo I U a D ∧ (∀ i, M.mem i a ↔ Tr_domain_d I C i) := by
  let φ : UnarySchema 1 := {code := closedₛ (tr_domain_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => C, fun _ => C⟩
  obtain ⟨a, ha⟩ := ZF.separation_exists_d Z φ ρ κ
  have read i : M.mem i a ↔ Tr_domain_d I C i := by
    have r : φ.denote ρ i ↔ Tr_domain_d I C i := readₛ tr_domain_sat_l I _ _ _
    refine (ha i).trans ⟨fun h => r.mp h.2, fun h => ⟨?_, r.mpr h⟩⟩
    obtain ⟨s, hs, x, hix⟩ := h
    obtain ⟨b, hb, hf⟩ := ht s hs
    balance [hκ.transitive, hf.input_mem_of_pairMember]
  have sub : M.MemberSubset a κ := fun i hi => ((ha i).mp hi).1
  have ao := hκ.of_transitive_subset sub (fun i hi j hj => by
    obtain ⟨s, hs, x, hix⟩ := (read i).mp hi
    obtain ⟨b, hb, hf⟩ := ht s hs
    obtain ⟨y, _, hjy⟩ := hf.2.2 j ((hκ.mem hb).transitive i (hf.input_mem_of_pairMember hix) j hj)
    exact (read j).mpr ⟨s, hs, y, hjy⟩)
  obtain ⟨U, hU⟩ := KP.exists_union (ZF.modelsKP Z) C
  have pair i x : M.PairMember I i x U ↔ ∃ s, M.mem s C ∧ M.PairMember I i x s := by
    refine ⟨fun ⟨p, h, hp⟩ => ?_, fun ⟨s, hs, p, h, hp⟩ => ⟨p, h, (hU p).mpr ⟨s, hs, hp⟩⟩⟩
    obtain ⟨s, hs, hp⟩ := (hU p).mp hp
    exact ⟨s, hs, p, h, hp⟩
  refine ⟨U, a, hU, sub, ao, ⟨⟨?_, ?_⟩, ?_, ?_⟩, read⟩
  · intro p hp
    obtain ⟨s, hs, hp⟩ := (hU p).mp hp
    obtain ⟨_, _, f⟩ := ht s hs
    exact f.1.1 p hp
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
theorem tr_chain_cover_bound_l (Z : M.Models ZF) {A κ P H} (hκ : M.IsOrdinal κ)
    (hH : M.IsSetFunctionFromTo I H κ P) (h : Tr_antichain_d A)
    (hc : ∀ i C, M.PairMember I i C H → Tr_chain_d C)
    (cover : ∀ s, M.mem s A → ∃ i, Tr_index_d I H s i) : M.CardinalLessOrEqual I A κ := by
  let φ : BinarySchema 1 := {code := closedₛ (.conj
    (tr_index_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)
    (Formula.forallMem .newest (.neg (tr_index_m (𝒞 := 𝒞) (.bound 3) (.bound 2) .newest))))}
  let ρ : Env M 1 := ⟨fun _ => H, fun _ => H⟩
  have read s i : φ.denote ρ s i ↔ Tr_index_d I H s i ∧ ∀ j, M.mem j i → ¬ Tr_index_d I H s j := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, tr_index_sat_l I,
      Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff]
    rfl
  have idx {s i} (h : Tr_index_d I H s i) : M.mem i κ := by
    obtain ⟨_, h, _⟩ := h
    exact hH.input_mem_of_pairMember h
  apply ZF.exists_setInjectionFromTo_of_denote Z I φ ρ (source := A) (target := κ)
  · intro s hs
    let ψ : UnarySchema 2 := {code := closedₛ (tr_index_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
    have sat i : ψ.denote (ρ.push s) i ↔ Tr_index_d I H s i := readₛ tr_index_sat_l I _ _ _ _
    obtain ⟨i, hi⟩ := cover s hs
    obtain ⟨j, _, hj, hm⟩ := ZF.ordinal_min_l Z ψ (ρ.push s) (hκ.mem (idx hi)) ((sat i).mpr hi)
    exact ⟨j, (read s j).mpr ⟨(sat j).mp hj, fun k hk h => hm k hk ((sat k).mpr h)⟩⟩
  · intro s _ i j hi hj
    obtain ⟨hi, hii⟩ := (read s i).mp hi
    obtain ⟨hj, hjj⟩ := (read s j).mp hj
    exact (hκ.compare_eq_l Z.1 (idx hi) (idx hj)).elim id
      (fun e => (e.elim (fun e => hjj i e hi) (fun e => hii j e hj)).elim)
  · intro s i _ hi
    exact idx ((read s i).mp hi).1
  · intro s t i hs ht hi hj
    obtain ⟨C, hC, hsC⟩ := ((read s i).mp hi).1
    obtain ⟨D, hD, htD⟩ := ((read t i).mp hj).1
    have eq := hH.1.2 i C D hC hD
    subst D
    exact (hc i C hC s hsC t htD).elim (h s hs t ht) (fun e => (h t ht s hs e).symm)

end YesMetaZFC.SetTheory.Combinatorics
