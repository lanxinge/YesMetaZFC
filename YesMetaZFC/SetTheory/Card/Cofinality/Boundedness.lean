import YesMetaZFC.SetTheory.Card.Cofinality.Comparison
import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength
import YesMetaZFC.SetTheory.Card.OrdinalCardinality
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.SetTheory.Separation
import YesMetaZFC.Tactic.Witness.Let
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
/-!
# 共尾度与有界子集
本层形式化引理 3.9 的有界性核心。集合在序数中有界，指存在目标序数内部的一个上界，
使集合中每个序数都不超过该上界。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Definitional
namespace Project
namespace Formula
/-- 序数上界公式与“每个成员不超过给定界”一致。 -/
theoremₛ satisfies_isOrdinalUpperBound_iff
    {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {depth : Nat} (env : Env ℳ depth) (set bound : Term depth) :
    satisfies env (isOrdinalUpperBound set bound) ↔
      ∀ value, ℳ.mem value (set.eval env) →
        value = bound.eval env ∨
          ℳ.mem value (bound.eval env) := by
  simp only [isOrdinalUpperBound,
    satisfies_forallMem_iff, satisfies_disj_iff,
    satisfies_extensionalEq_iff_eq hExt, satisfies_mem_iff,
    Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken]
end Formula
end Project
end Definitional

set_predicate_rule ordUpperBound := Definitional.Project.Formula.satisfies_isOrdinalUpperBound_iff

open Definitional.Project
namespace Structure
/-- `set` 是序数 `α` 的有界子集。 -/
noncomputable def IsBoundedSubsetOfOrdinal (ℳ : Structure.{u}) (set α : ℳ.Domain) : Prop :=
  ℳ.IsOrdinal α ∧
    ℳ.MemberSubset set α ∧
      ∃ bound, ℳ.mem bound α ∧
        ∀ value, ℳ.mem value set →
          value = bound ∨ ℳ.mem value bound
namespace IsBoundedSubsetOfOrdinal
/-- 有界子集的目标是序数。 -/
theoremₛ isOrdinal {ℳ : Structure.{u}}
    {set α : ℳ.Domain} (hBounded : ℳ.IsBoundedSubsetOfOrdinal set α) :
    ℳ.IsOrdinal α :=
  hBounded.1
/-- 有界子集确实包含于目标序数。 -/
theoremₛ subset .. (hBounded) :
    ℳ.MemberSubset set α :=
  hBounded.2.1
/-- 读出有界子集的一个序数上界。 -/
theoremₛ exists_bound .. (hBounded) :
    ∃ bound, ℳ.mem bound α ∧
      ∀ value, ℳ.mem value set →
        value = bound ∨ ℳ.mem value bound :=
  hBounded.2.2
/-- 非零极限序数不可能作为自身的有界子集。 -/
theoremₛ not_self {ℳ : Structure.{u}}
    {α : ℳ.Domain} (hα : ℳ.IsLimitOrdinal α) :
    ¬ ℳ.IsBoundedSubsetOfOrdinal α α := by
  intro hBounded
  obtain_dep ⟨bound, hBound, hUpper⟩ := hBounded.exists_bound
  obtain_dep ⟨larger, hLarger, hBoundLarger⟩ := hα.2.2 bound hBound
  rcases hUpper larger hLarger with rfl | hLargerBound
  · balance [hα.1.wellOrder.linear.irrefl]
  · have hSelf : ℳ.mem bound bound := (hα.1.mem hBound).transitive larger hLargerBound bound hBoundLarger
    balance [hα.1.wellOrder.linear.irrefl]
end IsBoundedSubsetOfOrdinal

section LeastBoundDef
variable {ℳ : Structure.{u}} {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)

private set_predicate LeastBound_d / leastBound_m (κ family index bound) in ℳ using 𝕀 :=
  ⟪bound ∈ κ ∧
    (∃ set, Formula.satisfies_orderedPairMem_iff(index, set, family) ∧ ordUpperBound(set, bound)) ∧
    ∀ earlier ∈ bound, ¬ ∃ set,
      Formula.satisfies_orderedPairMem_iff(index, set, family) ∧ ordUpperBound(set, earlier)⟫
end LeastBoundDef

/-- 为模型内部集合族逐点选择目标序数中的最小上界。 -/
private theoremₛ exists_leastFamilyBoundFunction
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {family length κ : ℳ.Domain}
    (hκ : ℳ.IsOrdinal κ) (hFamily : ℳ.IsSequenceOfLength 𝕀 family length)
    (hEachBounded : ∀ index, ℳ.mem index length → ∀ set, ℳ.PairMember 𝕀 index set family →
      ℳ.IsBoundedSubsetOfOrdinal set κ) :
    ∃ bounds, ℳ.IsSetFunctionFromTo 𝕀 bounds length κ ∧
      ∀ index bound, ℳ.PairMember 𝕀 index bound bounds ↔
        ℳ.mem index length ∧ LeastBound_d 𝕀 κ family index bound := by
  have hExt : Extensional ℳ := hZF.1
  letₛ (point) bounds := ⟪index ∈ length ↦ bound ∈ κ | LeastBound_d(κ, family, index, bound)⟫ using 𝕀
  case value =>
    intro input hInput
    obtain_dep ⟨set, hInputSet⟩ := (hFamily.2.2 input).mp hInput
    letₛ candidates := ⟪candidate ∈ κ | ordUpperBound(set, candidate)⟫ with hCandidates
    obtain_dep ⟨someBound, hSomeBound, hSomeUpper⟩ := (hEachBounded input hInput set hInputSet).exists_bound
    obtain_dep ⟨least, hLeastCand, hLeast⟩ := hκ.least_eq_l hZF.1
      (fun c hc => ((hCandidates c).mp hc).1) ⟨someBound, (hCandidates someBound).mpr ⟨hSomeBound, hSomeUpper⟩⟩
    obtain_dep ⟨hLeastκ, hLeastUpper⟩ := (hCandidates least).mp hLeastCand
    have hNoEarlier : ∀ earlier, ℳ.mem earlier least →
        ¬ ∃ otherSet, ℳ.PairMember 𝕀 input otherSet family ∧ ∀ v, ℳ.mem v otherSet → v = earlier ∨ ℳ.mem v earlier := by
      intro earlier hEarlier ⟨otherSet, hOtherSet, hEarlierUpper⟩
      obtain rfl := hFamily.2.1.2 input otherSet set hOtherSet hInputSet
      have hEC : ℳ.mem earlier candidates := (hCandidates earlier).mpr ⟨hκ.transitive least hLeastκ earlier hEarlier, hEarlierUpper⟩
      rcases hLeast earlier hEC with hEq | hLE
      · exact hκ.wellOrder.linear.irrefl least hLeastκ (hEq ▸ hEarlier)
      · exact hκ.wellOrder.linear.irrefl least hLeastκ ((hκ.mem hLeastκ).transitive earlier hEarlier least hLE)
    refine ⟨least, hLeastκ, ⟨hLeastκ, ⟨set, hInputSet, hLeastUpper⟩, hNoEarlier⟩, fun other hOther => ?_⟩
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) (hκ.mem hLeastκ) (hκ.mem hOther.1) with hEq | hLO | hOL
    · exact hEq
    · exact (hOther.2.2 least hLO ⟨set, hInputSet, hLeastUpper⟩).elim
    · exact (hNoEarlier other hOL hOther.2.1).elim
  exact ⟨bounds, hbounds, ebounds⟩

private theorem limit_of_cofinality {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {κ cf : ℳ.Domain} (hCof : ℳ.IsCofinality 𝕀 cf κ) :
    ℳ.IsLimitOrdinal κ :=
  let ⟨_, hs⟩ := hCof.hasCofinalSequence; hs.isLimitOrdinal

private theorem false_of_cofinalRange {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    (hZF : ℳ.Models SetTheory.ZF)
    {κ cf μ f R : ℳ.Domain} (hCof : ℳ.IsCofinality 𝕀 cf κ) (hμ : ℳ.IsCardinal 𝕀 μ)
    (hμcf : ℳ.mem μ cf) (hFn : ℳ.IsSetFunctionFromTo 𝕀 f μ κ)
    (hRange : ℳ.IsRangeOf 𝕀 R f) (hSub : ℳ.IsCofinalSubset R κ) : False := by
  rcases hCof.eq_or_mem_of_cofinalFunctionRange hZF 𝕀 hμ hFn hRange hSub with hEq | hcfμ
  · exact hCof.isCardinal.1.wellOrder.linear.irrefl μ hμcf (hEq ▸ hμcf)
  · balance [hCof.isCardinal.1.wellOrder.linear.irrefl, hCof.isCardinal.1.transitive]

private theorem upper_lt_of_lt {ℳ : Structure.{u}} {a b s : ℳ.Domain} (hb : ℳ.IsOrdinal b) (hab : ℳ.mem a b)
    (ha : ∀ v, ℳ.mem v s → v = a ∨ ℳ.mem v a) :
    ∀ v, ℳ.mem v s → v = b ∨ ℳ.mem v b := fun v hv =>
  Or.inr <| (ha v hv).elim (fun h => h ▸ hab) (hb.transitive a hab v)

/-- 极限序数的任意子集或者有界，或者是共尾子集。 -/
theoremₛ bounded_or_cofinalSubset
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {set α} (hα : ℳ.IsLimitOrdinal α) (hSubset : ℳ.MemberSubset set α) :
    ℳ.IsBoundedSubsetOfOrdinal set α ∨
      ℳ.IsCofinalSubset set α := by
  classical
  by_cases hBounded : ℳ.IsBoundedSubsetOfOrdinal set α
  · exact Or.inl hBounded
  · refine Or.inr ⟨hα, hSubset, fun value => ⟨fun hValue => ?_, ?_⟩⟩
    · apply Classical.byContradiction
      intro hNoLarger
      apply hBounded
      refine ⟨hα.1, hSubset, value, hValue, fun member hMember => ?_⟩
      have hMemberα : ℳ.mem member α := hSubset member hMember
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) (hα.1.mem hMemberα) (hα.1.mem hValue) with
        hSame | hMemberValue | hValueMember
      · exact Or.inl hSame
      · exact Or.inr hMemberValue
      · exact (hNoLarger ⟨member, hMember, hValueMember⟩).elim
    · balance [hα.1.transitive, hSubset] via []
namespace IsCofinality
/--
引理 3.9(i)：基数严格小于 `cf(κ)` 的 `κ` 子集必有界。
这里不需要额外使用 `κ` 的基数性，因此结论对任意具有共尾度见证的极限序数成立。
-/
theoremₛ bounded_of_cardinality_mem
    .. (hZF)
    {𝒞} (𝕀)
    {κ cf set μ} (hCofinality : ℳ.IsCofinality 𝕀 cf κ) (hSubset : ℳ.MemberSubset set κ) (hCardinality : ℳ.IsCardinalOf 𝕀 μ set)
    (hμcf : ℳ.mem μ cf) :
    ℳ.IsBoundedSubsetOfOrdinal set κ := by
  classical
  apply Classical.byContradiction
  intro hNotBounded
  have hCofinalSet : ℳ.IsCofinalSubset set κ :=
    (bounded_or_cofinalSubset hZF (limit_of_cofinality 𝕀 hCofinality) hSubset).resolve_left hNotBounded
  obtain_dep ⟨function, hBijection⟩ := hCardinality.2
  have hFunctionToκ : ℳ.IsSetFunctionFromTo 𝕀 function μ κ :=
    ⟨hBijection.1.1.1, hBijection.1.1.2.1, fun input hInput =>
      let ⟨output, hOutput, hPair⟩ := hBijection.1.1.2.2 input hInput
      ⟨output, hSubset output hOutput, hPair⟩⟩
  have hRange : ℳ.IsRangeOf 𝕀 set function := fun output =>
    ⟨fun hOutput => let ⟨input, _, hPair⟩ := hBijection.2 output hOutput; ⟨input, hPair⟩,
      by balance [hBijection.1.1.output_mem_of_pairMember] via []⟩
  exact false_of_cofinalRange 𝕀 hZF hCofinality hCardinality.1 hμcf hFunctionToκ hRange hCofinalSet
/-- 引理 3.9(ii)：定义域严格小于 `cf(κ)` 的函数，其值域在 `κ` 中有界。 -/
theoremₛ range_bounded_of_domain_mem
    .. (hZF)
    {𝒞} (𝕀)
    {κ cf function length range} (hCofinality) (hLengthCf : ℳ.mem length cf) (hFunction :
      ℳ.IsSetFunctionFromTo 𝕀 function length κ) (hRange : ℳ.IsRangeOf 𝕀 range function) :
    ℳ.IsBoundedSubsetOfOrdinal range κ := by
  classical
  obtain_dep ⟨ν, hν, _⟩ := ZF.ordinalCardinal_existsUnique hZF 𝕀 (hCofinality.isCardinal.1.mem hLengthCf)
  obtain_dep ⟨cardinalToLength, hCardinalToLength⟩ := hν.2
  have hLengthSubsetcf : ℳ.MemberSubset length cf := hCofinality.isCardinal.1.transitive length hLengthCf
  letₛ lengthToCf := ⟪length ↪ cf⟫ using 𝕀 via hLengthSubsetcf with hLengthToCf
  letₛ cardinalToCf := ⟪lengthToCf ∘ cardinalToLength⟫ via hCardinalToLength.1.1, hLengthToCf.1
  have hCardinalToCf : ℳ.IsSetInjectionFromTo 𝕀 cardinalToCf ν cf := ⟨hcardinalToCf, fun a₁ a₂ c h₁ h₂ => by
    obtain_dep ⟨_, b₁, ab₁, bc₁⟩ := (ecardinalToCf a₁ c).mp h₁
    obtain_dep ⟨_, b₂, ab₂, bc₂⟩ := (ecardinalToCf a₂ c).mp h₂
    obtain rfl := hLengthToCf.2 b₁ b₂ c bc₁ bc₂
    exact hCardinalToLength.1.2 a₁ a₂ b₁ ab₁ ab₂⟩
  have hνcf : ℳ.mem ν cf := by
    rcases hν.1.eq_or_mem_of_cardinalLessOrEqual hZF 𝕀 hCofinality.isCardinal ⟨cardinalToCf, hCardinalToCf⟩ with
      rfl | hνcf
    · exact (hCofinality.isCardinal.2 length hLengthCf (hν.2.symm hZF 𝕀)).elim
    · exact hνcf
  have hRangeSubset : ℳ.MemberSubset range κ := fun output hOutput => by
    obtain_dep ⟨input, hPair⟩ := (hRange output).mp hOutput
    balance [hFunction.output_mem_of_pairMember]
  apply Classical.byContradiction
  intro hNotBounded
  have hCofinalRange : ℳ.IsCofinalSubset range κ :=
    (bounded_or_cofinalSubset hZF (limit_of_cofinality 𝕀 hCofinality) hRangeSubset).resolve_left hNotBounded
  letₛ composition := ⟪function ∘ cardinalToLength⟫ via hCardinalToLength.1.1, hFunction with hComp, eComp
  have hCompositionRange : ℳ.IsRangeOf 𝕀 range composition := fun output =>
    ⟨fun hOutput => by
      obtain_dep ⟨middle, hMiddleOutput⟩ := (hRange output).mp hOutput
      obtain_dep ⟨input, hInput, hInputMiddle⟩ := hCardinalToLength.2 middle (hFunction.input_mem_of_pairMember hMiddleOutput)
      exact ⟨input, (eComp input output).mpr ⟨hInput, middle, hInputMiddle, hMiddleOutput⟩⟩,
    fun ⟨_, hIO⟩ => by
      obtain_dep ⟨_, middle, _, hMO⟩ := (eComp _ output).mp hIO
      exact (hRange output).mpr ⟨middle, hMO⟩⟩
  exact false_of_cofinalRange 𝕀 hZF hCofinality hν.1 hνcf hComp hCompositionRange hCofinalRange
/--
少于 `cf(κ)` 个有界子集的并仍有界。
集合族、逐点最小上界函数、两个值域及最终并集都由模型内部集合编码。
-/
theoremₛ familyUnion_bounded_of_length_mem
    .. (hZF)
    {𝒞} (𝕀)
    {κ cf family length familyRange union} (hCofinality hLengthCf hFamily) (hFamilyRange :
      ℳ.IsRangeOf 𝕀 familyRange family) (hUnion :
      ℳ.IsUnionOf union familyRange) (hEachBounded) :
    ℳ.IsBoundedSubsetOfOrdinal union κ := by
  have hκLimit := limit_of_cofinality 𝕀 hCofinality
  obtain_dep ⟨bounds, hBounds, hBoundsValue⟩ :=
    exists_leastFamilyBoundFunction hZF 𝕀 hκLimit.1 hFamily hEachBounded
  letₛ boundRange := ⟪ranₛ(bounds)⟫ with hBoundRange
  obtain_dep ⟨commonBound, hCommonBound, hCommonUpper⟩ :=
    (range_bounded_of_domain_mem hZF 𝕀 hCofinality hLengthCf hBounds hBoundRange).exists_bound
  have hUnionSubset : ℳ.MemberSubset union κ := fun value hValue => by
    obtain_dep ⟨set, hSetRange, hValueSet⟩ := (hUnion value).mp hValue
    obtain_dep ⟨index, hIndexSet⟩ := (hFamilyRange set).mp hSetRange
    exact (hEachBounded index ((hFamily.2.2 index).mpr ⟨set, hIndexSet⟩) set hIndexSet).subset value hValueSet
  refine ⟨hκLimit.1, hUnionSubset, commonBound, hCommonBound, fun value hValue => ?_⟩
  obtain_dep ⟨set, hSetRange, hValueSet⟩ := (hUnion value).mp hValue
  obtain_dep ⟨index, hIndexSet⟩ := (hFamilyRange set).mp hSetRange
  have hIndex : ℳ.mem index length := (hFamily.2.2 index).mpr ⟨set, hIndexSet⟩
  obtain_dep ⟨selectedBound, hSelectedBound, hIndexBound⟩ := hBounds.2.2 index hIndex
  have hSelectedData := ((hBoundsValue index selectedBound).mp hIndexBound).2
  obtain_dep ⟨selectedSet, hIndexSelectedSet, hSelectedUpper⟩ := hSelectedData.2.1
  obtain rfl := hFamily.2.1.2 index selectedSet set hIndexSelectedSet hIndexSet
  have hSelectedCommon := hCommonUpper selectedBound ((hBoundRange selectedBound).mpr ⟨index, hIndexBound⟩)
  rcases hSelectedUpper value hValueSet with rfl | hValueSelected
  · exact hSelectedCommon
  · rcases hSelectedCommon with rfl | hSelectedCommon
    · exact Or.inr hValueSelected
    · exact Or.inr <| (hκLimit.1.mem hCommonBound).transitive selectedBound hSelectedCommon value hValueSelected
/-- 引理 3.9(iii)：模型内部有限序列族的有界子集之并仍有界。 -/
theoremₛ finiteFamilyUnion_bounded
    .. (hZF)
    {𝒞} (𝕀)
    {ω κ cf family length familyRange union} (hω : ℳ.IsOmega ω) (hCofinality) (hLengthFinite : ℳ.mem length ω) (hFamily hFamilyRange hUnion hEachBounded) :
    ℳ.IsBoundedSubsetOfOrdinal union κ := by
  obtain_dep ⟨sequence, hSequence⟩ := hCofinality.hasCofinalSequence
  balance [familyUnion_bounded_of_length_mem, hω.subset_limitOrdinal, ZF.modelsKP,
    hSequence.length_isLimitOrdinal]
end IsCofinality
namespace IsBoundedSubsetOfOrdinal
/-- 两个有界子集的并仍有界；这是引理 3.9(iii) 的二元归纳步。 -/
theoremₛ unionOfTwo
    .. (hZF)
    {union left right α} (hUnion : ℳ.IsUnionOfTwo union left right) (hLeft : ℳ.IsBoundedSubsetOfOrdinal left α)
    (hRight : ℳ.IsBoundedSubsetOfOrdinal right α) :
    ℳ.IsBoundedSubsetOfOrdinal union α := by
  obtain_dep ⟨leftBound, hLeftBound, hLeftUpper⟩ := hLeft.exists_bound
  obtain_dep ⟨rightBound, hRightBound, hRightUpper⟩ := hRight.exists_bound
  have hUnionSubset : ℳ.MemberSubset union α := fun value hValue =>
    ((hUnion value).mp hValue).elim (hLeft.subset value) (hRight.subset value)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) (hLeft.isOrdinal.mem hLeftBound) (hRight.isOrdinal.mem hRightBound) with
    rfl | hLeftRight | hRightLeft
  · refine ⟨hLeft.isOrdinal, hUnionSubset, leftBound, hLeftBound, fun value hValue =>
      ((hUnion value).mp hValue).elim (hLeftUpper value) (hRightUpper value)⟩
  · have hLeftToRight := upper_lt_of_lt (hRight.isOrdinal.mem hRightBound) hLeftRight hLeftUpper
    refine ⟨hLeft.isOrdinal, hUnionSubset, rightBound, hRightBound, fun value hValue =>
      ((hUnion value).mp hValue).elim (hLeftToRight value) (hRightUpper value)⟩
  · have hRightToLeft := upper_lt_of_lt (hLeft.isOrdinal.mem hLeftBound) hRightLeft hRightUpper
    refine ⟨hLeft.isOrdinal, hUnionSubset, leftBound, hLeftBound, fun value hValue =>
      ((hUnion value).mp hValue).elim (hLeftUpper value) (hRightToLeft value)⟩
end IsBoundedSubsetOfOrdinal
end Structure
namespace Definitional
namespace Project
namespace Formula
/-- 序数内有界子集公式与显式序数上界语义一致。 -/

theoremₛ satisfies_isBoundedSubsetOfOrdinal_iff
    {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {depth : Nat} (env : Env ℳ depth) (set α : Term depth) :
    satisfies env (isBoundedSubsetOfOrdinal set α) ↔
      ℳ.IsBoundedSubsetOfOrdinal (set.eval env) (α.eval env) := by
  simp only [isBoundedSubsetOfOrdinal,
    Structure.IsBoundedSubsetOfOrdinal,
    Structure.MemberSubset,
    satisfies_conj_iff, satisfies_isOrdinal_iff,
    satisfies_subset_iff, satisfies_existsMem_iff,
    satisfies_isOrdinalUpperBound_iff hExt,
    Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken]
end Formula
end Project
end Definitional

set_predicate_rule boundedSubset := Definitional.Project.Formula.satisfies_isBoundedSubsetOfOrdinal_iff

end SetTheory
end YesMetaZFC
