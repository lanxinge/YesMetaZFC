import YesMetaZFC.SetTheory.Ord.Arithmetic.Semantics
/-!
# 序数算术的递归定理
本层先提取序数算术共同使用的零、后继、极限三分支递归算子，并证明该算子在所有
超限序列上全定义且单值。加法、乘法和幂随后只需分别提供后继步的存在唯一性。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
local_alias "OPC" => YesMetaZFC.SetTheory.Definitional.Project.OrderedPairConvention
local_alias "BinSchema" => YesMetaZFC.SetTheory.Definitional.Project.BinarySchema
local_alias "setCodedSchema" => YesMetaZFC.SetTheory.Definitional.Project.RelationSchema.setCoded
local_alias "transRecSchema" => YesMetaZFC.SetTheory.Definitional.Project.BinarySchema.transfiniteRecursion
namespace Structure
/--
给定初值条件与后继运算的零、后继、极限三分支递归步。
极限步固定取此前序列值域的并。
-/
noncomputable def IsZeroSuccessorLimitStep {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (initialCondition : ℳ.Domain → Prop)
    (successorOperation : ℳ.Domain → ℳ.Domain → Prop) (sequence output : ℳ.Domain) : Prop := (ℳ.IsZeroLengthSequence 𝕀 sequence ∧
      initialCondition output) ∨ (∃ previous,
      ℳ.IsSuccessorLengthSequenceWithLast 𝕀
          sequence previous ∧
        successorOperation previous output) ∨
    ℳ.IsLimitLengthSequenceWithUnion 𝕀 sequence output
namespace SuccessorOf
/-- 同一对象的两个后继相等。 -/
theorem eq {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {left right predecessor : ℳ.Domain} (hLeft : ℳ.SuccessorOf left predecessor) (hRight : ℳ.SuccessorOf right predecessor) :
    left = right := hExt.eq_of_spec_l hLeft hRight
/-- 两个序数若有同一后继，则它们相等。 -/
theorem predecessor_eq {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {successor first second : ℳ.Domain} (hFirstOrdinal : ℳ.IsOrdinal first) (hFirst : ℳ.SuccessorOf successor first)
    (hSecond : ℳ.SuccessorOf successor second) :
    first = second := by
  have hFirstInSuccessor : ℳ.mem first successor := (hFirst first).mpr (Or.inr fun _ => Iff.rfl)
  have hSecondInSuccessor : ℳ.mem second successor := (hSecond second).mpr (Or.inr fun _ => Iff.rfl)
  rcases (hSecond first).mp hFirstInSuccessor with hFirstSecond | hSame
  · rcases (hFirst second).mp hSecondInSuccessor with hSecondFirst | hSame'
    · have hSelf : ℳ.mem first first := by balance [hFirstOrdinal.transitive]
      exact False.elim <| hFirstOrdinal.wellOrder.linear.irrefl first hSelf hSelf
    · exact (hExt.eq_of_same_members second first hSame').symm
  · exact hExt.eq_of_same_members first second hSame
end SuccessorOf
namespace IsOrdinalOne
/-- 任意两个序数一相等。 -/
theorem eq {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {left right : ℳ.Domain} (hLeft : ℳ.IsOrdinalOne left) (hRight : ℳ.IsOrdinalOne right) :
    left = right := by
  obtain_dep ⟨leftZero, hLeftEmpty, hLeftSuccessor⟩ := hLeft
  obtain_dep ⟨rightZero, hRightEmpty, hRightSuccessor⟩ := hRight
  have hZeroEq : leftZero = rightZero := by balance [hExt.eq_of_empty_l]
  subst rightZero
  balance [SuccessorOf.eq]
end IsOrdinalOne
namespace IsSequenceOfLength
/-- 同一序列的两个精确定义域相等。 -/
theorem length_eq {ℳ : Structure.{u}}
    {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ} (hExt : Extensional ℳ)
    {sequence left right : ℳ.Domain} (hLeft : ℳ.IsSequenceOfLength 𝕀 sequence left) (hRight : ℳ.IsSequenceOfLength 𝕀 sequence right) :
    left = right :=
  IsDomainOf.eq hExt hLeft.2.2 hRight.2.2
end IsSequenceOfLength
namespace IsZeroLengthSequence
/-- 零长度序列不可能同时具有后继长度。 -/
theorem not_successorLength {ℳ : Structure.{u}}
    {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ} (hExt : Extensional ℳ)
    {sequence previous : ℳ.Domain} (hZero : ℳ.IsZeroLengthSequence 𝕀 sequence)
    (hSuccessor : ℳ.IsSuccessorLengthSequenceWithLast 𝕀 sequence previous) :
    False := by
  obtain_dep ⟨zero, hZeroSequence, hEmpty⟩ := hZero
  obtain_dep ⟨predecessor, _, length, hLength, hSuccessorSequence, _⟩ := hSuccessor
  have hLengthEq := IsSequenceOfLength.length_eq hExt hZeroSequence hSuccessorSequence
  subst length
  exact hEmpty predecessor hLength.predecessor_mem
/-- 零长度序列不可能同时具有非零极限长度。 -/
theorem not_limitLength {ℳ : Structure.{u}}
    {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ} (hExt : Extensional ℳ)
    {sequence limit : ℳ.Domain} (hZero : ℳ.IsZeroLengthSequence 𝕀 sequence)
    (hLimit : ℳ.IsLimitLengthSequenceWithUnion 𝕀 sequence limit) :
    False := by
  obtain_dep ⟨zero, hZeroSequence, hEmpty⟩ := hZero
  obtain_dep ⟨length, hLimitOrdinal, hLimitSequence, _⟩ := hLimit
  have hLengthEq := IsSequenceOfLength.length_eq hExt hZeroSequence hLimitSequence
  subst length
  obtain_dep ⟨value, hValue⟩ := hLimitOrdinal.2.1
  exact hEmpty value hValue
end IsZeroLengthSequence
namespace IsSuccessorLengthSequenceWithLast
/-- 同一函数序列的后继长度末值唯一。 -/
theorem last_eq {ℳ : Structure.{u}}
    {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ} (hExt : Extensional ℳ)
    {sequence first second : ℳ.Domain}
    (hFirst : ℳ.IsSuccessorLengthSequenceWithLast 𝕀 sequence first)
    (hSecond : ℳ.IsSuccessorLengthSequenceWithLast 𝕀 sequence second) :
    first = second := by
  obtain_dep ⟨firstPredecessor, hFirstOrdinal, firstLength, hFirstLength, hFirstSequence, hFirstValue⟩ := hFirst
  obtain_dep ⟨secondPredecessor, _, secondLength, hSecondLength, hSecondSequence, hSecondValue⟩ := hSecond
  have hLengthEq := IsSequenceOfLength.length_eq hExt hFirstSequence hSecondSequence
  subst secondLength
  have hPredecessorEq := SuccessorOf.predecessor_eq hExt hFirstOrdinal hFirstLength hSecondLength
  subst secondPredecessor
  balance [hFirstSequence.2.1.2]
/-- 后继长度序列不可能同时具有非零极限长度。 -/
theorem not_limitLength {ℳ : Structure.{u}}
    {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ} (hExt : Extensional ℳ)
    {sequence previous limit : ℳ.Domain}
    (hSuccessor : ℳ.IsSuccessorLengthSequenceWithLast 𝕀 sequence previous)
    (hLimit : ℳ.IsLimitLengthSequenceWithUnion 𝕀 sequence limit) :
    False := by
  obtain_dep ⟨predecessor, hPredecessorOrdinal, length, hLength, hSuccessorSequence, _⟩ := hSuccessor
  obtain_dep ⟨limitLength, hLimitOrdinal, hLimitSequence, _⟩ := hLimit
  have hLengthEq := IsSequenceOfLength.length_eq hExt hSuccessorSequence hLimitSequence
  subst limitLength
  obtain_dep ⟨larger, hLargerMember, hPredecessorLarger⟩ :=
    hLimitOrdinal.2.2 predecessor hLength.predecessor_mem
  rcases (hLength larger).mp hLargerMember with hLargerPredecessor | hSame
  · balance [hPredecessorOrdinal.wellOrder.linear.irrefl, hPredecessorOrdinal.transitive]
  · have hEq := hExt.eq_of_same_members larger predecessor hSame
    subst larger
    balance [hPredecessorOrdinal.wellOrder.linear.irrefl]
end IsSuccessorLengthSequenceWithLast
namespace IsLimitLengthSequenceWithUnion
/-- 同一极限长度序列的值域之并唯一。 -/
theorem union_eq {ℳ : Structure.{u}}
    {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ} (hExt : Extensional ℳ)
    {sequence left right : ℳ.Domain}
    (hLeft : ℳ.IsLimitLengthSequenceWithUnion 𝕀 sequence left)
    (hRight : ℳ.IsLimitLengthSequenceWithUnion 𝕀 sequence right) :
    left = right := by
  obtain_dep ⟨leftLength, _, hLeftSequence, leftRange, hLeftRange, hLeftUnion⟩ := hLeft
  obtain_dep ⟨rightLength, _, hRightSequence, rightRange, hRightRange, hRightUnion⟩ := hRight
  have hLengthEq := IsSequenceOfLength.length_eq hExt hLeftSequence hRightSequence
  subst rightLength
  have hRangeEq := IsRangeOf.eq hExt hLeftRange hRightRange
  subst rightRange
  exact hExt.eq_of_spec_l hLeftUnion hRightUnion
end IsLimitLengthSequenceWithUnion
namespace IsRecursiveSequence
/--
递归序列的精确值域就是各定义域位置上的递归值集合。
反向使用递归值单值性，把值域中函数实际选取的值与给定递归值对齐。
-/
theorem range_iff_recursionValue {ℳ : Structure.{u}}
    {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ}
    {operator : ℳ.Domain → ℳ.Domain → Prop}
    {sequence length range : ℳ.Domain}
    (hSequence : ℳ.IsRecursiveSequence 𝕀 operator sequence length)
    (hRange : ℳ.IsRangeOf 𝕀 range sequence)
    (hUnique : ∀ index, ℳ.mem index length →
      ∀ first second,
        ℳ.IsRecursionValue 𝕀 operator index first →
        ℳ.IsRecursionValue 𝕀 operator index second →
        first = second) :
    ∀ value,
      ℳ.mem value range ↔
        ∃ index, ℳ.mem index length ∧
          ℳ.IsRecursionValue 𝕀 operator index value := by
  intro value
  rw [hRange value]
  constructor
  · rintro ⟨index, hValue⟩
    have hIndex : ℳ.mem index length := (hSequence.1.2.2 index).mpr ⟨value, hValue⟩
    exact_pack ⟨index, hIndex, by balance [hSequence.recursionValue_of_pairMember]⟩
  · rintro ⟨index, hIndex, hValue⟩
    obtain_dep ⟨selected, hSelected⟩ := (hSequence.1.2.2 index).mp hIndex
    have hSelectedValue := hSequence.recursionValue_of_pairMember hIndex hSelected
    have hValueEq := hUnique index hIndex value selected hValue hSelectedValue
    subst selected
    exact ⟨index, hSelected⟩
end IsRecursiveSequence
namespace IsRecursionValue
/--
若某递归值的当前步确为值域之并，则该值域可精确刻画为此前各位置的递归值集合。
-/
theorem limit_range {ℳ : Structure.{u}}
    {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ}
    {operator : ℳ.Domain → ℳ.Domain → Prop}
    {α value : ℳ.Domain}
    (hValue : ℳ.IsRecursionValue 𝕀 operator α value)
    (hLimitStep : ∀ {sequence output},
      ℳ.IsRecursiveSequence 𝕀 operator sequence α →
      operator sequence output →
        ℳ.IsLimitLengthSequenceWithUnion 𝕀 sequence output)
    (hUnique : ∀ index, ℳ.mem index α →
      ∀ first second,
        ℳ.IsRecursionValue 𝕀 operator index first →
        ℳ.IsRecursionValue 𝕀 operator index second →
        first = second) :
    ∃ range, (∀ member,
        ℳ.mem member range ↔
          ∃ index, ℳ.mem index α ∧
            ℳ.IsRecursionValue 𝕀 operator index member) ∧
        ℳ.IsUnionOf value range := by
  obtain_dep ⟨sequence, hSequence, hOutput⟩ := hValue
  obtain_dep ⟨_, _, _, range, hRange, hUnion⟩ := hLimitStep hSequence hOutput
  exact_pack ⟨range, by balance [hSequence.range_iff_recursionValue], hUnion⟩
end IsRecursionValue
end Structure
namespace KP
/-- KP 模型中任意对象都有后继。 -/
theorem exists_successor {ℳ : Structure.{u}} (hKP : ℳ.Models SetTheory.KP) (predecessor : ℳ.Domain) :
    ∃ successor, ℳ.SuccessorOf successor predecessor := by
  obtain_dep ⟨successor, hSuccessor⟩ := exists_insert hKP predecessor predecessor
  refine ⟨successor, fun value => ?_⟩
  rw [hSuccessor value]
  exact ⟨fun h => h.elim Or.inl (fun hEq => hEq ▸ Or.inr fun _ => Iff.rfl),
    fun h => h.elim Or.inl (fun hSame => Or.inr (hKP.1.eq_of_same_members value predecessor hSame))⟩
/-- KP 模型中存在序数一。 -/
theorem exists_ordinalOne {ℳ : Structure.{u}} (hKP : ℳ.Models SetTheory.KP) :
    ∃ one, ℳ.IsOrdinalOne one := by
  obtain_dep ⟨zero, hZero⟩ := exists_empty hKP
  obtain_dep ⟨one, hOne⟩ := exists_successor hKP zero
  exact_pack ⟨one, zero, hZero, hOne⟩
/--
KP 模型中，序数的后继仍是序数。
自动化候选：本定理本应注册为序数后继闭包规则；当前 `APPLY` 无法把未由结论确定的
隐式 `ℳ.Domain` 对象参数暴露为 checked leaf，故暂不注册。
-/
theorem successor_isOrdinal {ℳ : Structure.{u}} (hKP : ℳ.Models SetTheory.KP)
    {predecessor successor : ℳ.Domain} (hPredecessor : ℳ.IsOrdinal predecessor) (hSuccessor : ℳ.SuccessorOf successor predecessor) :
    ℳ.IsOrdinal successor := by
  refine_pack ⟨?_, ?_, ?_⟩
  · intro middle hMiddle value hValue
    rcases (hSuccessor middle).mp hMiddle with hMiddlePredecessor | hSame
    · exact (hSuccessor value).mpr <| Or.inl <|
        hPredecessor.transitive middle hMiddlePredecessor value hValue
    · have hEq := hKP.1.eq_of_same_members middle predecessor hSame
      subst middle
      exact (hSuccessor value).mpr (Or.inl hValue)
  · refine { irrefl := ?_, trans := ?_, compare := ?_ }
    · intro value hValue _
      rcases (hSuccessor value).mp hValue with hValuePredecessor | hSame
      · balance [hPredecessor.wellOrder.linear.irrefl]
      · have hEq := hKP.1.eq_of_same_members value predecessor hSame
        subst value
        balance [hPredecessor.wellOrder.linear.irrefl]
    · intro left _ middle _ right hRight hLeftMiddle hMiddleRight
      rcases (hSuccessor right).mp hRight with hRightPredecessor | hSame
      · have hMiddlePredecessor := hPredecessor.transitive right hRightPredecessor middle hMiddleRight
        balance [hPredecessor.wellOrder.linear.trans, hPredecessor.transitive]
      · have hEq := hKP.1.eq_of_same_members right predecessor hSame
        subst right
        balance [hPredecessor.transitive]
    · intro left hLeft right hRight
      rcases (hSuccessor left).mp hLeft with hLeftPredecessor | hLeftSame
      · rcases (hSuccessor right).mp hRight with hRightPredecessor | hRightSame
        · balance [hPredecessor.wellOrder.linear.compare]
        · have hEq := hKP.1.eq_of_same_members right predecessor hRightSame
          subst right
          exact Or.inr (Or.inl hLeftPredecessor)
      · have hLeftEq := hKP.1.eq_of_same_members left predecessor hLeftSame
        subst left
        rcases (hSuccessor right).mp hRight with hRightPredecessor | hRightSame
        · exact Or.inr (Or.inr hRightPredecessor)
        · exact Or.inl fun value => (hRightSame value).symm
  · intro subset hSubset hNonempty
    by_cases hHasPredecessorMember : ∃ value, ℳ.mem value subset ∧ ℳ.mem value predecessor
    · obtain_dep ⟨intersection, hIntersection⟩ := intersection_exists_d hKP subset predecessor
      have hIntersectionSubset : ℳ.MemberSubset intersection predecessor :=
        fun value hValue => ((hIntersection value).mp hValue).2
      have hIntersectionNonempty : ∃ value, ℳ.mem value intersection := by
        obtain_dep ⟨value, hValueSubset, hValuePredecessor⟩ := hHasPredecessorMember
        exact ⟨value, (hIntersection value).mpr ⟨hValueSubset, hValuePredecessor⟩⟩
      obtain_dep ⟨candidate, hCandidate, hLeast⟩ :=
        hPredecessor.wellOrder.least intersection hIntersectionSubset hIntersectionNonempty
      have hCandidateData := (hIntersection candidate).mp hCandidate
      refine_pack ⟨candidate, hCandidateData.1, ?_⟩
      intro value hValueSubset
      rcases (hSuccessor value).mp (hSubset value hValueSubset) with hValuePredecessor | hSame
      · exact hLeast value <| (hIntersection value).mpr ⟨hValueSubset, hValuePredecessor⟩
      · exact Or.inr <| (hSame candidate).mpr hCandidateData.2
    · obtain_dep ⟨candidate, hCandidate⟩ := hNonempty
      have sameOfMem {x : ℳ.Domain} (hx : ℳ.mem x subset) : ℳ.SameMembers x predecessor := by
        rcases (hSuccessor x).mp (hSubset x hx) with hXP | hSame
        · exact False.elim <| hHasPredecessorMember ⟨x, hx, hXP⟩
        · exact hSame
      refine_pack ⟨candidate, hCandidate, fun value hValue => Or.inl fun member =>
        (sameOfMem hCandidate member).trans (sameOfMem hValue member).symm⟩
/-- KP 模型中的序数一确实是序数。 -/
theorem ordinalOne_isOrdinal {ℳ : Structure.{u}} (hKP : ℳ.Models SetTheory.KP) {one : ℳ.Domain} (hOne : ℳ.IsOrdinalOne one) :
    ℳ.IsOrdinal one := by
  obtain_dep ⟨zero, hZero, hSuccessor⟩ := hOne
  balance [successor_isOrdinal, Structure.IsOrdinal.of_no_members]
end KP
namespace ZF
open Definitional.Project (BinarySchema)
/-- ZF 中，集合编码函数具有精确值域。 -/
theorem exists_range_of_setFunction {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : OPC} (𝕀 : 𝒞.Interpretation ℳ)
    {function domain : ℳ.Domain} (hFunction : ℳ.IsSetFunction 𝕀 function) (hDomain : ℳ.IsDomainOf 𝕀 domain function) :
    ∃ range, ℳ.IsRangeOf 𝕀 range function := by
  let env : Env ℳ 1 := {
    bound := fun _ => function
    free := fun _ => Classical.choice ℳ.nonempty
  }
  have hDenote (x y : ℳ.Domain) :
      (setCodedSchema 𝒞).denote env x y ↔ ℳ.PairMember 𝕀 x y function := by
    simpa [env] using BinarySchema.denote_setCoded_iff 𝕀 env x y
  have hTotal : ∀ input, ℳ.mem input domain →
      ∃ output, (setCodedSchema 𝒞).denote env input output := by
    intro input hInput
    obtain_dep ⟨output, hOutput⟩ := (hDomain input).mp hInput
    exact ⟨output, (hDenote input output).mpr hOutput⟩
  have hUnique : ∀ input, ℳ.mem input domain →
      ∀ first second, (setCodedSchema 𝒞).denote env input first →
        (setCodedSchema 𝒞).denote env input second → first = second := by
    intro input _ first second hFirst hSecond
    exact hFunction.2 input first second ((hDenote input first).mp hFirst) ((hDenote input second).mp hSecond)
  obtain_dep ⟨range, hRange⟩ :=
    exists_functionalImageOn hZF (setCodedSchema 𝒞) env domain hTotal hUnique
  refine ⟨range, fun output => ?_⟩
  rw [hRange output]
  exact ⟨fun ⟨input, _, hOutput⟩ => ⟨input, (hDenote input output).mp hOutput⟩,
    fun ⟨input, hOutput⟩ => ⟨input, (hDomain input).mpr ⟨output, hOutput⟩, (hDenote input output).mpr hOutput⟩⟩
/-- ZF 中，极限长度函数序列具有值域之并。 -/
theorem exists_limitLengthSequenceWithUnion {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : OPC} (𝕀 : 𝒞.Interpretation ℳ)
    {sequence length : ℳ.Domain} (hSequence : ℳ.IsSequenceOfLength 𝕀 sequence length) (hLimit : ℳ.IsLimitOrdinal length) :
    ∃ union, ℳ.IsLimitLengthSequenceWithUnion 𝕀 sequence union := by
  obtain_dep ⟨range, hRange⟩ := exists_range_of_setFunction hZF 𝕀 hSequence.2.1 hSequence.2.2
  obtain_dep ⟨union, hUnion⟩ := KP.exists_union (ZF.modelsKP hZF) range
  exact_pack ⟨union, length, hLimit, hSequence, range, hRange, hUnion⟩
/--
零、后继、极限三分支算子在所有超限序列上全定义且单值。
证明只要求后继运算本身全定义且单值；零步由固定初值给出，极限步由函数值域的并给出。
-/
theorem zeroSuccessorLimitStep_isClassFunctionOnTransfiniteSequences
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : OPC} (𝕀 : 𝒞.Interpretation ℳ) (initialCondition : ℳ.Domain → Prop)
    (successorOperation : ℳ.Domain → ℳ.Domain → Prop)
    (hInitialCondition : ∃ output, initialCondition output ∧
        ∀ other, initialCondition other → other = output)
    (hSuccessorOperation : ∀ previous, ∃ output, successorOperation previous output ∧
        ∀ other, successorOperation previous other → other = output) :
    ℳ.IsClassFunctionOnTransfiniteSequences 𝕀
      (ℳ.IsZeroSuccessorLimitStep 𝕀 initialCondition successorOperation) := by
  obtain_dep ⟨initial, hInitial, hInitialUnique⟩ := hInitialCondition
  intro sequence hSequence
  obtain_dep ⟨length, hSequence⟩ := hSequence
  rcases Structure.IsOrdinal.classify hZF.1 hSequence.1 with hZero | hSuccessor | hLimit
  · have hZeroLength : ℳ.IsZeroLengthSequence 𝕀 sequence := ⟨length, hSequence, hZero⟩
    refine_pack ⟨initial, Or.inl ⟨hZeroLength, hInitial⟩, fun other hOther => ?_⟩
    rcases hOther with hOther | ⟨_, hPrevious, _⟩ | hOther
    · balance [hInitialUnique, hOther.2]
    · exact False.elim <| hZeroLength.not_successorLength hZF.1 hPrevious
    · exact False.elim <| hZeroLength.not_limitLength hZF.1 hOther
  · obtain_dep ⟨predecessor, hPredecessorOrdinal, hLength⟩ := hSuccessor
    have hPredecessorMem : ℳ.mem predecessor length := (hLength predecessor).mpr (Or.inr fun _ => Iff.rfl)
    obtain_dep ⟨previous, hPreviousValue⟩ := (hSequence.2.2 predecessor).mp hPredecessorMem
    have hSuccessorLength : ℳ.IsSuccessorLengthSequenceWithLast 𝕀 sequence previous :=
      ⟨predecessor, hPredecessorOrdinal, length, hLength, hSequence, hPreviousValue⟩
    obtain_dep ⟨output, hOutput, hOutputUnique⟩ := hSuccessorOperation previous
    refine_pack ⟨output, Or.inr (Or.inl ⟨previous, hSuccessorLength, hOutput⟩), fun other hOther => ?_⟩
    rcases hOther with hOther | ⟨otherPrevious, hOtherLength, hOtherOutput⟩ | hOther
    · exact False.elim <| hOther.1.not_successorLength hZF.1 hSuccessorLength
    · have hPreviousEq := hOtherLength.last_eq hZF.1 hSuccessorLength
      subst otherPrevious
      balance [hOutputUnique]
    · exact False.elim <| hSuccessorLength.not_limitLength hZF.1 hOther
  · obtain_dep ⟨union, hLimitLength⟩ := exists_limitLengthSequenceWithUnion hZF 𝕀 hSequence hLimit
    refine_pack ⟨union, Or.inr (Or.inr hLimitLength), fun other hOther => ?_⟩
    rcases hOther with hOther | ⟨_, hPrevious, _⟩ | hOther
    · exact False.elim <| hOther.1.not_limitLength hZF.1 hLimitLength
    · exact False.elim <| hPrevious.not_limitLength hZF.1 hLimitLength
    · balance [hOther.union_eq hZF.1]

/-- 算子步与其 schema 解释逐点等价时，保持在超限序列上的全定义单值性。 -/
private theorem classFunctionOnTransfiniteSequences_of_denote_iff
    {ℳ : Structure.{u}} {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ}
    {step : ℳ.Domain → ℳ.Domain → Prop}
    {schema : BinSchema 1} {env : Env ℳ 1}
    (hStep : ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 step)
    (hIff : ∀ sequence output, step sequence output ↔ schema.denote env sequence output) :
    ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 (schema.denote env) := by
  intro sequence hSequence
  obtain_dep ⟨output, hOutput, hUnique⟩ := hStep sequence hSequence
  exact_pack ⟨output, (hIff sequence output).mp hOutput,
    fun other hOther => hUnique other ((hIff sequence other).mpr hOther)⟩

/-- 由超限递归 schema 的算子全定义单值性与语义等价，导出参数化序数域类函数性。 -/
private theorem isClassFunctionOnOrdinals_of_recursionSchema
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : OPC} (𝕀 : 𝒞.Interpretation ℳ)
    (param : ℳ.Domain) (opSchema : BinSchema 1)
    {rel : ℳ.Domain → ℳ.Domain → Prop}
    (hOp : ∀ env : Env ℳ 1, env.bound 0 = param →
      ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 (opSchema.denote env))
    (hDenote : ∀ env : Env ℳ 1, env.bound 0 = param →
      ∀ right value,
        (transRecSchema 𝒞 opSchema).denote env right value ↔ rel right value) :
    ℳ.IsClassFunctionOnOrdinals rel := by
  let env : Env ℳ 1 := {
    bound := fun _ => param
    free := fun _ => Classical.choice ℳ.nonempty
  }
  have hClass := transfiniteRecursion_isClassFunctionOnOrdinals hZF 𝕀 env opSchema (hOp env rfl)
  intro right hRight
  obtain_dep ⟨value, hValue, hUnique⟩ := hClass right hRight
  exact_pack ⟨value, (hDenote env rfl right value).mp hValue,
    fun other hOther => hUnique other ((hDenote env rfl right other).mpr hOther)⟩

/-- 在左参数为序数的条件下，乘法递归步与一般三分支递归步等价。 -/
private theorem ordinalMultiplicationStep_iff_zeroSuccessorLimitStep
    {ℳ : Structure.{u}} {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ}
    {left : ℳ.Domain} (hLeft : ℳ.IsOrdinal left) (sequence output : ℳ.Domain) :
    ℳ.IsOrdinalMultiplicationStep 𝕀 left sequence output ↔
      ℳ.IsZeroSuccessorLimitStep 𝕀
        (fun value => ∀ member, ¬ ℳ.mem member value)
        (fun previous value => ℳ.IsOrdinalAddition 𝕀 value previous left)
        sequence output :=
  ⟨fun h => h.elim (fun hOut => False.elim (hOut.1 hLeft)) And.right,
   fun h => Or.inr ⟨hLeft, h⟩⟩

/-- 通用零步刻画：当零步由唯一初值决定且存在递归值时，零处递归值恰为初值。 -/
private theorem recursionValue_zero_iff
    {ℳ : Structure.{u}} {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ}
    (hExt : Extensional ℳ)
    {init : ℳ.Domain → Prop} {succOp step : ℳ.Domain → ℳ.Domain → Prop}
    (hStepIff : ∀ sequence output, step sequence output ↔ ℳ.IsZeroSuccessorLimitStep 𝕀 init succOp sequence output)
    (hInitUnique : ∀ {a b}, init a → init b → a = b)
    {zero value : ℳ.Domain}
    (hExists : ∃ selected, ℳ.IsRecursionValue 𝕀 step zero selected)
    (hZero : ∀ member, ¬ ℳ.mem member zero) :
    ℳ.IsRecursionValue 𝕀 step zero value ↔ init value := by
  have forward {v : ℳ.Domain} (hV : ℳ.IsRecursionValue 𝕀 step zero v) : init v := by
    obtain_dep ⟨sequence, hSequence, hOutput⟩ := hV
    have hZeroLength : ℳ.IsZeroLengthSequence 𝕀 sequence := ⟨zero, hSequence.1, hZero⟩
    rcases (hStepIff sequence v).mp hOutput with hZ | ⟨_, hS, _⟩ | hL
    · exact hZ.2
    · exact False.elim <| hZeroLength.not_successorLength hExt hS
    · exact False.elim <| hZeroLength.not_limitLength hExt hL
  refine ⟨forward, fun hVal => ?_⟩
  obtain_dep ⟨selected, hSelected⟩ := hExists
  have hEq : selected = value := hInitUnique (forward hSelected) hVal
  simpa [hEq] using hSelected

/-- 通用后继步刻画：当后继处存在值且前驱值与后继步各自唯一时，后继递归值由前驱经后继步给出。 -/
private theorem recursionValue_successor_iff
    {ℳ : Structure.{u}} {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ}
    (hExt : Extensional ℳ)
    {init : ℳ.Domain → Prop} {succOp step : ℳ.Domain → ℳ.Domain → Prop}
    (hStepIff : ∀ sequence output, step sequence output ↔ ℳ.IsZeroSuccessorLimitStep 𝕀 init succOp sequence output)
    {predecessor successor value : ℳ.Domain}
    (hPredecessor : ℳ.IsOrdinal predecessor) (hSuccessor : ℳ.SuccessorOf successor predecessor)
    (hExistsSucc : ∃ selected, ℳ.IsRecursionValue 𝕀 step successor selected)
    (hPredUnique : ∀ {a b}, ℳ.IsRecursionValue 𝕀 step predecessor a →
      ℳ.IsRecursionValue 𝕀 step predecessor b → a = b)
    (hSuccUnique : ∀ {prev a b}, succOp prev a → succOp prev b → a = b) :
    ℳ.IsRecursionValue 𝕀 step successor value ↔
      ∃ previous, ℳ.IsRecursionValue 𝕀 step predecessor previous ∧ succOp previous value := by
  have characterize {v : ℳ.Domain} (hV : ℳ.IsRecursionValue 𝕀 step successor v) :
      ∃ previous, ℳ.IsRecursionValue 𝕀 step predecessor previous ∧ succOp previous v := by
    obtain_dep ⟨sequence, hSequence, hOutput⟩ := hV
    have hPredecessorMem : ℳ.mem predecessor successor := (hSuccessor predecessor).mpr (Or.inr fun _ => Iff.rfl)
    obtain_dep ⟨previous, hPrevious⟩ := (hSequence.1.2.2 predecessor).mp hPredecessorMem
    have hSuccessorLength : ℳ.IsSuccessorLengthSequenceWithLast 𝕀 sequence previous :=
      ⟨predecessor, hPredecessor, successor, hSuccessor, hSequence.1, hPrevious⟩
    have hPreviousValue : ℳ.IsRecursionValue 𝕀 step predecessor previous :=
      hSequence.recursionValue_of_pairMember hPredecessorMem hPrevious
    rcases (hStepIff sequence v).mp hOutput with hZ | ⟨otherPrevious, hOtherLength, hOtherOutput⟩ | hL
    · exact False.elim <| hZ.1.not_successorLength hExt hSuccessorLength
    · have hPreviousEq := hOtherLength.last_eq hExt hSuccessorLength
      subst otherPrevious
      exact ⟨previous, hPreviousValue, hOtherOutput⟩
    · exact False.elim <| hSuccessorLength.not_limitLength hExt hL
  refine ⟨characterize, ?_⟩
  rintro ⟨previous, hPrevious, hOut⟩
  obtain_dep ⟨selected, hSelected⟩ := hExistsSucc
  obtain_dep ⟨selectedPrevious, hSelectedPrevious, hSelectedOut⟩ := characterize hSelected
  have hPreviousEq := hPredUnique hSelectedPrevious hPrevious
  subst selectedPrevious
  have hSelectedEq := hSuccUnique hSelectedOut hOut
  simpa [hSelectedEq] using hSelected

/-- 通用极限步刻画：极限处递归值恰为此前所有位置递归值集合之并。 -/
private theorem recursionValue_limit_iff
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : OPC} (𝕀 : 𝒞.Interpretation ℳ)
    {init : ℳ.Domain → Prop} {succOp step : ℳ.Domain → ℳ.Domain → Prop}
    (hStepIff : ∀ sequence output, step sequence output ↔ ℳ.IsZeroSuccessorLimitStep 𝕀 init succOp sequence output)
    {limit value : ℳ.Domain} (hLimit : ℳ.IsLimitOrdinal limit)
    (hExistsLimit : ∃ selected, ℳ.IsRecursionValue 𝕀 step limit selected)
    (hIndexUnique : ∀ {index}, ℳ.mem index limit → ∀ {a b},
      ℳ.IsRecursionValue 𝕀 step index a → ℳ.IsRecursionValue 𝕀 step index b → a = b) :
    ℳ.IsRecursionValue 𝕀 step limit value ↔
      ∃ range, (∀ member,
          ℳ.mem member range ↔
            ∃ index, ℳ.mem index limit ∧
              ℳ.IsRecursionValue 𝕀 step index member) ∧
        ℳ.IsUnionOf value range := by
  have characterize {v : ℳ.Domain} (hV : ℳ.IsRecursionValue 𝕀 step limit v) :
      ∃ range, (∀ member,
          ℳ.mem member range ↔
            ∃ index, ℳ.mem index limit ∧
              ℳ.IsRecursionValue 𝕀 step index member) ∧
        ℳ.IsUnionOf v range := by
    refine Structure.IsRecursionValue.limit_range hV ?_
      (fun index hIndex _ _ hF hS => hIndexUnique hIndex hF hS)
    intro sequence output hSequence hOutput
    obtain_dep ⟨_, hCanonical⟩ := exists_limitLengthSequenceWithUnion hZF 𝕀 hSequence.1 hLimit
    rcases (hStepIff sequence output).mp hOutput with hZ | ⟨_, hS, _⟩ | hL
    · exact False.elim <| hZ.1.not_limitLength hZF.1 hCanonical
    · exact False.elim <| hS.not_limitLength hZF.1 hCanonical
    · exact hL
  refine ⟨characterize, ?_⟩
  rintro ⟨range, hRange, hUnion⟩
  obtain_dep ⟨selected, hSelected⟩ := hExistsLimit
  obtain_dep ⟨selectedRange, hSelectedRange, hSelectedUnion⟩ := characterize hSelected
  have hRangeEq : range = selectedRange := by balance [hZF.1.eq_of_spec_l]
  subst selectedRange
  have hValueEq := Structure.IsUnionOf.eq hZF.1 hUnion hSelectedUnion
  simpa [hValueEq] using hSelected

/-- 固定左参数的序数加法递归步在所有超限序列上全定义且单值。 -/
theorem ordinalAdditionStep_isClassFunctionOnTransfiniteSequences
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (left : ℳ.Domain) :
    ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 (ℳ.IsOrdinalAdditionStep 𝕀 left) := by
  have hStep := zeroSuccessorLimitStep_isClassFunctionOnTransfiniteSequences
    hZF 𝕀 (fun output => output = left) (fun previous output => ℳ.SuccessorOf output previous)
    ⟨left, rfl, fun _ hOther => hOther⟩
    fun previous => by
      obtain_dep ⟨output, hOutput⟩ := KP.exists_successor (ZF.modelsKP hZF) previous
      exact ⟨output, hOutput, fun _ hOther => Structure.SuccessorOf.eq hZF.1 hOther hOutput⟩
  simpa [Structure.IsZeroSuccessorLimitStep, Structure.IsOrdinalAdditionStep] using! hStep
/--
加法递归算子的 schema 解释在所有超限序列上全定义且单值。
-/
theorem ordinalAdditionOperator_isClassFunctionOnTransfiniteSequences
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (env : Env ℳ 1) :
    ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 ((Definitional.Project.BinarySchema.ordinalAdditionOperator 𝒞).denote env) :=
  classFunctionOnTransfiniteSequences_of_denote_iff
    (ordinalAdditionStep_isClassFunctionOnTransfiniteSequences hZF 𝕀 (env.bound 0))
    fun s o => (BinarySchema.denote_ordinalAdditionOperator_iff 𝕀 hZF.1 env s o).symm
/--
固定左参数后，序数加法关系在所有序数右参数上全定义且单值。
-/
theorem ordinalAddition_isClassFunctionOnOrdinals
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (left : ℳ.Domain) :
    ℳ.IsClassFunctionOnOrdinals (fun right sum =>
        ℳ.IsOrdinalAddition 𝕀 sum left right) :=
  isClassFunctionOnOrdinals_of_recursionSchema hZF 𝕀 left (BinarySchema.ordinalAdditionOperator 𝒞)
    (fun env _ => ordinalAdditionOperator_isClassFunctionOnTransfiniteSequences hZF 𝕀 env)
    fun env hEnv right value => by
      simpa [BinarySchema.ordinalAddition, hEnv] using
        BinarySchema.denote_ordinalAddition_iff 𝕀 hZF.1 env right value
/-- 序数加法对任意左参数与序数右参数存在唯一。 -/
theorem ordinalAddition_existsUnique
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (left : ℳ.Domain) {right : ℳ.Domain} (hRight : ℳ.IsOrdinal right) :
    ∃ sum,
      ℳ.IsOrdinalAddition 𝕀 sum left right ∧
        ∀ other,
          ℳ.IsOrdinalAddition 𝕀 other left right →
            other = sum := by balance [ordinalAddition_isClassFunctionOnOrdinals]
/--
固定左参数的乘法递归步在所有超限序列上全定义且单值。
序数左参数走文献中的零、后继、极限递归；非序数左参数走定义层的空集全定义化分支。
-/
theorem ordinalMultiplicationStep_isClassFunctionOnTransfiniteSequences
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (left : ℳ.Domain) :
    ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 (ℳ.IsOrdinalMultiplicationStep 𝕀 left) := by
  obtain_dep ⟨zero, hZero⟩ := KP.exists_empty (ZF.modelsKP hZF)
  by_cases hLeft : ℳ.IsOrdinal left
  · have hStep := zeroSuccessorLimitStep_isClassFunctionOnTransfiniteSequences
      hZF 𝕀 (fun output => ∀ value, ¬ ℳ.mem value output)
      (fun previous output => ℳ.IsOrdinalAddition 𝕀 output previous left)
      ⟨zero, hZero, fun _ hOther => hZF.1.eq_of_empty_l hOther hZero⟩
      fun previous => ordinalAddition_existsUnique hZF 𝕀 previous hLeft
    intro sequence hSequence
    obtain_dep ⟨output, hOutput, hUnique⟩ := hStep sequence hSequence
    refine_pack ⟨output, Or.inr ⟨hLeft, hOutput⟩, fun other hOther => ?_⟩
    rcases hOther with hOutside | hIn
    · exact False.elim <| hOutside.1 hLeft
    · balance [hUnique, hIn.2]
  · intro sequence _
    refine_pack ⟨zero, Or.inl ⟨hLeft, hZero⟩, fun other hOther => ?_⟩
    rcases hOther with hOutside | hIn
    · balance [hZF.1.eq_of_empty_l hOutside.2]
    · exact False.elim <| hLeft hIn.1
/--
乘法递归算子的 schema 解释在所有超限序列上全定义且单值。
-/
theorem ordinalMultiplicationOperator_isClassFunctionOnTransfiniteSequences
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (env : Env ℳ 1) :
    ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 ((Definitional.Project.BinarySchema.ordinalMultiplicationOperator 𝒞).denote
        env) :=
  classFunctionOnTransfiniteSequences_of_denote_iff
    (ordinalMultiplicationStep_isClassFunctionOnTransfiniteSequences hZF 𝕀 (env.bound 0))
    fun s o => (BinarySchema.denote_ordinalMultiplicationOperator_iff 𝕀 hZF.1 env s o).symm
/--
固定左参数后，全定义化的序数乘法关系在所有序数右参数上全定义且单值。
后续序数算术定理仍会显式假设左参数为序数；域外分支只服务递归内核的全定义合同。
-/
theorem ordinalMultiplication_isClassFunctionOnOrdinals
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (left : ℳ.Domain) :
    ℳ.IsClassFunctionOnOrdinals (fun right product =>
        ℳ.IsOrdinalMultiplication 𝕀 product left right) :=
  isClassFunctionOnOrdinals_of_recursionSchema hZF 𝕀 left (BinarySchema.ordinalMultiplicationOperator 𝒞)
    (fun env _ => ordinalMultiplicationOperator_isClassFunctionOnTransfiniteSequences hZF 𝕀 env)
    fun env hEnv right value => by
      simpa [BinarySchema.ordinalMultiplication, hEnv] using
        BinarySchema.denote_ordinalMultiplication_iff 𝕀 hZF.1 env right value
/-- 全定义化的序数乘法对任意左参数与序数右参数存在唯一。 -/
theorem ordinalMultiplication_existsUnique
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (left : ℳ.Domain) {right : ℳ.Domain} (hRight : ℳ.IsOrdinal right) :
    ∃ product,
      ℳ.IsOrdinalMultiplication 𝕀 product left right ∧
        ∀ other,
          ℳ.IsOrdinalMultiplication 𝕀 other left right →
            other = product := by balance [ordinalMultiplication_isClassFunctionOnOrdinals]
/--
固定序数底数的幂递归步在所有超限序列上全定义且单值。
底数的序数性保证后继步中的 `previous * base` 处于乘法关系的序数右参数域。
-/
theorem ordinalExponentiationStep_isClassFunctionOnTransfiniteSequences
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {base : ℳ.Domain} (hBase : ℳ.IsOrdinal base) :
    ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 (ℳ.IsOrdinalExponentiationStep 𝕀 base) := by
  obtain_dep ⟨one, hOne⟩ := KP.exists_ordinalOne (ZF.modelsKP hZF)
  have hStep := zeroSuccessorLimitStep_isClassFunctionOnTransfiniteSequences
    hZF 𝕀 ℳ.IsOrdinalOne (fun previous output => ℳ.IsOrdinalMultiplication 𝕀 output previous base)
    ⟨one, hOne, fun _ hOther => Structure.IsOrdinalOne.eq hZF.1 hOther hOne⟩
    fun previous => ordinalMultiplication_existsUnique hZF 𝕀 previous hBase
  simpa [Structure.IsZeroSuccessorLimitStep, Structure.IsOrdinalExponentiationStep] using! hStep
/--
幂递归算子的 schema 解释在所有超限序列上全定义且单值。
-/
theorem ordinalExponentiationOperator_isClassFunctionOnTransfiniteSequences
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (env : Env ℳ 1) (hBase : ℳ.IsOrdinal (env.bound 0)) :
    ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 ((Definitional.Project.BinarySchema.ordinalExponentiationOperator 𝒞).denote
        env) :=
  classFunctionOnTransfiniteSequences_of_denote_iff
    (ordinalExponentiationStep_isClassFunctionOnTransfiniteSequences hZF 𝕀 hBase)
    fun s o => (BinarySchema.denote_ordinalExponentiationOperator_iff 𝕀 hZF.1 env s o).symm
/--
固定序数底数后，序数幂关系在所有序数指数上全定义且单值。
-/
theorem ordinalExponentiation_isClassFunctionOnOrdinals
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {base : ℳ.Domain} (hBase : ℳ.IsOrdinal base) :
    ℳ.IsClassFunctionOnOrdinals (fun exponent power =>
        ℳ.IsOrdinalExponentiation 𝕀 power base exponent) :=
  isClassFunctionOnOrdinals_of_recursionSchema hZF 𝕀 base (BinarySchema.ordinalExponentiationOperator 𝒞)
    (fun env hEnv => ordinalExponentiationOperator_isClassFunctionOnTransfiniteSequences
      hZF 𝕀 env (hEnv ▸ hBase))
    fun env hEnv exponent value => by
      simpa [BinarySchema.ordinalExponentiation, hEnv] using
        BinarySchema.denote_ordinalExponentiation_iff 𝕀 hZF.1 env exponent value
/-- 序数幂对序数底数与序数指数存在唯一。 -/
theorem ordinalExponentiation_existsUnique
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {base exponent : ℳ.Domain} (hBase : ℳ.IsOrdinal base) (hExponent : ℳ.IsOrdinal exponent) :
    ∃ power,
      ℳ.IsOrdinalExponentiation 𝕀 power base exponent ∧
        ∀ other,
          ℳ.IsOrdinalExponentiation 𝕀 other base exponent →
            other = power := by balance [ordinalExponentiation_isClassFunctionOnOrdinals]
/-- 加法的零步方程：`left + 0 = left`。 -/
theorem ordinalAddition_zero_iff
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {sum left zero : ℳ.Domain} (hZero : ∀ value, ¬ ℳ.mem value zero) :
    ℳ.IsOrdinalAddition 𝕀 sum left zero ↔
      sum = left :=
  recursionValue_zero_iff hZF.1 (fun _ _ => Iff.rfl) (fun {_ _} ha hb => ha.trans hb.symm)
    (let ⟨v, hv, _⟩ := ordinalAddition_existsUnique hZF 𝕀 left (Structure.IsOrdinal.of_no_members hZero)
     ⟨v, hv⟩)
    hZero
/-- 乘法的零步方程：序数左参数乘零得到空集。 -/
theorem ordinalMultiplication_zero_iff
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {product left zero : ℳ.Domain} (hLeft : ℳ.IsOrdinal left) (hZero : ∀ value, ¬ ℳ.mem value zero) :
    ℳ.IsOrdinalMultiplication 𝕀 product left zero ↔
      ∀ value, ¬ ℳ.mem value product :=
  recursionValue_zero_iff hZF.1 (ordinalMultiplicationStep_iff_zeroSuccessorLimitStep hLeft)
    hZF.1.eq_of_empty_l
    (let ⟨v, hv, _⟩ := ordinalMultiplication_existsUnique hZF 𝕀 left (Structure.IsOrdinal.of_no_members hZero)
     ⟨v, hv⟩)
    hZero
/-- 幂的零步方程：序数底数的零次幂是序数一。 -/
theorem ordinalExponentiation_zero_iff
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {power base zero : ℳ.Domain} (hBase : ℳ.IsOrdinal base) (hZero : ∀ value, ¬ ℳ.mem value zero) :
    ℳ.IsOrdinalExponentiation 𝕀 power base zero ↔
      ℳ.IsOrdinalOne power :=
  recursionValue_zero_iff hZF.1 (fun _ _ => Iff.rfl) (Structure.IsOrdinalOne.eq hZF.1)
    (let ⟨v, hv, _⟩ := ordinalExponentiation_existsUnique hZF 𝕀 hBase (Structure.IsOrdinal.of_no_members hZero)
     ⟨v, hv⟩)
    hZero
/--
加法的后继步方程：
`left + successor` 恰为 `left + predecessor` 的后继。
-/
theorem ordinalAddition_successor_iff
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {sum left predecessor successor : ℳ.Domain} (hPredecessor : ℳ.IsOrdinal predecessor) (hSuccessor : ℳ.SuccessorOf successor predecessor) :
    ℳ.IsOrdinalAddition 𝕀 sum left successor ↔
      ∃ previous,
        ℳ.IsOrdinalAddition 𝕀
            previous left predecessor ∧
          ℳ.SuccessorOf sum previous :=
  recursionValue_successor_iff hZF.1 (fun _ _ => Iff.rfl) hPredecessor hSuccessor
    (let ⟨v, hv, _⟩ := ordinalAddition_existsUnique hZF 𝕀 left
       (KP.successor_isOrdinal (ZF.modelsKP hZF) hPredecessor hSuccessor)
     ⟨v, hv⟩)
    (fun {_ _} ha hb =>
      let ⟨_, _, hU⟩ := ordinalAddition_existsUnique hZF 𝕀 left hPredecessor
      (hU _ ha).trans (hU _ hb).symm)
    (fun {_ _ _} ha hb => Structure.SuccessorOf.eq hZF.1 ha hb)
/--
乘法的后继步方程：
`left * successor = (left * predecessor) + left`。
-/
theorem ordinalMultiplication_successor_iff
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {product left predecessor successor : ℳ.Domain} (hLeft : ℳ.IsOrdinal left) (hPredecessor : ℳ.IsOrdinal predecessor)
    (hSuccessor : ℳ.SuccessorOf successor predecessor) :
    ℳ.IsOrdinalMultiplication 𝕀
        product left successor ↔
      ∃ previous,
        ℳ.IsOrdinalMultiplication 𝕀
            previous left predecessor ∧
          ℳ.IsOrdinalAddition 𝕀 product previous left :=
  recursionValue_successor_iff hZF.1 (ordinalMultiplicationStep_iff_zeroSuccessorLimitStep hLeft)
    hPredecessor hSuccessor
    (let ⟨v, hv, _⟩ := ordinalMultiplication_existsUnique hZF 𝕀 left
       (KP.successor_isOrdinal (ZF.modelsKP hZF) hPredecessor hSuccessor)
     ⟨v, hv⟩)
    (fun {_ _} ha hb =>
      let ⟨_, _, hU⟩ := ordinalMultiplication_existsUnique hZF 𝕀 left hPredecessor
      (hU _ ha).trans (hU _ hb).symm)
    (fun {prev _ _} ha hb =>
      let ⟨_, _, hU⟩ := ordinalAddition_existsUnique hZF 𝕀 prev hLeft
      (hU _ ha).trans (hU _ hb).symm)
/--
幂的后继步方程：
`base ^ successor = (base ^ predecessor) * base`。
-/
theorem ordinalExponentiation_successor_iff
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {power base predecessor successor : ℳ.Domain} (hBase : ℳ.IsOrdinal base) (hPredecessor : ℳ.IsOrdinal predecessor)
    (hSuccessor : ℳ.SuccessorOf successor predecessor) :
    ℳ.IsOrdinalExponentiation 𝕀
        power base successor ↔
      ∃ previous,
        ℳ.IsOrdinalExponentiation 𝕀
            previous base predecessor ∧
          ℳ.IsOrdinalMultiplication 𝕀 power previous base :=
  recursionValue_successor_iff hZF.1 (fun _ _ => Iff.rfl) hPredecessor hSuccessor
    (let ⟨v, hv, _⟩ := ordinalExponentiation_existsUnique hZF 𝕀 hBase
       (KP.successor_isOrdinal (ZF.modelsKP hZF) hPredecessor hSuccessor)
     ⟨v, hv⟩)
    (fun {_ _} ha hb =>
      let ⟨_, _, hU⟩ := ordinalExponentiation_existsUnique hZF 𝕀 hBase hPredecessor
      (hU _ ha).trans (hU _ hb).symm)
    (fun {prev _ _} ha hb =>
      let ⟨_, _, hU⟩ := ordinalMultiplication_existsUnique hZF 𝕀 prev hBase
      (hU _ ha).trans (hU _ hb).symm)
/--
加法的极限步方程：极限处的值是所有此前加法值组成之集合的并。
-/
theorem ordinalAddition_limit_iff
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {sum left limit : ℳ.Domain} (hLimit : ℳ.IsLimitOrdinal limit) :
    ℳ.IsOrdinalAddition 𝕀 sum left limit ↔
      ∃ range, (∀ value,
          ℳ.mem value range ↔
            ∃ index, ℳ.mem index limit ∧
              ℳ.IsOrdinalAddition 𝕀 value left index) ∧
          ℳ.IsUnionOf sum range :=
  recursionValue_limit_iff hZF 𝕀 (fun _ _ => Iff.rfl) hLimit
    (let ⟨v, hv, _⟩ := ordinalAddition_existsUnique hZF 𝕀 left hLimit.1; ⟨v, hv⟩)
    fun {_} hIndex {_ _} ha hb =>
      let ⟨_, _, hU⟩ := ordinalAddition_existsUnique hZF 𝕀 left (Structure.IsOrdinal.mem hLimit.1 hIndex)
      (hU _ ha).trans (hU _ hb).symm
/--
乘法的极限步方程：极限处的值是所有此前乘法值组成之集合的并。
-/
theorem ordinalMultiplication_limit_iff
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {product left limit : ℳ.Domain} (hLeft : ℳ.IsOrdinal left) (hLimit : ℳ.IsLimitOrdinal limit) :
    ℳ.IsOrdinalMultiplication 𝕀 product left limit ↔
      ∃ range, (∀ value,
          ℳ.mem value range ↔
            ∃ index, ℳ.mem index limit ∧
              ℳ.IsOrdinalMultiplication 𝕀
                value left index) ∧
          ℳ.IsUnionOf product range :=
  recursionValue_limit_iff hZF 𝕀 (ordinalMultiplicationStep_iff_zeroSuccessorLimitStep hLeft) hLimit
    (let ⟨v, hv, _⟩ := ordinalMultiplication_existsUnique hZF 𝕀 left hLimit.1; ⟨v, hv⟩)
    fun {_} hIndex {_ _} ha hb =>
      let ⟨_, _, hU⟩ := ordinalMultiplication_existsUnique hZF 𝕀 left (Structure.IsOrdinal.mem hLimit.1 hIndex)
      (hU _ ha).trans (hU _ hb).symm
/--
幂的极限步方程：极限处的值是所有此前幂值组成之集合的并。
-/
theorem ordinalExponentiation_limit_iff
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {power base limit : ℳ.Domain} (hBase : ℳ.IsOrdinal base) (hLimit : ℳ.IsLimitOrdinal limit) :
    ℳ.IsOrdinalExponentiation 𝕀 power base limit ↔
      ∃ range, (∀ value,
          ℳ.mem value range ↔
            ∃ index, ℳ.mem index limit ∧
              ℳ.IsOrdinalExponentiation 𝕀
                value base index) ∧
          ℳ.IsUnionOf power range :=
  recursionValue_limit_iff hZF 𝕀 (fun _ _ => Iff.rfl) hLimit
    (let ⟨v, hv, _⟩ := ordinalExponentiation_existsUnique hZF 𝕀 hBase hLimit.1; ⟨v, hv⟩)
    fun {_} hIndex {_ _} ha hb =>
      let ⟨_, _, hU⟩ := ordinalExponentiation_existsUnique hZF 𝕀 hBase (Structure.IsOrdinal.mem hLimit.1 hIndex)
      (hU _ ha).trans (hU _ hb).symm
end ZF
end SetTheory
end YesMetaZFC
