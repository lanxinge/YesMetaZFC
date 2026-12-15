import YesMetaZFC.SetTheory.Ord.Arithmetic.Algebra
import YesMetaZFC.Tactic.Witness.Standard
import YesMetaZFC.Tactic.Witness.Let
/-!
# 序数算术的比较与分解
本文件整理序数算术值的成员分解。加法值由左侧初段和右参数索引的尾段值组成；
这一事实是加法序和表示、唯一加法余项以及后续乘法块分解的共同基础。
-/
namespace YesMetaZFC
namespace SetTheory
universe u

local_alias "OPC" => YesMetaZFC.SetTheory.Definitional.Project.OrderedPairConvention

namespace Structure.IsOrdinalAddition
/-- 加法关系的右参数必为序数。 -/
theoremₛ right_isOrdinal
    {ℳ : Structure.{u}} {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ}
    {sum left right : ℳ.Domain} (hSum : ℳ.IsOrdinalAddition 𝕀 sum left right) :
    ℳ.IsOrdinal right := by
  obtain_dep ⟨sequence, hSequence, _⟩ := hSum
  exact hSequence.1.1
end Structure.IsOrdinalAddition

namespace Structure.IsOrdinalMultiplication
/-- 乘法关系的右参数必为序数。 -/
theoremₛ right_isOrdinal
    {ℳ : Structure.{u}} {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ}
    {product left right : ℳ.Domain} (hProduct : ℳ.IsOrdinalMultiplication 𝕀 product left right) :
    ℳ.IsOrdinal right := by
  obtain_dep ⟨sequence, hSequence, _⟩ := hProduct
  exact hSequence.1.1
end Structure.IsOrdinalMultiplication

namespace Structure.IsOrdinalExponentiation
/-- 幂关系的指数参数必为序数。 -/
theoremₛ exponent_isOrdinal
    {ℳ : Structure.{u}} {𝒞 : OPC} {𝕀 : 𝒞.Interpretation ℳ}
    {power base exponent : ℳ.Domain} (hPower : ℳ.IsOrdinalExponentiation 𝕀 power base exponent) :
    ℳ.IsOrdinal exponent := by
  obtain_dep ⟨sequence, hSequence, _⟩ := hPower
  exact hSequence.1.1
end Structure.IsOrdinalExponentiation

namespace ZF

/-- 严格递增的序数关系具有单射性。 -/
private theorem injective_of_strictlyIncreasingOnOrdinals
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    (rel : ℳ.Domain → ℳ.Domain → Prop)
    (hOrd : ∀ {i v}, ℳ.IsOrdinal i → rel i v → ℳ.IsOrdinal v)
    (hInc : ∀ {i j u v}, ℳ.IsOrdinal i → ℳ.IsOrdinal j → ℳ.mem i j →
      rel i u → rel j v → ℳ.mem u v)
    {first second sum : ℳ.Domain}
    (hFirst : ℳ.IsOrdinal first) (hSecond : ℳ.IsOrdinal second)
    (hFirstVal : rel first sum) (hSecondVal : rel second sum) :
    first = second := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) hFirst hSecond with hEq | hLt | hGt
  · exact hEq
  · have hSelf := hInc hFirst hSecond hLt hFirstVal hSecondVal
    exact False.elim <| (hOrd hFirst hFirstVal).wellOrder.linear.irrefl sum hSelf hSelf
  · have hSelf := hInc hSecond hFirst hGt hSecondVal hFirstVal
    exact False.elim <| (hOrd hSecond hSecondVal).wellOrder.linear.irrefl sum hSelf hSelf

/-- 严格递增且单值的序数关系在像上的严格次序与输入序数次序等价。 -/
private theorem values_mem_iff_of_strictlyIncreasingOnOrdinals
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    (rel : ℳ.Domain → ℳ.Domain → Prop)
    (hOrd : ∀ {i v}, ℳ.IsOrdinal i → rel i v → ℳ.IsOrdinal v)
    (hInc : ∀ {i j u v}, ℳ.IsOrdinal i → ℳ.IsOrdinal j → ℳ.mem i j →
      rel i u → rel j v → ℳ.mem u v)
    (hUnique : ∀ {i a b}, ℳ.IsOrdinal i → rel i a → rel i b → a = b)
    {first second firstVal secondVal : ℳ.Domain}
    (hFirst : ℳ.IsOrdinal first) (hSecond : ℳ.IsOrdinal second)
    (hFirstVal : rel first firstVal) (hSecondVal : rel second secondVal) :
    ℳ.mem firstVal secondVal ↔ ℳ.mem first second := by
  refine ⟨fun hVal => ?_, fun hLt => hInc hFirst hSecond hLt hFirstVal hSecondVal⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) hFirst hSecond with hEq | hLt | hGt
  · subst second
    have hValEq := hUnique hFirst hFirstVal hSecondVal
    subst secondVal
    exact False.elim <| (hOrd hFirst hFirstVal).wellOrder.linear.irrefl firstVal hVal hVal
  · exact hLt
  · have hRev := hInc hSecond hFirst hGt hSecondVal hFirstVal
    have hValOrd := hOrd hSecond hSecondVal
    have hSelf := hValOrd.transitive firstVal hVal secondVal hRev
    exact False.elim <| hValOrd.wellOrder.linear.irrefl secondVal hSelf hSelf

/-- 在序数最小元构造中，不存在严格小于最小候选者的合法候选成员。 -/
private theorem not_mem_of_least_eq
    {ℳ : Structure.{u}} {γ candidate earlier : ℳ.Domain}
    (hOrd : ℳ.IsOrdinal γ) (hCand : ℳ.mem candidate γ) (hEarlier : ℳ.mem earlier γ)
    (hEarlierLt : ℳ.mem earlier candidate)
    (hLeast : candidate = earlier ∨ ℳ.mem candidate earlier) :
    False := by
  rcases hLeast with hEq | hCandEarlier
  · subst earlier
    exact hOrd.wellOrder.linear.irrefl candidate hCand hEarlierLt
  · have hSelf := hOrd.wellOrder.linear.trans candidate hCand earlier hEarlier candidate hCand hCandEarlier hEarlierLt
    exact hOrd.wellOrder.linear.irrefl candidate hCand hSelf

/--
`left + right` 的成员恰为 `left` 的成员，或某个更早加法值 `left + index`。
-/
theoremₛ ordinalAddition_mem_iff
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {sum left right value : ℳ.Domain} (hRight : ℳ.IsOrdinal right) (hSum : ℳ.IsOrdinalAddition 𝕀 sum left right) :
    ℳ.mem value sum ↔
      ℳ.mem value left ∨
        ∃ index, ℳ.mem index right ∧
          ℳ.IsOrdinalAddition 𝕀 value left index := by
  let property : ℳ.Domain → Prop := fun current =>
    ∀ currentSum, ℳ.IsOrdinalAddition 𝕀 currentSum left current → ∀ member,
      ℳ.mem member currentSum ↔
        ℳ.mem member left ∨ ∃ index, ℳ.mem index current ∧ ℳ.IsOrdinalAddition 𝕀 member left index
  have hProperty : property right := by
    apply hRight.induction property
    · letₛ D := ⟪x ∈ right |
        ¬ ∀ s, ordAdd(s, left, x) → ∀ y, y ∈ s ↔ y ∈ left ∨ ∃ i ∈ x, ordAdd(y, left, i)⟫ using 𝕀
      exact ⟨D, hD⟩
    · intro current hCurrent hPrevious currentSum hCurrentSum member
      rcases hCurrent.classify hZF.1 with hEmpty | hSuccessor | hLimit
      · have hCurrentSumEq := (ordinalAddition_zero_iff hZF 𝕀 hEmpty).mp hCurrentSum
        refine ⟨fun hM => Or.inl (hCurrentSumEq ▸ hM), ?_⟩
        rintro (hM | ⟨index, hIndex, _⟩)
        · exact hCurrentSumEq.symm ▸ hM
        · exact False.elim (hEmpty index hIndex)
      · obtain_dep ⟨predecessor, hPredecessorOrdinal, hSuccessor⟩ := hSuccessor
        obtain_dep ⟨previousSum, hPreviousSum, hCurrentSuccessor⟩ :=
          (ordinalAddition_successor_iff hZF 𝕀 hPredecessorOrdinal hSuccessor).mp hCurrentSum
        have hPredecessorMem : ℳ.mem predecessor current := (hSuccessor predecessor).mpr (Or.inr fun _ => Iff.rfl)
        have hPreviousMembership := hPrevious predecessor hPredecessorMem previousSum hPreviousSum
        constructor
        · intro hMember
          rcases (hCurrentSuccessor member).mp hMember with hMemberPrevious | hSame
          · rcases (hPreviousMembership member).mp hMemberPrevious with hML | ⟨index, hIndex, hIV⟩
            · exact Or.inl hML
            · exact Or.inr ⟨index, (hSuccessor index).mpr (Or.inl hIndex), hIV⟩
          · have hMemberEq := hZF.1.eq_of_same_members member previousSum hSame
            subst member
            exact Or.inr ⟨predecessor, hPredecessorMem, hPreviousSum⟩
        · rintro (hML | ⟨index, hIndex, hIV⟩)
          · exact (hCurrentSuccessor member).mpr <| Or.inl <| (hPreviousMembership member).mpr (Or.inl hML)
          · rcases (hSuccessor index).mp hIndex with hIndexPred | hSame
            · exact (hCurrentSuccessor member).mpr <| Or.inl <|
                (hPreviousMembership member).mpr <| Or.inr ⟨index, hIndexPred, hIV⟩
            · have hIndexEq := hZF.1.eq_of_same_members index predecessor hSame
              subst index
              obtain_dep ⟨_, _, hUnique⟩ := ordinalAddition_existsUnique hZF 𝕀 left hPredecessorOrdinal
              have hMemberEq : member = previousSum := by
                balance [Eq.trans, hUnique, (hUnique previousSum hPreviousSum).symm]
              subst member
              exact (hCurrentSuccessor previousSum).mpr (Or.inr fun _ => Iff.rfl)
      · obtain_dep ⟨range, hRange, hUnion⟩ := (ordinalAddition_limit_iff hZF 𝕀 hLimit).mp hCurrentSum
        constructor
        · intro hMember
          obtain_dep ⟨rangeValue, hRangeValue, hMemberRange⟩ := (hUnion member).mp hMember
          obtain_dep ⟨index, hIndex, hIndexValue⟩ := (hRange rangeValue).mp hRangeValue
          rcases (hPrevious index hIndex rangeValue hIndexValue member).mp hMemberRange with
            hML | ⟨earlier, hEarlierIndex, hEarlierValue⟩
          · exact Or.inl hML
          · exact Or.inr ⟨earlier, by balance [hLimit.1.transitive], hEarlierValue⟩
        · rintro (hML | ⟨index, hIndex, hIV⟩)
          · obtain_dep ⟨index, hIndex⟩ := hLimit.2.1
            obtain_dep ⟨rangeValue, hRangeValue, _⟩ := ordinalAddition_existsUnique hZF 𝕀 left (hLimit.1.mem hIndex)
            have hMemberRange := (hPrevious index hIndex rangeValue hRangeValue member).mpr (Or.inl hML)
            exact (hUnion member).mpr ⟨rangeValue, (hRange rangeValue).mpr ⟨index, hIndex, hRangeValue⟩, hMemberRange⟩
          · obtain_dep ⟨larger, hLarger, hIndexLarger⟩ := hLimit.2.2 index hIndex
            obtain_dep ⟨rangeValue, hRangeValue, _⟩ := ordinalAddition_existsUnique hZF 𝕀 left (hLimit.1.mem hLarger)
            have hMemberRange := (hPrevious larger hLarger rangeValue hRangeValue member).mpr
              (Or.inr ⟨index, hIndexLarger, hIV⟩)
            exact (hUnion member).mpr ⟨rangeValue, (hRange rangeValue).mpr ⟨larger, hLarger, hRangeValue⟩, hMemberRange⟩
  balance [hProperty sum]

/-- 序数加法值不小于左参数。 -/
theoremₛ ordinalAddition_left_eq_or_mem
    .. (hZF) (𝕀) (hRight hSum) :
    left = sum ∨ ℳ.mem left sum := by
  by_cases hRightEmpty : ∀ value, ¬ ℳ.mem value right
  · exact Or.inl <| ((ordinalAddition_zero_iff hZF 𝕀 hRightEmpty).mp hSum).symm
  · have hRightNonempty : ∃ value, ℳ.mem value right := Classical.not_forall_not.mp hRightEmpty
    letₛ zero := ⟪∅[ℳ]⟫ with hZero
    have hZeroOrdinal : ℳ.IsOrdinal zero := Structure.IsOrdinal.of_no_members hZero
    have hZeroRight : ℳ.mem zero right := by balance [hRight.empty_mem_of_nonempty, ZF.modelsKP]
    have hLeftPlusZero : ℳ.IsOrdinalAddition 𝕀 left left zero := (ordinalAddition_zero_iff hZF 𝕀 hZero).mpr rfl
    exact Or.inr <| (ordinalAddition_mem_iff hZF 𝕀 hRight hSum).mpr <| Or.inr ⟨zero, hZeroRight, hLeftPlusZero⟩

/-- 固定左参数的序数加法可在右侧消去。 -/
theoremₛ ordinalAddition_right_injective
    .. (hZF)
    {𝒞} (𝕀)
    {sum left first second} (hLeft : ℳ.IsOrdinal left) (hFirst : ℳ.IsOrdinal first) (hSecond : ℳ.IsOrdinal second)
    (hFirstSum : ℳ.IsOrdinalAddition 𝕀 sum left first) (hSecondSum : ℳ.IsOrdinalAddition 𝕀 sum left second) :
    first = second :=
  injective_of_strictlyIncreasingOnOrdinals hZF (fun i s => ℳ.IsOrdinalAddition 𝕀 s left i)
    (fun hi hv => ordinalAddition_isOrdinal hZF 𝕀 hLeft hi hv)
    (fun hi hj hij hu hv => ordinalAddition_isIncreasingOnOrdinals hZF 𝕀 hLeft _ _ hi hj hij _ _ hu hv)
    hFirst hSecond hFirstSum hSecondSum

/-- 左初段的每个成员都小于任意加法尾段值。 -/
theoremₛ ordinalAddition_left_member_mem_value
    .. (hZF)
    {𝒞} (𝕀)
    {left index value member} (hLeft) (hIndex : ℳ.IsOrdinal index) (hMember : ℳ.mem member left)
    (hValue : ℳ.IsOrdinalAddition 𝕀 value left index) :
    ℳ.mem member value := by
  have hValueOrdinal := ordinalAddition_isOrdinal hZF 𝕀 hLeft hIndex hValue
  rcases ordinalAddition_left_eq_or_mem hZF 𝕀 hIndex hValue with hEqual | hLeftValue
  · simpa [hEqual] using hMember
  · balance [hValueOrdinal.transitive]

/-- 加法尾段值不可能严格小于左初段中的成员。 -/
theoremₛ ordinalAddition_value_not_mem_left_member
    .. (hZF) (𝕀) (hLeft hIndex hMember hValue) :
    ¬ ℳ.mem value member := by
  intro hValueMember
  have hMemberOrdinal := hLeft.mem hMember
  have hValueOrdinal := ordinalAddition_isOrdinal hZF 𝕀 hLeft hIndex hValue
  balance [hValueOrdinal.wellOrder.linear.irrefl, hValueOrdinal.transitive,
    ordinalAddition_left_member_mem_value]

/-- 固定左参数后，加法值之间的严格次序正好反映右参数次序。 -/
theoremₛ ordinalAddition_values_mem_iff
    .. (hZF)
    {𝒞} (𝕀)
    {left firstIndex secondIndex firstValue secondValue} (hLeft) (hFirstIndex : ℳ.IsOrdinal firstIndex)
    (hSecondIndex : ℳ.IsOrdinal secondIndex)
    (hFirstValue : ℳ.IsOrdinalAddition 𝕀 firstValue left firstIndex)
    (hSecondValue : ℳ.IsOrdinalAddition 𝕀 secondValue left secondIndex) :
    ℳ.mem firstValue secondValue ↔
      ℳ.mem firstIndex secondIndex :=
  values_mem_iff_of_strictlyIncreasingOnOrdinals hZF (fun i s => ℳ.IsOrdinalAddition 𝕀 s left i)
    (fun hi hv => ordinalAddition_isOrdinal hZF 𝕀 hLeft hi hv)
    (fun hi hj hij hu hv => ordinalAddition_isIncreasingOnOrdinals hZF 𝕀 hLeft _ _ hi hj hij _ _ hu hv)
    (fun hi ha hb => let ⟨_, _, hU⟩ := ordinalAddition_existsUnique hZF 𝕀 left hi; (hU _ ha).trans (hU _ hb).symm)
    hFirstIndex hSecondIndex hFirstValue hSecondValue

/-- 底数大于一时，固定底数的序数幂可在指数处消去。 -/
theoremₛ ordinalExponentiation_exponent_injective
    .. (hZF)
    {𝒞} (𝕀)
    {power base one first second} (hBase : ℳ.IsOrdinal base) (hOne : ℳ.IsOrdinalOne one) (hOneBase : ℳ.mem one base)
    (hFirst hSecond)
    (hFirstPower : ℳ.IsOrdinalExponentiation 𝕀 power base first)
    (hSecondPower : ℳ.IsOrdinalExponentiation 𝕀 power base second) :
    first = second :=
  injective_of_strictlyIncreasingOnOrdinals hZF (fun i p => ℳ.IsOrdinalExponentiation 𝕀 p base i)
    (fun hi hv => ordinalExponentiation_isOrdinal hZF 𝕀 hBase hi hv)
    (fun hi hj hij hu hv => ordinalExponentiation_isIncreasingOnOrdinals hZF 𝕀 hBase hOne hOneBase _ _ hi hj hij _ _ hu hv)
    hFirst hSecond hFirstPower hSecondPower

/-- 底数大于一时，幂值之间的严格次序恰好反映指数次序。 -/
theoremₛ ordinalExponentiation_values_mem_iff
    .. (hZF)
    {𝒞} (𝕀)
    {base one first second firstPower secondPower} (hBase hOne hOneBase hFirst hSecond)
    (hFirstPower : ℳ.IsOrdinalExponentiation 𝕀 firstPower base first)
    (hSecondPower : ℳ.IsOrdinalExponentiation 𝕀 secondPower base second) :
    ℳ.mem firstPower secondPower ↔ ℳ.mem first second :=
  values_mem_iff_of_strictlyIncreasingOnOrdinals hZF (fun i p => ℳ.IsOrdinalExponentiation 𝕀 p base i)
    (fun hi hv => ordinalExponentiation_isOrdinal hZF 𝕀 hBase hi hv)
    (fun hi hj hij hu hv => ordinalExponentiation_isIncreasingOnOrdinals hZF 𝕀 hBase hOne hOneBase _ _ hi hj hij _ _ hu hv)
    (fun hi ha hb => let ⟨_, _, hU⟩ := ordinalExponentiation_existsUnique hZF 𝕀 hBase hi; (hU _ ha).trans (hU _ hb).symm)
    hFirst hSecond hFirstPower hSecondPower

/--
若 `left < right`，则存在唯一的右余项 `remainder` 使
`left + remainder = right`。
-/
theoremₛ ordinalAddition_existsUnique_rightRemainder
    .. (hZF)
    {𝒞} (𝕀)
    {left right} (hLeft hRight) (hLeftRight : ℳ.mem left right) :
    ∃ remainder,
      ℳ.IsOrdinalAddition 𝕀 right left remainder ∧
        ∀ other,
          ℳ.IsOrdinalAddition 𝕀 right left other →
            other = remainder := by
  letₛ rightSuccessor := ⟪succₛ(right)⟫ with hRightSuccessor
  have hRightSuccessorOrdinal : ℳ.IsOrdinal rightSuccessor := by
    balance [KP.successor_isOrdinal, ZF.modelsKP]
  letₛ candidates := ⟪candidate ∈ rightSuccessor |
    ∃ sum, ordAdd(sum, left, candidate) ∧ (right = sum ∨ right ∈ sum)⟫ using 𝕀 with hCandidatesSemantic
  have hCandidatesSubset : ℳ.MemberSubset candidates rightSuccessor :=
    fun candidate hCandidate => ((hCandidatesSemantic candidate).mp hCandidate).1
  have hCandidatesNonempty : ∃ candidate, ℳ.mem candidate candidates := by
    obtain_dep ⟨sum, hSum, _⟩ := ordinalAddition_existsUnique hZF 𝕀 left hRight
    have hRightLeSum := ordinalAddition_right_eq_or_mem hZF 𝕀 hLeft hRight hSum
    exact ⟨right, (hCandidatesSemantic right).mpr
      ⟨(hRightSuccessor right).mpr (Or.inr fun _ => Iff.rfl), sum, hSum, hRightLeSum⟩⟩
  obtain_dep ⟨remainder, hRemainderCandidate, hLeast⟩ :=
    hRightSuccessorOrdinal.least_eq_l hZF.1 hCandidatesSubset hCandidatesNonempty
  have hRemainderData := (hCandidatesSemantic remainder).mp hRemainderCandidate
  rcases hRemainderData.2 with ⟨sum, hSum, hRightSum | hRightSum⟩
  · subst sum
    refine ⟨remainder, hSum, fun other hOther => ?_⟩
    balance [ordinalAddition_right_injective, Structure.IsOrdinalAddition.right_isOrdinal]
  · rcases (ordinalAddition_mem_iff hZF 𝕀 (Structure.IsOrdinalAddition.right_isOrdinal hSum) hSum).mp hRightSum with
      hRightLeft | ⟨earlier, hEarlier, hEarlierSum⟩
    · have hSelf := hRight.transitive left hLeftRight right hRightLeft
      exact False.elim <| hRight.wellOrder.linear.irrefl right hSelf hSelf
    · have hEarlierCandidate : ℳ.mem earlier candidates := (hCandidatesSemantic earlier).mpr
        ⟨by balance [hRightSuccessorOrdinal.transitive, hRemainderData.1], right, hEarlierSum, Or.inl rfl⟩
      exact False.elim <| not_mem_of_least_eq hRightSuccessorOrdinal hRemainderData.1
        ((hCandidatesSemantic earlier).mp hEarlierCandidate).1 hEarlier (hLeast earlier hEarlierCandidate)

/--
`left · right` 的成员恰位于某个 `index ∈ right` 块中，并且是
`left · index + remainder`，其中 `remainder ∈ left`。
-/
theoremₛ ordinalMultiplication_mem_iff
    .. (hZF)
    {𝒞} (𝕀)
    {product left right value} (hLeft hRight) (hProduct : ℳ.IsOrdinalMultiplication 𝕀 product left right) :
    ℳ.mem value product ↔
      ∃ index, ℳ.mem index right ∧
        ∃ block, ℳ.IsOrdinalMultiplication 𝕀 block left index ∧
          ∃ remainder, ℳ.mem remainder left ∧
            ℳ.IsOrdinalAddition 𝕀 value block remainder := by
  let property : ℳ.Domain → Prop := fun current =>
    ∀ currentProduct, ℳ.IsOrdinalMultiplication 𝕀 currentProduct left current → ∀ member,
      ℳ.mem member currentProduct ↔
        ∃ index, ℳ.mem index current ∧
          ∃ block, ℳ.IsOrdinalMultiplication 𝕀 block left index ∧
            ∃ remainder, ℳ.mem remainder left ∧ ℳ.IsOrdinalAddition 𝕀 member block remainder
  have hProperty : property right := by
    apply hRight.induction property
    · letₛ D := ⟪x ∈ right | ¬ ∀ p, ordMul(p, left, x) → ∀ v, v ∈ p ↔
        ∃ i ∈ x, ∃ b, ordMul(b, left, i) ∧ ∃ r ∈ left, ordAdd(v, b, r)⟫ using 𝕀
      exact ⟨D, hD⟩
    · intro current hCurrent hPrevious currentProduct hCurrentProduct member
      rcases hCurrent.classify hZF.1 with hEmpty | hSuccessor | hLimit
      · have hCurrentProductEmpty := (ordinalMultiplication_zero_iff hZF 𝕀 hLeft hEmpty).mp hCurrentProduct
        refine ⟨fun hM => False.elim (hCurrentProductEmpty member hM), ?_⟩
        rintro ⟨index, hIndex, _⟩
        exact False.elim (hEmpty index hIndex)
      · obtain_dep ⟨predecessor, hPredecessorOrdinal, hSuccessor⟩ := hSuccessor
        obtain_dep ⟨previousProduct, hPreviousProduct, hCurrentAddition⟩ :=
          (ordinalMultiplication_successor_iff hZF 𝕀 hLeft hPredecessorOrdinal hSuccessor).mp hCurrentProduct
        have hPredecessorMem : ℳ.mem predecessor current := (hSuccessor predecessor).mpr (Or.inr fun _ => Iff.rfl)
        have hPreviousMembership := hPrevious predecessor hPredecessorMem previousProduct hPreviousProduct
        have hCurrentMembership :
            ℳ.mem member currentProduct ↔
              ℳ.mem member previousProduct ∨
                ∃ remainder, ℳ.mem remainder left ∧ ℳ.IsOrdinalAddition 𝕀 member previousProduct remainder :=
          ordinalAddition_mem_iff hZF 𝕀 (value := member) hLeft hCurrentAddition
        constructor
        · intro hMember
          rcases hCurrentMembership.mp hMember with hMemberPrevious | ⟨remainder, hRemainder, hRemainderValue⟩
          · obtain_dep ⟨index, hIndex, block, hBlock, remainder, hRemainder, hValue⟩ :=
              (hPreviousMembership member).mp hMemberPrevious
            exact_pack ⟨index, (hSuccessor index).mpr (Or.inl hIndex), block, hBlock, remainder, hRemainder, hValue⟩
          · exact_pack ⟨predecessor, hPredecessorMem, previousProduct, hPreviousProduct,
              remainder, hRemainder, hRemainderValue⟩
        · rintro ⟨index, hIndex, block, hBlock, remainder, hRemainder, hValue⟩
          rcases (hSuccessor index).mp hIndex with hIndexPredecessor | hSame
          · exact hCurrentMembership.mpr <| Or.inl <|
              (hPreviousMembership member).mpr ⟨index, hIndexPredecessor, block, hBlock, remainder, hRemainder, hValue⟩
          · have hIndexEq := hZF.1.eq_of_same_members index predecessor hSame
            subst index
            obtain_dep ⟨_, _, hUnique⟩ := ordinalMultiplication_existsUnique hZF 𝕀 left hPredecessorOrdinal
            have hBlockEq : block = previousProduct := (hUnique block hBlock).trans (hUnique previousProduct hPreviousProduct).symm
            subst block
            exact hCurrentMembership.mpr <| Or.inr ⟨remainder, hRemainder, hValue⟩
      · obtain_dep ⟨range, hRange, hUnion⟩ := (ordinalMultiplication_limit_iff hZF 𝕀 hLeft hLimit).mp hCurrentProduct
        constructor
        · intro hMember
          obtain_dep ⟨rangeValue, hRangeValue, hMemberRange⟩ := (hUnion member).mp hMember
          obtain_dep ⟨index, hIndex, hIndexValue⟩ := (hRange rangeValue).mp hRangeValue
          obtain_dep ⟨earlier, hEarlierIndex, block, hBlock, remainder, hRemainder, hValue⟩ :=
            (hPrevious index hIndex rangeValue hIndexValue member).mp hMemberRange
          exact_pack ⟨earlier, by balance [hLimit.1.transitive], block, hBlock, remainder, hRemainder, hValue⟩
        · rintro ⟨index, hIndex, block, hBlock, remainder, hRemainder, hValue⟩
          obtain_dep ⟨larger, hLarger, hIndexLarger⟩ := hLimit.2.2 index hIndex
          obtain_dep ⟨rangeValue, hRangeValue, _⟩ := ordinalMultiplication_existsUnique hZF 𝕀 left (hLimit.1.mem hLarger)
          have hMemberRange := (hPrevious larger hLarger rangeValue hRangeValue member).mpr
            ⟨index, hIndexLarger, block, hBlock, remainder, hRemainder, hValue⟩
          exact (hUnion member).mpr ⟨rangeValue, (hRange rangeValue).mpr ⟨larger, hLarger, hRangeValue⟩, hMemberRange⟩
  balance [hProperty product]

/-- 序数上的“等于或隶属”关系具有传递性。 -/
theoremₛ eqOrMem_trans
    .. {left middle right} (hRight) (hLeftMiddle : left = middle ∨ ℳ.mem left middle)
    (hMiddleRight : middle = right ∨ ℳ.mem middle right) :
    left = right ∨ ℳ.mem left right := by
  rcases hLeftMiddle with hLeftMiddle | hLeftMiddle
  · exact hLeftMiddle ▸ hMiddleRight
  · rcases hMiddleRight with hMiddleRight | hMiddleRight
    · exact Or.inr (hMiddleRight ▸ hLeftMiddle)
    · exact Or.inr <| hRight.transitive middle hMiddleRight left hLeftMiddle

/-- 较早乘法块中的每个值都严格小于较晚块中的每个值。 -/
theoremₛ ordinalMultiplication_block_lt_of_index_mem
    .. (hZF)
    {𝒞} (𝕀)
    {left smallerIndex largerIndex smallerBlock largerBlock smallerRemainder largerRemainder smallerValue largerValue}
    (hLeft) (hLeftNonempty : ∃ member, ℳ.mem member left)
    (hSmallerIndex : ℳ.IsOrdinal smallerIndex) (hLargerIndex : ℳ.IsOrdinal largerIndex)
    (hIndexOrder : ℳ.mem smallerIndex largerIndex)
    (hSmallerBlock : ℳ.IsOrdinalMultiplication 𝕀 smallerBlock left smallerIndex)
    (hLargerBlock : ℳ.IsOrdinalMultiplication 𝕀 largerBlock left largerIndex)
    (hSmallerRemainder : ℳ.mem smallerRemainder left) (hLargerRemainder : ℳ.mem largerRemainder left)
    (hSmallerValue : ℳ.IsOrdinalAddition 𝕀 smallerValue smallerBlock smallerRemainder)
    (hLargerValue : ℳ.IsOrdinalAddition 𝕀 largerValue largerBlock largerRemainder) :
    ℳ.mem smallerValue largerValue := by
  letₛ smallerSuccessor := ⟪succₛ(smallerIndex)⟫ with hSmallerSuccessor
  have hSmallerSuccessorOrdinal : ℳ.IsOrdinal smallerSuccessor := by
    balance [KP.successor_isOrdinal, ZF.modelsKP]
  obtain_dep ⟨successorProduct, hSuccessorProduct, _⟩ :=
    ordinalMultiplication_existsUnique hZF 𝕀 left hSmallerSuccessorOrdinal
  have hSmallerIndexSuccessor : ℳ.mem smallerIndex smallerSuccessor :=
    (hSmallerSuccessor smallerIndex).mpr (Or.inr fun _ => Iff.rfl)
  have hSmallerValueSuccessorProduct : ℳ.mem smallerValue successorProduct :=
    (ordinalMultiplication_mem_iff hZF 𝕀 hLeft hSmallerSuccessorOrdinal hSuccessorProduct).mpr
      ⟨smallerIndex, hSmallerIndexSuccessor, smallerBlock, hSmallerBlock, smallerRemainder, hSmallerRemainder, hSmallerValue⟩
  have hSuccessorSubset : ℳ.MemberSubset smallerSuccessor largerIndex := by
    intro member hMember
    rcases (hSmallerSuccessor member).mp hMember with hMemberSmaller | hSame
    · balance [hLargerIndex.transitive]
    · have hMemberEq := hZF.1.eq_of_same_members member smallerIndex hSame
      simpa [hMemberEq] using hIndexOrder
  have hSuccessorLeLarger : smallerSuccessor = largerIndex ∨ ℳ.mem smallerSuccessor largerIndex := by
    by_cases hSame : ℳ.SameMembers smallerSuccessor largerIndex
    · exact Or.inl <| hZF.1.eq_of_same_members _ _ hSame
    · exact Or.inr <| Structure.IsOrdinal.mem_of_properSubset hZF.1 hSmallerSuccessorOrdinal hLargerIndex
        ⟨hSuccessorSubset, hSame⟩ (KP.difference_exists_d (ZF.modelsKP hZF) smallerSuccessor largerIndex)
  have hLargerBlockOrdinal := ordinalMultiplication_isOrdinal hZF 𝕀 hLeft hLargerIndex hLargerBlock
  have hSuccessorProductLeBlock : successorProduct = largerBlock ∨ ℳ.mem successorProduct largerBlock := by
    rcases hSuccessorLeLarger with hEqual | hMember
    · subst largerIndex
      obtain_dep ⟨_, _, hUnique⟩ := ordinalMultiplication_existsUnique hZF 𝕀 left hSmallerSuccessorOrdinal
      exact Or.inl <| (hUnique successorProduct hSuccessorProduct).trans (hUnique largerBlock hLargerBlock).symm
    · exact Or.inr <| ordinalMultiplication_isIncreasingOnOrdinals hZF 𝕀 hLeft hLeftNonempty
        smallerSuccessor largerIndex hSmallerSuccessorOrdinal hLargerIndex hMember
        successorProduct largerBlock hSuccessorProduct hLargerBlock
  have hLargerRemainderOrdinal : ℳ.IsOrdinal largerRemainder := by balance [hLeft.mem]
  have hBlockLeValue := ordinalAddition_left_eq_or_mem hZF 𝕀 hLargerRemainderOrdinal hLargerValue
  have hLargerValueOrdinal := ordinalAddition_isOrdinal hZF 𝕀 hLargerBlockOrdinal hLargerRemainderOrdinal hLargerValue
  rcases eqOrMem_trans hLargerValueOrdinal hSuccessorProductLeBlock hBlockLeValue with hEqual | hMember
  · simpa [hEqual] using hSmallerValueSuccessorProduct
  · balance [hLargerValueOrdinal.transitive]

/-- 乘法分块值的次序正好是块指标优先、余项次之的右字典序。 -/
theoremₛ ordinalMultiplication_block_values_mem_iff
    .. (hZF)
    {𝒞} (𝕀)
    {left firstIndex secondIndex firstBlock secondBlock firstRemainder secondRemainder firstValue secondValue}
    (hLeft hLeftNonempty hFirstIndex hSecondIndex)
    (hFirstBlock : ℳ.IsOrdinalMultiplication 𝕀 firstBlock left firstIndex)
    (hSecondBlock : ℳ.IsOrdinalMultiplication 𝕀 secondBlock left secondIndex)
    (hFirstRemainder : ℳ.mem firstRemainder left) (hSecondRemainder : ℳ.mem secondRemainder left)
    (hFirstValue : ℳ.IsOrdinalAddition 𝕀 firstValue firstBlock firstRemainder)
    (hSecondValue : ℳ.IsOrdinalAddition 𝕀 secondValue secondBlock secondRemainder) :
    ℳ.mem firstValue secondValue ↔
      ℳ.mem firstIndex secondIndex ∨ (firstIndex = secondIndex ∧
          ℳ.mem firstRemainder secondRemainder) := by
  constructor
  · intro hValueOrder
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) hFirstIndex hSecondIndex with
      hIndexEq | hIndexOrder | hReverse
    · subst secondIndex
      obtain_dep ⟨_, _, hUnique⟩ := ordinalMultiplication_existsUnique hZF 𝕀 left hFirstIndex
      have hBlockEq : firstBlock = secondBlock := by
        balance [Eq.trans, hUnique, (hUnique secondBlock hSecondBlock).symm]
      subst secondBlock
      exact Or.inr ⟨rfl, (ordinalAddition_values_mem_iff hZF 𝕀
        (ordinalMultiplication_isOrdinal hZF 𝕀 hLeft hFirstIndex hFirstBlock)
        (hLeft.mem hFirstRemainder) (hLeft.mem hSecondRemainder) hFirstValue hSecondValue).mp hValueOrder⟩
    · exact Or.inl hIndexOrder
    · have hReverseValue := ordinalMultiplication_block_lt_of_index_mem hZF 𝕀 hLeft hLeftNonempty
        hSecondIndex hFirstIndex hReverse hSecondBlock hFirstBlock
        hSecondRemainder hFirstRemainder hSecondValue hFirstValue
      have hSecondValueOrdinal := ordinalAddition_isOrdinal hZF 𝕀
        (ordinalMultiplication_isOrdinal hZF 𝕀 hLeft hSecondIndex hSecondBlock)
        (hLeft.mem hSecondRemainder) hSecondValue
      have hSelf := hSecondValueOrdinal.transitive firstValue hValueOrder secondValue hReverseValue
      exact False.elim <| hSecondValueOrdinal.wellOrder.linear.irrefl secondValue hSelf hSelf
  · rintro (hIndexOrder | ⟨hIndexEq, hRemainderOrder⟩)
    · balance [ordinalMultiplication_block_lt_of_index_mem]
    · subst secondIndex
      obtain_dep ⟨_, _, hUnique⟩ := ordinalMultiplication_existsUnique hZF 𝕀 left hFirstIndex
      have hBlockEq : firstBlock = secondBlock := by
        balance [Eq.trans, hUnique, (hUnique secondBlock hSecondBlock).symm]
      subst secondBlock
      exact (ordinalAddition_values_mem_iff hZF 𝕀
        (ordinalMultiplication_isOrdinal hZF 𝕀 hLeft hFirstIndex hFirstBlock)
        (hLeft.mem hFirstRemainder) (hLeft.mem hSecondRemainder) hFirstValue hSecondValue).mpr hRemainderOrder

/-- 乘法分块表示的块指标与块内余项都是唯一的。 -/
theoremₛ ordinalMultiplication_block_coordinates_unique
    .. (hZF)
    {𝒞} (𝕀)
    {left firstIndex secondIndex firstBlock secondBlock firstRemainder secondRemainder value}
    (hLeft hLeftNonempty hFirstIndex hSecondIndex hFirstBlock hSecondBlock) (hFirstRemainder hSecondRemainder)
    (hFirstValue : ℳ.IsOrdinalAddition 𝕀 value firstBlock firstRemainder)
    (hSecondValue : ℳ.IsOrdinalAddition 𝕀 value secondBlock secondRemainder) :
    firstIndex = secondIndex ∧ firstRemainder = secondRemainder := by
  have hValueOrd := ordinalAddition_isOrdinal hZF 𝕀
    (ordinalMultiplication_isOrdinal hZF 𝕀 hLeft hFirstIndex hFirstBlock)
    (hLeft.mem hFirstRemainder) hFirstValue
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) hFirstIndex hSecondIndex with
    hIndexEq | hFirstSecond | hSecondFirst
  · subst secondIndex
    obtain_dep ⟨_, _, hUnique⟩ := ordinalMultiplication_existsUnique hZF 𝕀 left hFirstIndex
    have hBlockEq : firstBlock = secondBlock := by
      balance [Eq.trans, hUnique, (hUnique secondBlock hSecondBlock).symm]
    subst secondBlock
    exact ⟨rfl, by balance [ordinalAddition_right_injective, ordinalMultiplication_isOrdinal, hLeft.mem]⟩
  · have hSelf := ordinalMultiplication_block_lt_of_index_mem hZF 𝕀 hLeft hLeftNonempty
      hFirstIndex hSecondIndex hFirstSecond hFirstBlock hSecondBlock
      hFirstRemainder hSecondRemainder hFirstValue hSecondValue
    exact False.elim <| hValueOrd.wellOrder.linear.irrefl value hSelf hSelf
  · have hSelf := ordinalMultiplication_block_lt_of_index_mem hZF 𝕀 hLeft hLeftNonempty
      hSecondIndex hFirstIndex hSecondFirst hSecondBlock hFirstBlock
      hSecondRemainder hFirstRemainder hSecondValue hFirstValue
    exact False.elim <| hValueOrd.wellOrder.linear.irrefl value hSelf hSelf

/--
非零序数除数给出唯一的商余对：
`dividend = divisor · quotient + remainder` 且 `remainder < divisor`。
-/
theoremₛ ordinalDivision_existsUnique_pair
    .. (hZF)
    {𝒞} (𝕀)
    {dividend divisor} (hDividend : ℳ.IsOrdinal dividend) (hDivisor : ℳ.IsOrdinal divisor)
    (hDivisorNonempty : ∃ member, ℳ.mem member divisor) :
    ∃ quotient remainder,
      ℳ.IsOrdinalDivision 𝕀 dividend divisor quotient remainder ∧
        ∀ otherQuotient otherRemainder,
          ℳ.IsOrdinalDivision 𝕀 dividend divisor otherQuotient otherRemainder →
            otherQuotient = quotient ∧ otherRemainder = remainder := by
  letₛ dividendSuccessor := ⟪succₛ(dividend)⟫ with hDividendSuccessor
  have hDividendSuccessorOrdinal : ℳ.IsOrdinal dividendSuccessor := by
    balance [KP.successor_isOrdinal, ZF.modelsKP]
  letₛ candidates := ⟪candidate ∈ dividendSuccessor |
    ∃ successor, Definitional.Project.Formula.satisfies_isSuccessor_iff(successor, candidate) ∧
      ∃ product, ordMul(product, divisor, successor) ∧ dividend ∈ product⟫ using 𝕀 with hCandidatesSemantic
  have hCandidatesSubset : ℳ.MemberSubset candidates dividendSuccessor :=
    fun candidate hCandidate => ((hCandidatesSemantic candidate).mp hCandidate).1
  have hCandidatesNonempty : ∃ candidate, ℳ.mem candidate candidates := by
    obtain_dep ⟨dividendBlock, hDividendBlock, _⟩ := ordinalMultiplication_existsUnique hZF 𝕀 divisor hDividend
    obtain_dep ⟨successorProduct, hSuccessorProduct, _⟩ :=
      ordinalMultiplication_existsUnique hZF 𝕀 divisor hDividendSuccessorOrdinal
    have hDividendBlockSuccessor := ordinalMultiplication_isIncreasingOnOrdinals hZF 𝕀 hDivisor hDivisorNonempty
      dividend dividendSuccessor hDividend hDividendSuccessorOrdinal
      ((hDividendSuccessor dividend).mpr (Or.inr fun _ => Iff.rfl))
      dividendBlock successorProduct hDividendBlock hSuccessorProduct
    have hDividendLeBlock := ordinalMultiplication_right_eq_or_mem hZF 𝕀 hDivisor hDivisorNonempty hDividend hDividendBlock
    have hDividendProduct : ℳ.mem dividend successorProduct := by
      rcases hDividendLeBlock with hEqual | hMember
      · simpa [hEqual] using hDividendBlockSuccessor
      · have hSuccessorProductOrdinal := ordinalMultiplication_isOrdinal hZF 𝕀
          hDivisor hDividendSuccessorOrdinal hSuccessorProduct
        balance [hSuccessorProductOrdinal.transitive]
    exact ⟨dividend, (hCandidatesSemantic dividend).mpr
      ⟨(hDividendSuccessor dividend).mpr (Or.inr fun _ => Iff.rfl),
        dividendSuccessor, hDividendSuccessor, successorProduct, hSuccessorProduct, hDividendProduct⟩⟩
  obtain_dep ⟨quotient, hQuotientCandidate, hLeast⟩ :=
    hDividendSuccessorOrdinal.least_eq_l hZF.1 hCandidatesSubset hCandidatesNonempty
  have hQuotientData := (hCandidatesSemantic quotient).mp hQuotientCandidate
  obtain_dep ⟨quotientSuccessor, hQuotientSuccessor, quotientSuccessorProduct,
    hQuotientSuccessorProduct, hDividendProduct⟩ := hQuotientData.2
  have hQuotientSuccessorOrdinal : ℳ.IsOrdinal quotientSuccessor := by
    balance [Structure.IsOrdinalMultiplication.right_isOrdinal]
  obtain_dep ⟨index, hIndexSuccessor, block, hBlock, remainder, hRemainder, hDividendDecomposition⟩ :=
    (ordinalMultiplication_mem_iff hZF 𝕀 hDivisor hQuotientSuccessorOrdinal hQuotientSuccessorProduct).mp hDividendProduct
  have hIndexEq : index = quotient := by
    rcases (hQuotientSuccessor index).mp hIndexSuccessor with hIndexQuotient | hSame
    · letₛ indexSuccessor := ⟪succₛ(index)⟫ with hIndexSuccessorRelation
      have hIndexOrdinal := Structure.IsOrdinalMultiplication.right_isOrdinal hBlock
      have hIndexSuccessorOrdinal : ℳ.IsOrdinal indexSuccessor := by
        balance [KP.successor_isOrdinal, ZF.modelsKP]
      obtain_dep ⟨indexSuccessorProduct, hIndexSuccessorProduct, _⟩ :=
        ordinalMultiplication_existsUnique hZF 𝕀 divisor hIndexSuccessorOrdinal
      have hDividendIndexSuccessor : ℳ.mem dividend indexSuccessorProduct :=
        (ordinalMultiplication_mem_iff hZF 𝕀 hDivisor hIndexSuccessorOrdinal hIndexSuccessorProduct).mpr
          ⟨index, (hIndexSuccessorRelation index).mpr (Or.inr fun _ => Iff.rfl),
            block, hBlock, remainder, hRemainder, hDividendDecomposition⟩
      have hIndexCandidate : ℳ.mem index candidates := (hCandidatesSemantic index).mpr
        ⟨by balance [hDividendSuccessorOrdinal.transitive, hQuotientData.1],
          indexSuccessor, hIndexSuccessorRelation, indexSuccessorProduct, hIndexSuccessorProduct, hDividendIndexSuccessor⟩
      exact False.elim <| not_mem_of_least_eq hDividendSuccessorOrdinal hQuotientData.1
        ((hCandidatesSemantic index).mp hIndexCandidate).1 hIndexQuotient (hLeast index hIndexCandidate)
    · exact hZF.1.eq_of_same_members index quotient hSame
  subst index
  have hQuotientOrdinal := Structure.IsOrdinalMultiplication.right_isOrdinal hBlock
  refine_pack ⟨quotient, remainder, ⟨hQuotientOrdinal, hRemainder, block, hBlock, hDividendDecomposition⟩, ?_⟩
  intro otherQuotient otherRemainder hOther
  obtain_dep ⟨hOtherQuotient, hOtherRemainder, otherBlock, hOtherBlock, otherDecomposition⟩ := hOther
  exact ordinalMultiplication_block_coordinates_unique hZF 𝕀 hDivisor hDivisorNonempty
    hOtherQuotient hQuotientOrdinal hOtherBlock hBlock hOtherRemainder hRemainder
    otherDecomposition hDividendDecomposition

/-- 非零序数除数给出文献形式的唯一商和唯一余项。 -/
theoremₛ ordinalDivision_existsUnique
    .. (hZF)
    {𝒞} (𝕀)
    {dividend divisor} (hDividend hDivisor hDivisorNonempty) :
    ∃ quotient, (∃ remainder,
        ℳ.IsOrdinalDivision 𝕀
            dividend divisor quotient remainder ∧
          ∀ otherRemainder,
            ℳ.IsOrdinalDivision 𝕀
                dividend divisor quotient otherRemainder →
              otherRemainder = remainder) ∧
      ∀ otherQuotient, (∃ otherRemainder,
          ℳ.IsOrdinalDivision 𝕀
            dividend divisor otherQuotient otherRemainder) →
          otherQuotient = quotient := by
  obtain_dep ⟨quotient, remainder, hDivision, hUnique⟩ :=
    ordinalDivision_existsUnique_pair hZF 𝕀 hDividend hDivisor hDivisorNonempty
  refine ⟨quotient, ⟨remainder, hDivision, fun _ hOther => (hUnique _ _ hOther).2⟩, ?_⟩
  rintro otherQuotient ⟨otherRemainder, hOther⟩
  exact (hUnique otherQuotient otherRemainder hOther).1

end ZF
end SetTheory
end YesMetaZFC
