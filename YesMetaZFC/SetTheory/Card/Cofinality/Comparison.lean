import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.Tactic.ObtainDep
/-!
# 共尾度比较
本层用序数良序给模型内部满射选择最小原像，并构造非递减共尾序列的首次越过函数。
这些选择函数把共尾子集的序型比较提升为基数比较，最终给出引理 3.7(ii)。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Definitional
namespace Project
namespace UnarySchema
/-- 从序数源集中筛出固定函数值的全部原像。 -/
noncomputable def functionPreimageMember (𝒞 : OrderedPairConvention) : UnarySchema 2 where
  code := closedₛ Formula.orderedPairMem 𝒞
    Term.newest (.bound 1) (.bound 2)
/-- 从序列长度中筛出其值严格超过固定序数的全部索引。 -/
noncomputable def sequenceIndexAboveMember (𝒞 : OrderedPairConvention) : UnarySchema 2 where
  code := closedₛ .existsE <| .conj (Formula.orderedPairMem 𝒞 (.bound 1) (.bound 0) (.bound 3)) (.mem (.bound 2) (.bound 0))
end UnarySchema
namespace BinarySchema
/-- 以序数良序选择固定函数值的最小原像。 -/
noncomputable def leastPreimageValue (𝒞 : OrderedPairConvention) : BinarySchema 2 where
  code := closedₛ .conj (.mem (.bound 0) (.bound 2)) <| .conj (Formula.orderedPairMem 𝒞 (.bound 0) (.bound 1) (.bound 3)) <|
    Formula.forallMem (.bound 0) <| .neg <|
      Formula.orderedPairMem 𝒞
        Term.newest (.bound 2) (.bound 4)
/-- 选择共尾序列中首个严格超过输入序数的索引。 -/
noncomputable def firstIndexAboveValue (𝒞 : OrderedPairConvention) : BinarySchema 2 where
  code := closedₛ .conj (.mem (.bound 0) (.bound 2)) <| .conj (.existsE <| .conj (Formula.orderedPairMem 𝒞 (.bound 1) (.bound 0) (.bound 4))
      (.mem (.bound 2) (.bound 0))) <|
    Formula.forallMem (.bound 0) <| .neg <| .existsE <| .conj (Formula.orderedPairMem 𝒞 (.bound 1) (.bound 0) (.bound 5)) (.mem (.bound 3) (.bound 0))
end BinarySchema
namespace Formula
/-- 函数原像成员模式的纸面语义。 -/
theoremₛ satisfies_functionPreimageMember_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (env : Env ℳ 2) (index : ℳ.Domain) :
    (UnarySchema.functionPreimageMember 𝒞).denote env index ↔
      ℳ.PairMember 𝕀 index (env.bound 0) (env.bound 1) := by
  simp only [schema_read, UnarySchema.functionPreimageMember,
    satisfies_orderedPairMem_iff 𝕀]
  rfl
/-- 序列越过索引模式的纸面语义。 -/
theoremₛ satisfies_sequenceIndexAboveMember_iff
    .. (𝕀 env index) :
    (UnarySchema.sequenceIndexAboveMember 𝒞).denote env index ↔
      ∃ value,
        ℳ.PairMember 𝕀 index value (env.bound 1) ∧
          ℳ.mem (env.bound 0) value := by
  simp only [schema_read, UnarySchema.sequenceIndexAboveMember,
    satisfies_exists_iff, satisfies_conj_iff,
    satisfies_orderedPairMem_iff 𝕀, satisfies_mem_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push]
  rfl
/-- 最小原像值模式的纸面语义。 -/
theoremₛ denote_leastPreimageValue_iff
    .. (𝕀 env) (input output : ℳ.Domain) :
    (BinarySchema.leastPreimageValue 𝒞).denote
        env input output ↔
      ℳ.mem output (env.bound 0) ∧
        ℳ.PairMember 𝕀 output input (env.bound 1) ∧
          ∀ earlier, ℳ.mem earlier output →
            ¬ ℳ.PairMember 𝕀 earlier input (env.bound 1) := by
  simp only [BinarySchema.leastPreimageValue,
    schema_eval, satisfies_conj_iff,
    satisfies_mem_iff, satisfies_orderedPairMem_iff 𝕀,
    satisfies_forallMem_iff, satisfies_neg_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push]
  rfl
/-- 首次越过值模式的纸面语义。 -/
theoremₛ denote_firstIndexAboveValue_iff
    .. (𝕀 env input output) :
    (BinarySchema.firstIndexAboveValue 𝒞).denote
        env input output ↔
      ℳ.mem output (env.bound 0) ∧ (∃ value,
          ℳ.PairMember 𝕀 output value (env.bound 1) ∧
            ℳ.mem input value) ∧
          ∀ earlier, ℳ.mem earlier output →
            ¬ ∃ value,
              ℳ.PairMember 𝕀 earlier value (env.bound 1) ∧
                ℳ.mem input value := by
  simp only [BinarySchema.firstIndexAboveValue,
    schema_eval, satisfies_conj_iff,
    satisfies_exists_iff, satisfies_mem_iff,
    satisfies_orderedPairMem_iff 𝕀,
    satisfies_forallMem_iff, satisfies_neg_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push, Term.eval_bound_five_push]
  rfl
end Formula
end Project
end Definitional
open Definitional.Project
namespace ZF
/--
若模型内部函数从序数 `source` 满射到 `target`，逐点选择最小原像可得到
从 `target` 到 `source` 的模型内部单射。
-/
theoremₛ exists_rightInverseInjection_of_surjection_from_ordinal
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {function source target : ℳ.Domain} (hSourceOrdinal : ℳ.IsOrdinal source) (hFunction :
      ℳ.IsSetFunctionFromTo 𝕀 function source target) (hSurjective :
      ℳ.IsSetSurjectiveOnto 𝕀 function source target) :
    ∃ inverse,
      ℳ.IsSetInjectionFromTo 𝕀 inverse target source ∧
        ∀ input output, ℳ.PairMember 𝕀 input output inverse → ℳ.PairMember 𝕀 output input function := by
  obtainₛ g, fn, edge := ⟪x ∈ target ↦ i ∈ source |
    i ∈ source ∧ ⟨i, x⟩[_] ∈ function ∧ ∀ j ∈ i, ¬ ⟨j, x⟩[_] ∈ function⟫ using 𝕀
  case total =>
    intro x hx
    obtain ⟨w, hw, wx⟩ := hSurjective x hx
    obtainₛ A, pre := ⟪i ∈ source | ⟨i, x⟩[_] ∈ function⟫
    have sub : ℳ.MemberSubset A source := fun i hi => ((pre i).mp hi).1
    obtain ⟨i, hi, least⟩ := hSourceOrdinal.least_eq_l hZF.1 sub ⟨w, (pre w).mpr ⟨hw, wx⟩⟩
    obtain ⟨si, ix⟩ := (pre i).mp hi
    refine ⟨i, si, ix, ?_⟩
    intro j ji jx
    have sj := hSourceOrdinal.transitive i si j ji
    apply hSourceOrdinal.wellOrder.linear.irrefl i si
    rcases least j ((pre j).mpr ⟨sj, jx⟩) with rfl | ij
    · exact ji
    · exact (hSourceOrdinal.mem si).transitive j ji i ij
  case unique =>
    intro x _ i j h k
    rcases hSourceOrdinal.compare_eq_l hZF.1 h.1 k.1 with e | ij | ji
    · exact e
    · exact (k.2.2 i ij h.2.1).elim
    · exact (h.2.2 j ji k.2.1).elim
  have back x i (h : ℳ.PairMember 𝕀 x i g) := ((edge x i).mp h).2.2.1
  exact ⟨g, ⟨fn, fun x y i h k => hFunction.1.2 i x y (back x i h) (back y i k)⟩, back⟩
end ZF
namespace Structure.IsCofinalNondecreasingOrdinalSequence
/--
非递减共尾序列为目标序数中的每个输入选择首个严格超过它的序列索引。
-/
theoremₛ exists_firstIndexAboveFunction
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {sequence length α : ℳ.Domain} (hCofinal :
      ℳ.IsCofinalNondecreasingOrdinalSequence 𝕀
        sequence length α) :
    ∃ firstIndex,
      ℳ.IsSetFunctionFromTo 𝕀 firstIndex α length ∧
        ∀ input output,
          ℳ.PairMember 𝕀 input output firstIndex ↔
            ℳ.mem input α ∧
              ℳ.mem output length ∧ (∃ value,
                  ℳ.PairMember 𝕀 output value sequence ∧
                    ℳ.mem input value) ∧
                  ∀ earlier, ℳ.mem earlier output →
                    ¬ ∃ value,
                      ℳ.PairMember 𝕀 earlier value sequence ∧
                        ℳ.mem input value := by
  have f := hCofinal.isSetFunctionFromTo
  have ord := hCofinal.isNondecreasing.1.1.1
  obtain ⟨R, range, union⟩ := hCofinal.isLimit.2.2
  obtainₛ F, fn, edge := ⟪x ∈ α ↦ i ∈ length |
    i ∈ length ∧ (∃ v, ⟨i, v⟩[_] ∈ sequence ∧ x ∈ v) ∧
    ∀ j ∈ i, ¬ ∃ v, ⟨j, v⟩[_] ∈ sequence ∧ x ∈ v⟫ using 𝕀
  case total =>
    intro x hx
    obtain ⟨v, hv, xv⟩ := (union x).mp hx
    obtain ⟨w, wv⟩ := (range v).mp hv
    obtainₛ A, above := ⟪i ∈ length | ∃ y, ⟨i, y⟩[_] ∈ sequence ∧ x ∈ y⟫
    have sub : ℳ.MemberSubset A length := fun i hi => ((above i).mp hi).1
    have wa := (above w).mpr ⟨f.input_mem_of_pairMember wv, v, wv, xv⟩
    obtain ⟨i, hi, least⟩ := ord.least_eq_l hZF.1 sub ⟨w, wa⟩
    obtain ⟨li, hit⟩ := (above i).mp hi
    refine ⟨i, li, hit, ?_⟩
    intro j ji h
    apply ord.wellOrder.linear.irrefl i li
    rcases least j ((above j).mpr ⟨ord.transitive i li j ji, h⟩) with rfl | ij
    · exact ji
    · exact (ord.mem li).transitive j ji i ij
  case unique =>
    intro x _ i j h k
    rcases ord.compare_eq_l hZF.1 h.1 k.1 with e | ij | ji
    · exact e
    · exact (k.2.2 i ij h.2.1).elim
    · exact (h.2.2 j ji k.2.1).elim
  exact ⟨F, fn, edge⟩
end Structure.IsCofinalNondecreasingOrdinalSequence
namespace Structure.IsCofinality
/--
若以基数 `source` 为定义域的模型内部函数具有在 `α` 中共尾的精确值域，
则 `cf(α) ≤ source`。
-/
theoremₛ eq_or_mem_of_cofinalFunctionRange
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {κ α function source range : ℳ.Domain} (hCofinality : ℳ.IsCofinality 𝕀 κ α) (hSourceCardinal : ℳ.IsCardinal 𝕀 source) (hFunction :
      ℳ.IsSetFunctionFromTo 𝕀 function source α) (hRange : ℳ.IsRangeOf 𝕀 range function) (hCofinalRange : ℳ.IsCofinalSubset range α) :
    κ = source ∨ ℳ.mem κ source := by
  have hFunctionToRange :
      ℳ.IsSetFunctionFromTo 𝕀 function source range := by
    refine ⟨hFunction.1, hFunction.2.1, ?_⟩
    intro input hInput
    rcases hFunction.2.2 input hInput with
      ⟨output, _, hPair⟩
    exact ⟨output, (hRange output).mpr ⟨input, hPair⟩,
      hPair⟩
  have hSurjective :
      ℳ.IsSetSurjectiveOnto 𝕀 function source range := by
    intro output hOutput
    rcases (hRange output).mp hOutput with
      ⟨input, hPair⟩
    exact ⟨input,
      hFunction.input_mem_of_pairMember hPair,
      hPair⟩
  rcases ZF.exists_rightInverseInjection_of_surjection_from_ordinal
      hZF 𝕀 hSourceCardinal.1 hFunctionToRange hSurjective with
    ⟨rangeToSource, hRangeToSource, _⟩
  rcases ZF.exists_membershipWellOrderType_of_subsetOrdinal
      hZF 𝕀 hCofinalRange.1.1 hCofinalRange.2.1 with
    ⟨relation, orderType, hRelation, hOrder, hOrderType⟩
  have hOrderTypeOrdinal :=
    hOrderType.isOrdinal hZF 𝕀 hOrder
  have hCofinalityOrderType :=
    hCofinalRange.cofinality_le_orderType
      hZF 𝕀 hRelation hOrder hOrderType hCofinality
  rcases (hOrderType.equinumerous hZF 𝕀 hOrder).symm
      hZF 𝕀 with
    ⟨orderTypeToRange, hOrderTypeToRange⟩
  obtainₛ orderTypeToSource, hOrderTypeToSource := ⟪rangeToSource ∘ orderTypeToRange⟫
  rcases hCofinalityOrderType with hSame | hκOrderType
  · subst orderType
    exact hCofinality.isCardinal.eq_or_mem_of_cardinalLessOrEqual
      hZF 𝕀 hSourceCardinal
      ⟨orderTypeToSource, hOrderTypeToSource⟩
  · obtainₛ κToOrderType, hκToOrderType := ⟪κ ↪ orderType⟫ using 𝕀 via (hOrderTypeOrdinal.transitive κ hκOrderType)
    obtainₛ κToSource, hκToSource := ⟪orderTypeToSource ∘ κToOrderType⟫
    exact hCofinality.isCardinal.eq_or_mem_of_cardinalLessOrEqual
      hZF 𝕀 hSourceCardinal
      ⟨κToSource, hκToSource⟩
end Structure.IsCofinality
namespace Structure.IsCofinalNondecreasingOrdinalSequence
/-- 引理 3.7(ii)：非递减共尾 `length`-序列保持共尾度。 -/
theoremₛ cofinality_eq_lengthCofinality
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {sequence length α κ μ : ℳ.Domain} (hCofinal :
      ℳ.IsCofinalNondecreasingOrdinalSequence 𝕀
        sequence length α) (hLengthCofinality : ℳ.IsCofinality 𝕀 κ length) (hTargetCofinality : ℳ.IsCofinality 𝕀 μ α) :
    κ = μ := by
  -- 复合 `cf(length) → length → α`，其值域共尾，得到 `cf(α) ≤ cf(length)`。
  rcases hLengthCofinality.hasCofinalSequence with
    ⟨lengthSequence, hLengthSequence⟩
  rcases hCofinal.exists_composition hZF 𝕀 hLengthSequence with
    ⟨targetComposition, hTargetComposition⟩
  have hTargetCompositionFunction :=
    hTargetComposition.isSetFunctionFromTo
  obtainₛ targetRange, hTargetRange := ⟪ranₛ(targetComposition)⟫
  have hTargetRangeCofinal :=
    hTargetComposition.range_isCofinalSubset hZF.1 hTargetRange
  have hTargetLeLength :=
    hTargetCofinality.eq_or_mem_of_cofinalFunctionRange
      hZF 𝕀 hLengthCofinality.isCardinal
      hTargetCompositionFunction hTargetRange hTargetRangeCofinal
  -- 对 `α` 的共尾序列逐点取首次越过索引，所得值域在 `length` 中共尾。
  rcases hTargetCofinality.hasCofinalSequence with
    ⟨targetSequence, hTargetSequence⟩
  rcases hCofinal.exists_firstIndexAboveFunction hZF 𝕀 with
    ⟨firstIndex, hFirstIndexFunction, hFirstIndexPairs⟩
  obtainₛ indexSequence, hIndexSequenceFunction, hIndexSequencePairs := ⟪firstIndex ∘ targetSequence⟫ via hTargetSequence.isSetFunctionFromTo, hFirstIndexFunction
  obtainₛ indexRange, hIndexRange := ⟪ranₛ(indexSequence)⟫
  have hLengthOrdinal :=
    hLengthSequence.isLimitOrdinal.1
  have hSequenceFunction :=
    hCofinal.isSetFunctionFromTo
  have hIndexRangeCofinal :
      ℳ.IsCofinalSubset indexRange length := by
    refine ⟨hLengthSequence.isLimitOrdinal, ?_, ?_⟩
    · intro index hIndex
      rcases (hIndexRange index).mp hIndex with
        ⟨input, hPair⟩
      balance [hIndexSequenceFunction.output_mem_of_pairMember]
    · intro index
      constructor
      · intro hIndexLength
        rcases hSequenceFunction.2.2 index hIndexLength with
          ⟨indexValue, hIndexValueα, hIndexValuePair⟩
        rcases hTargetSequence.isLimit.2.2 with
          ⟨targetSequenceRange, hTargetSequenceRange,
            hTargetSequenceUnion⟩
        rcases (hTargetSequenceUnion indexValue).mp hIndexValueα with
          ⟨targetValue, hTargetValueRange, hIndexValueTarget⟩
        rcases (hTargetSequenceRange targetValue).mp
            hTargetValueRange with
          ⟨targetIndex, hTargetIndexValue⟩
        have hTargetIndexκ :=
          hTargetSequence.isSetFunctionFromTo.input_mem_of_pairMember
            hTargetIndexValue
        have hTargetValueα :=
          hTargetSequence.value_mem hTargetIndexκ hTargetIndexValue
        rcases hFirstIndexFunction.2.2 targetValue hTargetValueα with
          ⟨selectedIndex, hSelectedIndexLength,
            hTargetValueSelectedIndex⟩
        rcases (hFirstIndexPairs targetValue selectedIndex).mp
            hTargetValueSelectedIndex with
          ⟨_, _, hSelectedValue, _⟩
        rcases hSelectedValue with
          ⟨selectedValue, hSelectedIndexValue,
            hTargetValueSelected⟩
        have hIndexValueOrdinal :=
          hCofinal.isNondecreasing.1.2
            index hIndexLength indexValue hIndexValuePair
        have hSelectedValueOrdinal :=
          hCofinal.isNondecreasing.1.2
            selectedIndex hSelectedIndexLength
            selectedValue hSelectedIndexValue
        have hIndexValueSelected :
            ℳ.mem indexValue selectedValue :=
          hSelectedValueOrdinal.transitive
            targetValue hTargetValueSelected
            indexValue hIndexValueTarget
        have hIndexSelected :
            ℳ.mem index selectedIndex := by
          rcases hLengthOrdinal.compare_eq_l hZF.1 hIndexLength hSelectedIndexLength with
            hSame | hIndexSelected | hSelectedIndex
          · have hIndexEq :=
              hSame
            subst selectedIndex
            have hValueEq :=
              hSequenceFunction.1.2
                index indexValue selectedValue
                hIndexValuePair hSelectedIndexValue
            subst selectedValue
            exact False.elim <|
              hIndexValueOrdinal.wellOrder.linear.irrefl
                indexValue hIndexValueSelected hIndexValueSelected
          · exact hIndexSelected
          · rcases hCofinal.isNondecreasing.2
                selectedIndex hSelectedIndexLength
                index hIndexLength hSelectedIndex
                selectedValue indexValue
                hSelectedIndexValue hIndexValuePair with
              hSameValue | hSelectedValueIndex
            · subst selectedValue
              exact False.elim <|
                hIndexValueOrdinal.wellOrder.linear.irrefl
                  indexValue hIndexValueSelected hIndexValueSelected
            · have hSelf :=
                hIndexValueOrdinal.transitive
                  selectedValue hSelectedValueIndex
                  indexValue hIndexValueSelected
              exact False.elim <|
                hIndexValueOrdinal.wellOrder.linear.irrefl
                  indexValue hSelf hSelf
        have hIndexSequencePair :
            ℳ.PairMember 𝕀
              targetIndex selectedIndex indexSequence := (hIndexSequencePairs targetIndex selectedIndex).mpr
            ⟨hTargetIndexκ, targetValue,
              hTargetIndexValue, hTargetValueSelectedIndex⟩
        exact ⟨selectedIndex, (hIndexRange selectedIndex).mpr
            ⟨targetIndex, hIndexSequencePair⟩,
          hIndexSelected⟩
      · rintro ⟨selectedIndex, hSelectedRange, hIndexSelected⟩
        rcases (hIndexRange selectedIndex).mp hSelectedRange with
          ⟨targetIndex, hTargetIndexSelected⟩
        balance [hLengthOrdinal.transitive, hIndexSequenceFunction.output_mem_of_pairMember]
  have hLengthLeTarget :=
    hLengthCofinality.eq_or_mem_of_cofinalFunctionRange
      hZF 𝕀 hTargetCofinality.isCardinal
      hIndexSequenceFunction hIndexRange hIndexRangeCofinal
  -- 两个初始序数双向不大于；若均严格小于，就产生循环隶属。
  rcases hLengthLeTarget with hSame | hκμ
  · exact hSame
  rcases hTargetLeLength with hSame | hμκ
  · exact hSame.symm
  have hκOrdinal :=
    hLengthCofinality.isCardinal.1
  have hSelf :=
    hκOrdinal.transitive μ hμκ κ hκμ
  exact False.elim <|
    hκOrdinal.wellOrder.linear.irrefl κ hSelf hSelf
end Structure.IsCofinalNondecreasingOrdinalSequence
end SetTheory
end YesMetaZFC
