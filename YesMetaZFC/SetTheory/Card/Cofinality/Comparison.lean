import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.Tactic.Witness.Let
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
section
variable {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
private set_predicate Cp_preimage_d / cp_preimage_m[𝒞] (index y f) bound in ℳ using 𝕀 :=
  ⟪Formula.satisfies_orderedPairMem_iff(index, y, f)⟫
private set_predicate Cp_seqAbove_d / cp_seqAbove_m[𝒞] (index x f) bound in ℳ using 𝕀 :=
  ⟪∃ value, Formula.satisfies_orderedPairMem_iff(index, value, f) ∧ x ∈ value⟫
private set_predicate Cp_leastPreimage_d / cp_leastPreimage_m[𝒞] (output input S f) bound in ℳ using 𝕀 :=
  ⟪output ∈ S ∧ Formula.satisfies_orderedPairMem_iff(output, input, f) ∧
    ∀ earlier ∈ output, ¬ Formula.satisfies_orderedPairMem_iff(earlier, input, f)⟫
private set_predicate Cp_firstAbove_d / cp_firstAbove_m[𝒞] (output input L f) bound in ℳ using 𝕀 :=
  ⟪output ∈ L ∧ (∃ value, Formula.satisfies_orderedPairMem_iff(output, value, f) ∧ input ∈ value) ∧
    ∀ earlier ∈ output, ¬ ∃ value, Formula.satisfies_orderedPairMem_iff(earlier, value, f) ∧ input ∈ value⟫
end
namespace UnarySchema
/-- 从序数源集中筛出固定函数值的全部原像。 -/
noncomputable def functionPreimageMember (𝒞 : OrderedPairConvention) : UnarySchema 2 where
  code := closedₛ (cp_preimage_m 𝒞)
/-- 从序列长度中筛出其值严格超过固定序数的全部索引。 -/
noncomputable def sequenceIndexAboveMember (𝒞 : OrderedPairConvention) : UnarySchema 2 where
  code := closedₛ (cp_seqAbove_m 𝒞)
end UnarySchema
namespace BinarySchema
/-- 以序数良序选择固定函数值的最小原像。 -/
noncomputable def leastPreimageValue (𝒞 : OrderedPairConvention) : BinarySchema 2 where
  code := closedₛ (cp_leastPreimage_m 𝒞)
/-- 选择共尾序列中首个严格超过输入序数的索引。 -/
noncomputable def firstIndexAboveValue (𝒞 : OrderedPairConvention) : BinarySchema 2 where
  code := closedₛ (cp_firstAbove_m 𝒞)
end BinarySchema
namespace Formula
/-- 函数原像成员模式的纸面语义。 -/
theoremₛ satisfies_functionPreimageMember_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (env : Env ℳ 2) (index : ℳ.Domain) :
    (UnarySchema.functionPreimageMember 𝒞).denote env index ↔
      ℳ.PairMember 𝕀 index (env.bound 0) (env.bound 1) := by
  dsimp only [UnarySchema.functionPreimageMember]
  exact readₛ (cp_preimage_sat_l 𝕀 _)
/-- 序列越过索引模式的纸面语义。 -/
theoremₛ satisfies_sequenceIndexAboveMember_iff
    .. (𝕀 env index) :
    (UnarySchema.sequenceIndexAboveMember 𝒞).denote env index ↔
      ∃ value,
        ℳ.PairMember 𝕀 index value (env.bound 1) ∧
          ℳ.mem (env.bound 0) value := by
  dsimp only [UnarySchema.sequenceIndexAboveMember]
  exact readₛ (cp_seqAbove_sat_l 𝕀 _)
/-- 最小原像值模式的纸面语义。 -/
theoremₛ denote_leastPreimageValue_iff
    .. (𝕀 env) (input output : ℳ.Domain) :
    (BinarySchema.leastPreimageValue 𝒞).denote
        env input output ↔
      ℳ.mem output (env.bound 0) ∧
        ℳ.PairMember 𝕀 output input (env.bound 1) ∧
          ∀ earlier, ℳ.mem earlier output →
            ¬ ℳ.PairMember 𝕀 earlier input (env.bound 1) := by
  dsimp only [BinarySchema.leastPreimageValue]
  exact readₛ (cp_leastPreimage_sat_l 𝕀 _)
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
  dsimp only [BinarySchema.firstIndexAboveValue]
  exact readₛ (cp_firstAbove_sat_l 𝕀 _)
end Formula
end Project
end Definitional
open Definitional.Project
/-- 从序数上的非空可分离谓词子集取出极小见证。 -/
private theorem ordinal_least_total_l
    {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {source A : ℳ.Domain} (hOrd : ℳ.IsOrdinal source) {P : ℳ.Domain → Prop}
    (hA : ∀ i, ℳ.mem i A ↔ ℳ.mem i source ∧ P i)
    (hNonempty : ∃ w, ℳ.mem w source ∧ P w) :
    ∃ i, ℳ.mem i source ∧ P i ∧ ∀ j, ℳ.mem j i → ¬ P j := by
  obtain_dep ⟨w, hw, hPw⟩ := hNonempty
  obtain_dep ⟨i, hi, hLeast⟩ :=
    hOrd.least_eq_l hExt (fun j hj => ((hA j).mp hj).1) ⟨w, (hA w).mpr ⟨hw, hPw⟩⟩
  obtain_dep ⟨hSrc, hPi⟩ := (hA i).mp hi
  refine ⟨i, hSrc, hPi, fun j hji hPj => ?_⟩
  have hEq := (hOrd.mem hSrc).eq_of_eq_or_mem
    (hLeast j ((hA j).mpr ⟨hOrd.transitive i hSrc j hji, hPj⟩)) (Or.inr hji)
  exact (hOrd.mem hSrc).wellOrder.linear.irrefl j (hEq ▸ hji) (hEq ▸ hji)
/-- 序数上极小见证具有唯一性。 -/
private theorem ordinal_least_unique_l
    {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {source i j : ℳ.Domain} (hOrd : ℳ.IsOrdinal source) (P : ℳ.Domain → Prop)
    (hi : ℳ.mem i source ∧ P i ∧ ∀ k, ℳ.mem k i → ¬ P k)
    (hj : ℳ.mem j source ∧ P j ∧ ∀ k, ℳ.mem k j → ¬ P k) :
    i = j := by
  rcases hOrd.compare_eq_l hExt hi.1 hj.1 with hEq | hij | hji
  · exact hEq
  · exact (hj.2.2 i hij hi.2.1).elim
  · exact (hi.2.2 j hji hj.2.1).elim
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
  letₛ g := ⟪x ∈ target ↦ i ∈ source |
    i ∈ source ∧ ⟨i, x⟩[_] ∈ function ∧ ∀ j ∈ i, ¬ ⟨j, x⟩[_] ∈ function⟫ using 𝕀 with fn, edge
  case total =>
    intro x hx
    letₛ A := ⟪i ∈ source | ⟨i, x⟩[_] ∈ function⟫
    exact ordinal_least_total_l hZF.1 hSourceOrdinal hA (hSurjective x hx)
  case unique =>
    intro x _ i j hi hj
    exact ordinal_least_unique_l hZF.1 hSourceOrdinal (fun k => ℳ.PairMember 𝕀 k x function) hi hj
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
  obtain_dep ⟨R, range, union⟩ := hCofinal.isLimit.2.2
  letₛ F := ⟪x ∈ α ↦ i ∈ length |
    i ∈ length ∧ (∃ v, ⟨i, v⟩[_] ∈ sequence ∧ x ∈ v) ∧
    ∀ j ∈ i, ¬ ∃ v, ⟨j, v⟩[_] ∈ sequence ∧ x ∈ v⟫ using 𝕀 with fn, edge
  case total =>
    intro x hx
    obtain_dep ⟨v, hv, xv⟩ := (union x).mp hx
    obtain_dep ⟨w, wv⟩ := (range v).mp hv
    letₛ A := ⟪i ∈ length | ∃ y, ⟨i, y⟩[_] ∈ sequence ∧ x ∈ y⟫
    exact ordinal_least_total_l hZF.1 ord hA ⟨w, f.input_mem_of_pairMember wv, v, wv, xv⟩
  case unique =>
    intro x _ i j hi hj
    exact ordinal_least_unique_l hZF.1 ord (fun k => ∃ v, ℳ.PairMember 𝕀 k v sequence ∧ ℳ.mem x v) hi hj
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
  have hFunToRange : ℳ.IsSetFunctionFromTo 𝕀 function source range := by
    refine ⟨hFunction.1, hFunction.2.1, fun x hx => ?_⟩
    obtain_dep ⟨y, _, hy⟩ := hFunction.2.2 x hx
    exact ⟨y, (hRange y).mpr ⟨x, hy⟩, hy⟩
  have hSurj : ℳ.IsSetSurjectiveOnto 𝕀 function source range := fun y hy => by
    obtain_dep ⟨x, hx⟩ := (hRange y).mp hy
    exact ⟨x, hFunction.input_mem_of_pairMember hx, hx⟩
  obtain_dep ⟨rangeToSource, hRangeToSource, _⟩ :=
    ZF.exists_rightInverseInjection_of_surjection_from_ordinal
      hZF 𝕀 hSourceCardinal.1 hFunToRange hSurj
  obtain_dep ⟨relation, orderType, hRelation, hOrder, hOrderType⟩ :=
    ZF.exists_membershipWellOrderType_of_subsetOrdinal
      hZF 𝕀 hCofinalRange.1.1 hCofinalRange.2.1
  have hOrderTypeOrd := hOrderType.isOrdinal hZF 𝕀 hOrder
  have hCofLeOrdType :=
    hCofinalRange.cofinality_le_orderType hZF 𝕀 hRelation hOrder hOrderType hCofinality
  obtain_dep ⟨orderTypeToRange, hOrderTypeToRange⟩ :=
    (hOrderType.equinumerous hZF 𝕀 hOrder).symm hZF 𝕀
  rcases hCofLeOrdType with hSame | hκOrderType
  · subst orderType
    letₛ orderTypeToSource := ⟪rangeToSource ∘ orderTypeToRange⟫
    refine hCofinality.isCardinal.eq_or_mem_of_cardinalLessOrEqual
      hZF 𝕀 hSourceCardinal ⟨orderTypeToSource, horderTypeToSource, fun a b z ha hb => ?_⟩
    obtain_dep ⟨_, y₁, ay₁, yz₁⟩ := (eorderTypeToSource a z).mp ha
    obtain_dep ⟨_, y₂, by₂, yz₂⟩ := (eorderTypeToSource b z).mp hb
    obtain rfl := hRangeToSource.2 y₁ y₂ z yz₁ yz₂
    exact hOrderTypeToRange.1.2 a b y₁ ay₁ by₂
  · letₛ κToOrderType := ⟪κ ↪ orderType⟫ using 𝕀 via (hOrderTypeOrd.transitive κ hκOrderType)
    letₛ κToSource := ⟪rangeToSource ∘ orderTypeToRange ∘ κToOrderType⟫
    refine hCofinality.isCardinal.eq_or_mem_of_cardinalLessOrEqual
      hZF 𝕀 hSourceCardinal ⟨κToSource, hκToSource, fun a b z ha hb => ?_⟩
    obtain_dep ⟨_, c₁, ac₁, d₁, cd₁, dz₁⟩ := (eκToSource a z).mp ha
    obtain_dep ⟨_, c₂, ac₂, d₂, cd₂, dz₂⟩ := (eκToSource b z).mp hb
    obtain rfl := hRangeToSource.2 d₁ d₂ z dz₁ dz₂
    obtain rfl := hOrderTypeToRange.1.2 c₁ c₂ d₁ cd₁ cd₂
    exact hκToOrderType.2 a b c₁ ac₁ ac₂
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
  obtain_dep ⟨lengthSeq, hLengthSeq⟩ := hLengthCofinality.hasCofinalSequence
  obtain_dep ⟨targetComp, hTargetComp⟩ := hCofinal.exists_composition hZF 𝕀 hLengthSeq
  have hTargetCompFun := hTargetComp.isSetFunctionFromTo
  letₛ targetRange := ⟪ranₛ(targetComp)⟫
  have hTargetLeLength :=
    hTargetCofinality.eq_or_mem_of_cofinalFunctionRange
      hZF 𝕀 hLengthCofinality.isCardinal hTargetCompFun
      htargetRange (hTargetComp.range_isCofinalSubset hZF.1 htargetRange)
  -- 对 `α` 的共尾序列逐点取首次越过索引，所得值域在 `length` 中共尾。
  obtain_dep ⟨targetSeq, hTargetSeq⟩ := hTargetCofinality.hasCofinalSequence
  obtain_dep ⟨firstIndex, hFirstIndexFun, hFirstIndexPairs⟩ :=
    hCofinal.exists_firstIndexAboveFunction hZF 𝕀
  letₛ indexSeq := ⟪firstIndex ∘ targetSeq⟫ via hTargetSeq.isSetFunctionFromTo, hFirstIndexFun
    with hIndexSeqFun, hIndexSeqPairs
  letₛ indexRange := ⟪ranₛ(indexSeq)⟫
  have hLengthOrd := hLengthSeq.isLimitOrdinal.1
  have hSeqFun := hCofinal.isSetFunctionFromTo
  have hIndexRangeCofinal : ℳ.IsCofinalSubset indexRange length := by
    refine ⟨hLengthSeq.isLimitOrdinal, fun idx hIdx => ?_, fun idx => ⟨fun hIdxLen => ?_, ?_⟩⟩
    · obtain_dep ⟨input, hPair⟩ := (hindexRange idx).mp hIdx
      balance [hIndexSeqFun.output_mem_of_pairMember]
    · obtain_dep ⟨idxVal, hIdxValα, hIdxValPair⟩ := hSeqFun.2.2 idx hIdxLen
      obtain_dep ⟨tSeqRange, hTSeqRange, hTSeqUnion⟩ := hTargetSeq.isLimit.2.2
      obtain_dep ⟨tVal, htValR, hIdxValT⟩ := (hTSeqUnion idxVal).mp hIdxValα
      obtain_dep ⟨tIdx, htIdxVal⟩ := (hTSeqRange tVal).mp htValR
      have htIdxκ := hTargetSeq.isSetFunctionFromTo.input_mem_of_pairMember htIdxVal
      obtain_dep ⟨selIdx, hSelIdxLen, htValSelIdx⟩ :=
        hFirstIndexFun.2.2 tVal (hTargetSeq.value_mem htIdxκ htIdxVal)
      obtain_dep ⟨_, _, ⟨selVal, hSelIdxVal, htValSel⟩, _⟩ :=
        (hFirstIndexPairs tVal selIdx).mp htValSelIdx
      have hIdxValOrd := hCofinal.isNondecreasing.1.2 idx hIdxLen idxVal hIdxValPair
      have hSelValOrd := hCofinal.isNondecreasing.1.2 selIdx hSelIdxLen selVal hSelIdxVal
      have hIdxValSel := hSelValOrd.transitive tVal htValSel idxVal hIdxValT
      have hIdxSel : ℳ.mem idx selIdx := by
        rcases hLengthOrd.compare_eq_l hZF.1 hIdxLen hSelIdxLen with rfl | hLt | hGt
        · obtain rfl := hSeqFun.1.2 idx idxVal selVal hIdxValPair hSelIdxVal
          exact (hIdxValOrd.wellOrder.linear.irrefl idxVal hIdxValSel hIdxValSel).elim
        · exact hLt
        · have hLe := hCofinal.isNondecreasing.2 selIdx hSelIdxLen idx hIdxLen hGt
            selVal idxVal hSelIdxVal hIdxValPair
          have hEq := hIdxValOrd.eq_of_eq_or_mem (Or.inr hIdxValSel) hLe
          exact (hIdxValOrd.wellOrder.linear.irrefl idxVal
            (hEq.symm ▸ hIdxValSel) (hEq.symm ▸ hIdxValSel)).elim
      have hPair : ℳ.PairMember 𝕀 tIdx selIdx indexSeq :=
        (hIndexSeqPairs tIdx selIdx).mpr ⟨htIdxκ, tVal, htIdxVal, htValSelIdx⟩
      exact ⟨selIdx, (hindexRange selIdx).mpr ⟨tIdx, hPair⟩, hIdxSel⟩
    · rintro ⟨selIdx, hSelR, hIdxSel⟩
      obtain_dep ⟨tIdx, htIdxSel⟩ := (hindexRange selIdx).mp hSelR
      balance [hLengthOrd.transitive, hIndexSeqFun.output_mem_of_pairMember]
  have hLengthLeTarget :=
    hLengthCofinality.eq_or_mem_of_cofinalFunctionRange
      hZF 𝕀 hTargetCofinality.isCardinal hIndexSeqFun hindexRange hIndexRangeCofinal
  exact hLengthCofinality.isCardinal.1.eq_of_eq_or_mem hLengthLeTarget hTargetLeLength
end Structure.IsCofinalNondecreasingOrdinalSequence
end SetTheory
end YesMetaZFC
