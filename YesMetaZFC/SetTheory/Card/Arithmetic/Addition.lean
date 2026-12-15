import YesMetaZFC.SetTheory.Card.Arithmetic.Equinumerosity
import YesMetaZFC.Tactic.Witness.Let
/-!
# 基数加法
本层证明基数加法与不交代表元的选择无关，并导出交换律与结合律。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure.IsCardinalAddition
/-- 由基数和的见证及其两个加数代表元，把和的代表元正则化为带标签不交并。 -/
private theorem equinumerous_taggedUnion_of_cardinals
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {sum a b A B S T t₁ t₂ : ℳ.Domain}
    (hSum : ℳ.IsCardinalAddition 𝕀 sum a b)
    (hA : ℳ.IsCardinalOf 𝕀 a A) (hB : ℳ.IsCardinalOf 𝕀 b B)
    (hS : ℳ.IsCardinalOf 𝕀 sum S)
    (hT : ℳ.IsTaggedUnion 𝕀 T t₁ t₂ A B) :
    ℳ.Equinumerous 𝕀 S T := by
  obtain_dep ⟨A', B', U, hA', hB', hDisj, hUnion, hU⟩ := hSum
  have hUT := ZF.equinumerous_unionToTaggedUnion hZF 𝕀 hUnion hDisj hT
    (hA'.2.symm hZF 𝕀 |>.trans hZF 𝕀 hA.2)
    (hB'.2.symm hZF 𝕀 |>.trans hZF 𝕀 hB.2)
  exact hS.2.symm hZF 𝕀 |>.trans hZF 𝕀 (hU.2.trans hZF 𝕀 hUT)

/-- 固定两个输入基数时，基数加法的结果唯一。 -/
theoremₛ eq {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {first second left right : ℳ.Domain} (hFirst : ℳ.IsCardinalAddition 𝕀 first left right) (hSecond : ℳ.IsCardinalAddition 𝕀 second left right) :
    first = second := by
  obtain_dep ⟨firstLeft, firstRight, firstUnion, hFirstLeft, hFirstRight, hFirstDisjoint,
    hFirstUnion, hFirstCardinal⟩ := hFirst
  obtain_dep ⟨secondLeft, secondRight, secondUnion, hSecondLeft, hSecondRight, hSecondDisjoint,
    hSecondUnion, hSecondCardinal⟩ := hSecond
  obtain ⟨_, hLeftFunction⟩ := hFirstLeft.2.symm hZF 𝕀 |>.trans hZF 𝕀 hSecondLeft.2
  obtain ⟨_, hRightFunction⟩ := hFirstRight.2.symm hZF 𝕀 |>.trans hZF 𝕀 hSecondRight.2
  have hUnionEquinumerous := ZF.equinumerous_unionOfTwo hZF 𝕀
    hFirstUnion hSecondUnion hFirstDisjoint hSecondDisjoint hLeftFunction hRightFunction
  exact hFirstCardinal.1.eq_of_equinumerous hZF 𝕀 hSecondCardinal.1
    (hFirstCardinal.2.trans hZF 𝕀 <| hUnionEquinumerous.trans hZF 𝕀 <| hSecondCardinal.2.symm hZF 𝕀)
/-- 基数加法满足交换律。 -/
theoremₛ commutative .. (hZF)
    {𝒞} (𝕀)
    {first second left right} (hFirst) (hSecond : ℳ.IsCardinalAddition 𝕀 second right left) :
    first = second := by
  obtain_dep ⟨leftSet, rightSet, union, hLeft, hRight, hDisjoint, hUnion, hCardinal⟩ := hFirst
  exact IsCardinalAddition.eq hZF 𝕀
    ⟨rightSet, leftSet, union, hRight, hLeft, hDisjoint.symm, hUnion.swap, hCardinal⟩ hSecond
/-- `(3.3)`：基数加法满足结合律。 -/
theoremₛ associative .. (hZF)
    {𝒞} (𝕀)
    {first second third firstSecond secondThird leftAssociated rightAssociated} (hFirstSecond :
      ℳ.IsCardinalAddition 𝕀 firstSecond first second) (hLeftAssociated :
      ℳ.IsCardinalAddition 𝕀
        leftAssociated firstSecond third) (hSecondThird :
      ℳ.IsCardinalAddition 𝕀 secondThird second third) (hRightAssociated :
      ℳ.IsCardinalAddition 𝕀
        rightAssociated first secondThird) :
    leftAssociated = rightAssociated := by
  have hAB' := hFirstSecond
  obtain_dep ⟨firstSet, secondSet, _, hFirstSet, hSecondSet, _, _, _⟩ := hFirstSecond
  obtain_dep ⟨firstSecondSet, thirdSet, leftUnion, hFirstSecondSet, hThirdSet, hLeftDisjoint,
    hLeftUnion, hLeftCardinal⟩ := hLeftAssociated
  obtain_dep ⟨firstSet', secondThirdSet, rightUnion, hFirstSet', hSecondThirdSet, hRightDisjoint,
    hRightUnion, hRightCardinal⟩ := hRightAssociated
  letₛ rightTag := ⟪{(∅[ℳ] as leftTag)}⟫
  have hTags : leftTag ≠ rightTag := fun h =>
    hleftTag leftTag (h ▸ (hrightTag leftTag).mpr rfl)
  obtain ⟨leftMiddle, hLeftMiddle⟩ := ZF.tagged_union_exists_d hZF 𝕀 hTags firstSet secondSet
  obtain ⟨normalizedLeft, hNormalizedLeft⟩ := ZF.tagged_union_exists_d hZF 𝕀 hTags leftMiddle thirdSet
  obtain ⟨middleRight, hMiddleRight⟩ := ZF.tagged_union_exists_d hZF 𝕀 hTags secondSet thirdSet
  obtain ⟨normalizedRight, hNormalizedRight⟩ := ZF.tagged_union_exists_d hZF 𝕀 hTags firstSet middleRight
  have hAB := equinumerous_taggedUnion_of_cardinals hZF 𝕀 hAB' hFirstSet hSecondSet
    hFirstSecondSet hLeftMiddle
  have hBC := equinumerous_taggedUnion_of_cardinals hZF 𝕀 hSecondThird hSecondSet hThirdSet
    hSecondThirdSet hMiddleRight
  have hLeftNorm := ZF.equinumerous_unionToTaggedUnion hZF 𝕀 hLeftUnion hLeftDisjoint hNormalizedLeft
    hAB (Structure.Equinumerous.refl hZF 𝕀 thirdSet)
  have hAssoc := ZF.equinumerous_associatedTaggedUnion hZF 𝕀 hTags
    hLeftMiddle hNormalizedLeft hMiddleRight hNormalizedRight
  have hRightNorm := ZF.equinumerous_unionToTaggedUnion hZF 𝕀 hRightUnion hRightDisjoint hNormalizedRight
    (hFirstSet'.2.symm hZF 𝕀 |>.trans hZF 𝕀 hFirstSet.2) hBC
  exact hLeftCardinal.1.eq_of_equinumerous hZF 𝕀 hRightCardinal.1
    (hLeftCardinal.2.trans hZF 𝕀 <| hLeftNorm.trans hZF 𝕀 <| hAssoc.trans hZF 𝕀 <|
      (hRightNorm.symm hZF 𝕀).trans hZF 𝕀 <| hRightCardinal.2.symm hZF 𝕀)
end Structure.IsCardinalAddition
end SetTheory
end YesMetaZFC
