import YesMetaZFC.SetTheory.Card.Arithmetic.Equinumerosity
import YesMetaZFC.Tactic.Witness.Let
/-!
# 基数乘法
本层证明笛卡尔积定义的基数乘法与代表元选择无关，并导出结合律与对加法的分配律。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure.IsCardinalMultiplication
/-- 由基数积的见证及其两个因子代表元，把积的代表元对齐到指定笛卡尔积。 -/
private theorem equinumerous_product_of_cardinals
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {prod a b A B P S : ℳ.Domain}
    (hProd : ℳ.IsCardinalMultiplication 𝕀 prod a b)
    (hA : ℳ.IsCardinalOf 𝕀 a A) (hB : ℳ.IsCardinalOf 𝕀 b B)
    (hP : ℳ.IsCartesianProduct 𝕀 P A B) (hS : ℳ.IsCardinalOf 𝕀 prod S) :
    ℳ.Equinumerous 𝕀 S P := by
  obtain_dep ⟨A', B', P', hA', hB', hP', hP'_card⟩ := hProd
  obtain ⟨_, hf⟩ := hA'.2.symm hZF 𝕀 |>.trans hZF 𝕀 hA.2
  obtain ⟨_, hg⟩ := hB'.2.symm hZF 𝕀 |>.trans hZF 𝕀 hB.2
  have hEq := ZF.equinumerous_cartesianProduct hZF 𝕀 hP' hP hf hg
  exact hS.2.symm hZF 𝕀 |>.trans hZF 𝕀 (hP'_card.2.trans hZF 𝕀 hEq)

/-- 固定两个输入基数时，基数乘法的结果唯一。 -/
theoremₛ eq {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {first second left right : ℳ.Domain} (hFirst :
      ℳ.IsCardinalMultiplication 𝕀 first left right) (hSecond :
      ℳ.IsCardinalMultiplication 𝕀 second left right) :
    first = second := by
  obtain_dep ⟨firstLeft, firstRight, firstProduct, hFirstLeft, hFirstRight,
    hFirstProduct, hFirstCardinal⟩ := hFirst
  obtain_dep ⟨secondLeft, secondRight, secondProduct, hSecondLeft, hSecondRight,
    hSecondProduct, hSecondCardinal⟩ := hSecond
  obtain ⟨_, hLeftFunction⟩ := hFirstLeft.2.symm hZF 𝕀 |>.trans hZF 𝕀 hSecondLeft.2
  obtain ⟨_, hRightFunction⟩ := hFirstRight.2.symm hZF 𝕀 |>.trans hZF 𝕀 hSecondRight.2
  have hProductEquinumerous := ZF.equinumerous_cartesianProduct hZF 𝕀
    hFirstProduct hSecondProduct hLeftFunction hRightFunction
  exact hFirstCardinal.1.eq_of_equinumerous hZF 𝕀 hSecondCardinal.1
    (hFirstCardinal.2.trans hZF 𝕀 <| hProductEquinumerous.trans hZF 𝕀 <| hSecondCardinal.2.symm hZF 𝕀)
/-- 基数乘法满足交换律。 -/
theoremₛ commutative .. (hZF)
    {𝒞} (𝕀)
    {first second left right} (hFirst) (hSecond :
      ℳ.IsCardinalMultiplication 𝕀 second right left) :
    first = second := by
  obtain_dep ⟨firstLeft, firstRight, firstProduct, hFirstLeft, hFirstRight,
    hFirstProduct, hFirstCardinal⟩ := hFirst
  obtain_dep ⟨secondLeft, secondRight, secondProduct, hSecondLeft, hSecondRight,
    hSecondProduct, hSecondCardinal⟩ := hSecond
  obtain ⟨_, hLeftFunction⟩ := hFirstLeft.2.symm hZF 𝕀 |>.trans hZF 𝕀 hSecondRight.2
  obtain ⟨_, hRightFunction⟩ := hFirstRight.2.symm hZF 𝕀 |>.trans hZF 𝕀 hSecondLeft.2
  have hProductEquinumerous := ZF.equinumerous_swappedCartesianProduct hZF 𝕀
    hFirstProduct hSecondProduct hLeftFunction hRightFunction
  exact hFirstCardinal.1.eq_of_equinumerous hZF 𝕀 hSecondCardinal.1
    (hFirstCardinal.2.trans hZF 𝕀 <| hProductEquinumerous.trans hZF 𝕀 <| hSecondCardinal.2.symm hZF 𝕀)
/-- `(3.4)`：基数乘法满足结合律。 -/
theoremₛ associative .. (hZF)
    {𝒞} (𝕀)
    {first second third firstSecond secondThird leftAssociated rightAssociated} (hFirstSecond :
      ℳ.IsCardinalMultiplication 𝕀 firstSecond first second) (hLeftAssociated :
      ℳ.IsCardinalMultiplication 𝕀
        leftAssociated firstSecond third) (hSecondThird :
      ℳ.IsCardinalMultiplication 𝕀 secondThird second third) (hRightAssociated :
      ℳ.IsCardinalMultiplication 𝕀
        rightAssociated first secondThird) :
    leftAssociated = rightAssociated := by
  obtain_dep ⟨firstSet, secondSet, firstProduct, hFirstSet, hSecondSet,
    hFirstProduct, hFirstSecondCardinal⟩ := hFirstSecond
  obtain_dep ⟨firstSecondSet, thirdSet, leftProduct, hFirstSecondSet, hThirdSet,
    hLeftProduct, hLeftCardinal⟩ := hLeftAssociated
  obtain_dep ⟨firstSet', secondThirdSet, rightProduct, hFirstSet', hSecondThirdSet,
    hRightProduct, hRightCardinal⟩ := hRightAssociated
  letₛ normalizedLeft := ⟪firstProduct × thirdSet⟫ using 𝕀
  letₛ normalizedRight := ⟪firstSet × (secondSet × thirdSet as normalizedSecondThird)⟫ using 𝕀
  obtain ⟨_, hFirstSecondMap⟩ := hFirstSecondSet.2.symm hZF 𝕀 |>.trans hZF 𝕀 hFirstSecondCardinal.2
  obtain ⟨_, hThirdId⟩ := Structure.Equinumerous.refl hZF 𝕀 thirdSet
  have hLeftNormalized := ZF.equinumerous_cartesianProduct hZF 𝕀
    hLeftProduct hnormalizedLeft hFirstSecondMap hThirdId
  have hAssociate := ZF.equinumerous_associatedCartesianProduct hZF 𝕀
    hFirstProduct hnormalizedLeft hnormalizedSecondThird hnormalizedRight
  have hSecondThirdEq := equinumerous_product_of_cardinals hZF 𝕀 hSecondThird
    hSecondSet hThirdSet hnormalizedSecondThird hSecondThirdSet
  obtain ⟨_, hFirstMap⟩ := hFirstSet'.2.symm hZF 𝕀 |>.trans hZF 𝕀 hFirstSet.2
  obtain ⟨_, hSecondThirdMap⟩ := hSecondThirdEq
  have hRightNormalized := ZF.equinumerous_cartesianProduct hZF 𝕀
    hRightProduct hnormalizedRight hFirstMap hSecondThirdMap
  exact hLeftCardinal.1.eq_of_equinumerous hZF 𝕀 hRightCardinal.1
    (hLeftCardinal.2.trans hZF 𝕀 <| hLeftNormalized.trans hZF 𝕀 <| hAssociate.trans hZF 𝕀 <|
      (hRightNormalized.symm hZF 𝕀).trans hZF 𝕀 <| hRightCardinal.2.symm hZF 𝕀)
/-- 基数乘法对基数加法满足左分配律。 -/
theoremₛ leftDistributive .. (hZF)
    {𝒞} (𝕀)
    {first second third secondThird firstSecond firstThird leftDistributed rightDistributed} (hSecondThird :
      ℳ.IsCardinalAddition 𝕀 secondThird second third) (hLeftDistributed :
      ℳ.IsCardinalMultiplication 𝕀
        leftDistributed first secondThird) (hFirstSecond) (hFirstThird :
      ℳ.IsCardinalMultiplication 𝕀 firstThird first third) (hRightDistributed :
      ℳ.IsCardinalAddition 𝕀
        rightDistributed firstSecond firstThird) :
    leftDistributed = rightDistributed := by
  obtain_dep ⟨secondSet, thirdSet, secondUnion, hSecondSet, hThirdSet, hSecondDisjoint,
    hSecondUnion, hSecondThirdCardinal⟩ := hSecondThird
  obtain_dep ⟨leftSet, secondThirdSet, leftProduct, hLeftSet, hSecondThirdSet,
    hLeftProduct, hLeftCardinal⟩ := hLeftDistributed
  obtain_dep ⟨firstSecondSet, firstThirdSet, rightUnion, hFirstSecondSet, hFirstThirdSet,
    hRightDisjoint, hRightUnion, hRightCardinal⟩ := hRightDistributed
  letₛ rightTag := ⟪{(∅[ℳ] as leftTag)}⟫
  have hTags : leftTag ≠ rightTag := fun h =>
    hleftTag leftTag (h ▸ (hrightTag leftTag).mpr rfl)
  obtain ⟨normalizedSum, hNormalizedSum⟩ := ZF.tagged_union_exists_d hZF 𝕀 hTags secondSet thirdSet
  letₛ normalizedLeft := ⟪leftSet × normalizedSum⟫ using 𝕀
  letₛ normalizedFirstProduct := ⟪leftSet × secondSet⟫ using 𝕀
  letₛ normalizedThirdProduct := ⟪leftSet × thirdSet⟫ using 𝕀
  obtain ⟨normalizedRight, hNormalizedRight⟩ :=
    ZF.tagged_union_exists_d hZF 𝕀 hTags normalizedFirstProduct normalizedThirdProduct
  have hSecondUnionToNorm := ZF.equinumerous_unionToTaggedUnion hZF 𝕀
    hSecondUnion hSecondDisjoint hNormalizedSum
    (Structure.Equinumerous.refl hZF 𝕀 secondSet) (Structure.Equinumerous.refl hZF 𝕀 thirdSet)
  obtain ⟨_, hLeftId⟩ := Structure.Equinumerous.refl hZF 𝕀 leftSet
  obtain ⟨_, hSecondThirdMap⟩ := hSecondThirdSet.2.symm hZF 𝕀 |>.trans hZF 𝕀
    (hSecondThirdCardinal.2.trans hZF 𝕀 hSecondUnionToNorm)
  have hLeftNormalized := ZF.equinumerous_cartesianProduct hZF 𝕀
    hLeftProduct hnormalizedLeft hLeftId hSecondThirdMap
  have hDistribute := ZF.equinumerous_productOverTaggedUnion hZF 𝕀
    hNormalizedSum hnormalizedLeft hnormalizedFirstProduct hnormalizedThirdProduct hNormalizedRight
  have hFirstEq := equinumerous_product_of_cardinals hZF 𝕀 hFirstSecond
    hLeftSet hSecondSet hnormalizedFirstProduct hFirstSecondSet
  have hThirdEq := equinumerous_product_of_cardinals hZF 𝕀 hFirstThird
    hLeftSet hThirdSet hnormalizedThirdProduct hFirstThirdSet
  have hRightNormalized := ZF.equinumerous_unionToTaggedUnion hZF 𝕀
    hRightUnion hRightDisjoint hNormalizedRight hFirstEq hThirdEq
  exact hLeftCardinal.1.eq_of_equinumerous hZF 𝕀 hRightCardinal.1
    (hLeftCardinal.2.trans hZF 𝕀 <| hLeftNormalized.trans hZF 𝕀 <| hDistribute.trans hZF 𝕀 <|
      (hRightNormalized.symm hZF 𝕀).trans hZF 𝕀 <| hRightCardinal.2.symm hZF 𝕀)
end Structure.IsCardinalMultiplication
end SetTheory
end YesMetaZFC
