import YesMetaZFC.SetTheory.Ord.Arithmetic.Normal
import YesMetaZFC.Tactic.Witness.Let
/-!
# 序数算术的代数律
本文件证明序数加法结合律、乘法对右侧加法的左分配律，以及序数乘法结合律。
证明统一使用可定义类关系上的序数归纳；极限步通过正规函数的共尾性处理。
-/
namespace YesMetaZFC
namespace SetTheory
universe u

local_alias "OPC" => YesMetaZFC.SetTheory.Definitional.Project.OrderedPairConvention
local_alias "BinSchema" => YesMetaZFC.SetTheory.Definitional.Project.BinarySchema

section ArithmeticSchemas
open Definitional.Project
variable {ℳ : Structure.{u}} {𝒞 : OPC} (𝕀 : 𝒞.Interpretation ℳ)

private set_predicate AddLeftAssoc_d / addLeftAssoc_m[𝒞] (result right left middle) bound in ℳ using 𝕀 :=
  ⟪∃ mr, ordAdd(mr, middle, right) ∧ ordAdd(result, left, mr)⟫

private set_predicate AddRightAssoc_d / addRightAssoc_m[𝒞] (result right left middle) bound in ℳ using 𝕀 :=
  ⟪∃ lm, ordAdd(lm, left, middle) ∧ ordAdd(result, lm, right)⟫

private set_predicate MulAddLeft_d / mulAddLeft_m[𝒞] (result right left middle) bound in ℳ using 𝕀 :=
  ⟪∃ mr, ordAdd(mr, middle, right) ∧ ordMul(result, left, mr)⟫

private set_predicate MulAddRight_d / mulAddRight_m[𝒞] (result right left middle) bound in ℳ using 𝕀 :=
  ⟪∃ lm, ordMul(lm, left, middle) ∧ ∃ lr, ordMul(lr, left, right) ∧ ordAdd(result, lm, lr)⟫

private set_predicate MulLeftAssoc_d / mulLeftAssoc_m[𝒞] (result right left middle) bound in ℳ using 𝕀 :=
  ⟪∃ mr, ordMul(mr, middle, right) ∧ ordMul(result, left, mr)⟫

private set_predicate MulRightAssoc_d / mulRightAssoc_m[𝒞] (result right left middle) bound in ℳ using 𝕀 :=
  ⟪∃ lm, ordMul(lm, left, middle) ∧ ordMul(result, lm, right)⟫

end ArithmeticSchemas

namespace ZF
open Definitional.Project (BinarySchema)

/-- 从双参数 `left, middle` 构造用于算术归纳的二元赋值环境。 -/
private noncomputable abbrev pairEnv (ℳ : Structure.{u}) (left middle : ℳ.Domain) : Env ℳ 2 := {
  bound := fun
    | 0 => left
    | 1 => middle
  free := fun _ => Classical.choice ℳ.nonempty
}

/-- 复合极限共尾通用引理：若内、外正规函数在极限于处的值与右侧关系逐点一致，则两者在极限处相等。 -/
private theorem compose_limit_union_eq_of_agree
    {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {outer inner rightRel : ℳ.Domain → ℳ.Domain → Prop}
    (hOuterNormal : ℳ.IsNormalOrdinalFunction outer)
    (hInnerNormal : ℳ.IsNormalOrdinalFunction inner)
    {α middleValue firstValue secondValue range : ℳ.Domain}
    (hLimit : ℳ.IsLimitOrdinal α)
    (hMiddleValue : inner α middleValue)
    (hFirstValue : outer middleValue firstValue)
    (hRange : ∀ member, ℳ.mem member range ↔
      ∃ index, ℳ.mem index α ∧ rightRel index member)
    (hUnion : ℳ.IsUnionOf secondValue range)
    (hRightTot : ∀ index, ℳ.mem index α → ∃ value, rightRel index value)
    (hPointwise : ∀ index, ℳ.mem index α → ∀ firstV secondV,
      (∃ mid, inner index mid ∧ outer mid firstV) → rightRel index secondV → firstV = secondV) :
    firstValue = secondValue := by
  symm
  refine hOuterNormal.compose_limit_union_eq hExt hInnerNormal hLimit hMiddleValue hFirstValue ?_ hUnion
  intro member
  constructor
  · intro hMember
    obtain_dep ⟨index, hIndex, hRightV⟩ := (hRange member).mp hMember
    obtain_dep ⟨innerV, hInnerV, _⟩ := hInnerNormal.1.1 index (hLimit.1.mem hIndex)
    obtain_dep ⟨outerV, hOuterV, _⟩ :=
      hOuterNormal.1.1 innerV (hInnerNormal.1.2 index innerV (hLimit.1.mem hIndex) hInnerV)
    have hEq := hPointwise index hIndex outerV member ⟨innerV, hInnerV, hOuterV⟩ hRightV
    subst outerV
    exact_pack ⟨index, hIndex, innerV, hInnerV, hOuterV⟩
  · rintro ⟨index, hIndex, innerV, hInnerV, hOuterV⟩
    obtain_dep ⟨rightV, hRightV⟩ := hRightTot index hIndex
    have hEq := hPointwise index hIndex member rightV ⟨innerV, hInnerV, hOuterV⟩ hRightV
    subst rightV
    exact (hRange member).mpr ⟨index, hIndex, hRightV⟩

/-- 空序数作为左因子时，任意序数乘法值仍为空。 -/
theoremₛ ordinalMultiplication_empty_left
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {left : ℳ.Domain} (hLeftEmpty : ∀ value, ¬ ℳ.mem value left) :
    ∀ right, ℳ.IsOrdinal right →
      ∀ product,
        ℳ.IsOrdinalMultiplication 𝕀 product left right →
          ∀ value, ¬ ℳ.mem value product := by
  let env : Env ℳ 1 := {
    bound := fun _ => left
    free := fun _ => Classical.choice ℳ.nonempty
  }
  have hRelation : (BinarySchema.ordinalMultiplication 𝒞).denote env =
      fun right product => ℳ.IsOrdinalMultiplication 𝕀 product left right := by
    funext right product
    apply propext
    simpa [env] using BinarySchema.denote_ordinalMultiplication_iff 𝕀 hZF.1 env right product
  have hLeftOrdinal : ℳ.IsOrdinal left := Structure.IsOrdinal.of_no_members hLeftEmpty
  have hEmptyValues := emptyValuesOnOrdinals_of_progressive hZF env (BinarySchema.ordinalMultiplication 𝒞)
    fun α hα hPrevious product hProduct => by
      rw [hRelation] at hPrevious hProduct
      rcases hα.classify hZF.1 with hEmpty | hSuccessor | hLimit
      · balance [Iff.mp, ordinalMultiplication_zero_iff]
      · obtain_dep ⟨predecessor, hPredecessorOrdinal, hSuccessor⟩ := hSuccessor
        obtain_dep ⟨previous, hPreviousValue, hProductAddition⟩ :=
          (ordinalMultiplication_successor_iff hZF 𝕀 hLeftOrdinal hPredecessorOrdinal hSuccessor).mp hProduct
        have hPredecessorMem : ℳ.mem predecessor α := (hSuccessor predecessor).mpr (Or.inr fun _ => Iff.rfl)
        have hProductEq : product = previous := by balance [Iff.mp, ordinalAddition_zero_iff]
        simpa [hProductEq] using hPrevious predecessor hPredecessorMem previous hPreviousValue
      · obtain_dep ⟨range, hRange, hUnion⟩ :=
          (ordinalMultiplication_limit_iff hZF 𝕀 hLeftOrdinal hLimit).mp hProduct
        intro value hValue
        obtain_dep ⟨member, hMemberRange, hValueMember⟩ := (hUnion value).mp hValue
        obtain_dep ⟨index, hIndex, hMemberValue⟩ := (hRange member).mp hMemberRange
        balance [hPrevious]
  intro right hRight product hProduct
  rw [hRelation] at hEmptyValues
  balance [hEmptyValues]

/-- 序数加法满足结合律。 -/
theoremₛ ordinalAddition_assoc
    .. (hZF)
    {𝒞} (𝕀)
    {left middle right leftMiddle middleRight leftAssociated rightAssociated}
    (hLeft : ℳ.IsOrdinal left) (hMiddle : ℳ.IsOrdinal middle) (hRight : ℳ.IsOrdinal right)
    (hLeftMiddle : ℳ.IsOrdinalAddition 𝕀 leftMiddle left middle)
    (hMiddleRight : ℳ.IsOrdinalAddition 𝕀 middleRight middle right)
    (hLeftAssociated : ℳ.IsOrdinalAddition 𝕀 leftAssociated left middleRight)
    (hRightAssociated : ℳ.IsOrdinalAddition 𝕀 rightAssociated leftMiddle right) :
    leftAssociated = rightAssociated := by
  let env := pairEnv ℳ left middle
  let sL : BinSchema 2 := ⟨closedₛ (addLeftAssoc_m 𝒞)⟩
  let sR : BinSchema 2 := ⟨closedₛ (addRightAssoc_m 𝒞)⟩
  have readL x y : sL.denote env x y ↔
      ∃ mr, ℳ.IsOrdinalAddition 𝕀 mr middle x ∧ ℳ.IsOrdinalAddition 𝕀 y left mr :=
    readₛ (addLeftAssoc_sat_l 𝕀 hZF.1 _)
  have readR x y : sR.denote env x y ↔
      ∃ lm, ℳ.IsOrdinalAddition 𝕀 lm left middle ∧ ℳ.IsOrdinalAddition 𝕀 y lm x :=
    readₛ (addRightAssoc_sat_l 𝕀 hZF.1 _)
  have hAgreement := agreeOnOrdinals_of_progressive hZF env sL sR
    fun α hα hPrevious firstValue secondValue hFirstValue hSecondValue => by
      obtain_dep ⟨middleValue, hMiddleValue, hFirstValue⟩ := (readL α firstValue).mp hFirstValue
      obtain_dep ⟨leftMiddleValue, hLeftMiddleValue, hSecondValue⟩ := (readR α secondValue).mp hSecondValue
      rcases hα.classify hZF.1 with hEmpty | hSuccessor | hLimit
      · have hMiddleValueEq := (ordinalAddition_zero_iff hZF 𝕀 hEmpty).mp hMiddleValue
        have hSecondValueEq := (ordinalAddition_zero_iff hZF 𝕀 hEmpty).mp hSecondValue
        subst middleValue secondValue
        obtain_dep ⟨_, _, hUnique⟩ := ordinalAddition_existsUnique hZF 𝕀 left hMiddle
        balance [Eq.trans, hUnique, (hUnique leftMiddleValue hLeftMiddleValue).symm]
      · obtain_dep ⟨predecessor, hPredecessorOrdinal, hSuccessor⟩ := hSuccessor
        obtain_dep ⟨middlePredecessor, hMiddlePredecessor, hMiddleValueSuccessor⟩ :=
          (ordinalAddition_successor_iff hZF 𝕀 hPredecessorOrdinal hSuccessor).mp hMiddleValue
        have hMiddlePredecessorOrdinal :=
          ordinalAddition_isOrdinal hZF 𝕀 hMiddle hPredecessorOrdinal hMiddlePredecessor
        obtain_dep ⟨firstPredecessor, hFirstPredecessor, hFirstSuccessor⟩ :=
          (ordinalAddition_successor_iff hZF 𝕀 hMiddlePredecessorOrdinal hMiddleValueSuccessor).mp hFirstValue
        obtain_dep ⟨secondPredecessor, hSecondPredecessor, hSecondSuccessor⟩ :=
          (ordinalAddition_successor_iff hZF 𝕀 hPredecessorOrdinal hSuccessor).mp hSecondValue
        have hPredecessorMem : ℳ.mem predecessor α := (hSuccessor predecessor).mpr (Or.inr fun _ => Iff.rfl)
        have hPredecessorEq := hPrevious predecessor hPredecessorMem firstPredecessor secondPredecessor
          ((readL predecessor firstPredecessor).mpr ⟨middlePredecessor, hMiddlePredecessor, hFirstPredecessor⟩)
          ((readR predecessor secondPredecessor).mpr ⟨leftMiddleValue, hLeftMiddleValue, hSecondPredecessor⟩)
        subst secondPredecessor
        balance [Structure.SuccessorOf.eq, hZF.1]
      · obtain_dep ⟨range, hRange, hUnion⟩ := (ordinalAddition_limit_iff hZF 𝕀 hLimit).mp hSecondValue
        exact compose_limit_union_eq_of_agree hZF.1
          (ordinalAddition_isNormalOrdinalFunction hZF 𝕀 hLeft)
          (ordinalAddition_isNormalOrdinalFunction hZF 𝕀 hMiddle)
          hLimit hMiddleValue hFirstValue hRange hUnion
          (fun index hIndex =>
            let ⟨v, hv, _⟩ := ordinalAddition_existsUnique hZF 𝕀 leftMiddleValue (hLimit.1.mem hIndex)
            ⟨v, hv⟩)
          fun index hIndex firstV secondV hF hS =>
            hPrevious index hIndex firstV secondV
              ((readL index firstV).mpr hF)
              ((readR index secondV).mpr ⟨leftMiddleValue, hLeftMiddleValue, hS⟩)
  exact hAgreement right hRight leftAssociated rightAssociated
    ((readL right leftAssociated).mpr ⟨middleRight, hMiddleRight, hLeftAssociated⟩)
    ((readR right rightAssociated).mpr ⟨leftMiddle, hLeftMiddle, hRightAssociated⟩)

/-- 序数乘法对右侧序数加法满足左分配律。 -/
theoremₛ ordinalMultiplication_add
    .. (hZF)
    {𝒞} (𝕀)
    {left middle right middleRight leftMiddle leftRight leftResult rightResult}
    (hLeft hMiddle hRight hMiddleRight)
    (hLeftResult : ℳ.IsOrdinalMultiplication 𝕀 leftResult left middleRight)
    (hLeftMiddle : ℳ.IsOrdinalMultiplication 𝕀 leftMiddle left middle)
    (hLeftRight : ℳ.IsOrdinalMultiplication 𝕀 leftRight left right)
    (hRightResult : ℳ.IsOrdinalAddition 𝕀 rightResult leftMiddle leftRight) :
    leftResult = rightResult := by
  classical
  by_cases hLeftNonempty : ∃ value, ℳ.mem value left
  · let env := pairEnv ℳ left middle
    let sL : BinSchema 2 := ⟨closedₛ (mulAddLeft_m 𝒞)⟩
    let sR : BinSchema 2 := ⟨closedₛ (mulAddRight_m 𝒞)⟩
    have readL x y : sL.denote env x y ↔
        ∃ mr, ℳ.IsOrdinalAddition 𝕀 mr middle x ∧ ℳ.IsOrdinalMultiplication 𝕀 y left mr :=
      readₛ (mulAddLeft_sat_l 𝕀 hZF.1 _)
    have readR x y : sR.denote env x y ↔
        ∃ lm, ℳ.IsOrdinalMultiplication 𝕀 lm left middle ∧
          ∃ lr, ℳ.IsOrdinalMultiplication 𝕀 lr left x ∧ ℳ.IsOrdinalAddition 𝕀 y lm lr :=
      readₛ (mulAddRight_sat_l 𝕀 hZF.1 _)
    have hAgreement := agreeOnOrdinals_of_progressive hZF env sL sR
      fun α hα hPrevious firstValue secondValue hFirstValue hSecondValue => by
        obtain_dep ⟨middleValue, hMiddleValue, hFirstValue⟩ := (readL α firstValue).mp hFirstValue
        obtain_dep ⟨leftMiddleValue, hLeftMiddleValue, leftRightValue, hLeftRightValue, hSecondValue⟩ :=
          (readR α secondValue).mp hSecondValue
        rcases hα.classify hZF.1 with hEmpty | hSuccessor | hLimit
        · have hMiddleValueEq := (ordinalAddition_zero_iff hZF 𝕀 hEmpty).mp hMiddleValue
          have hLeftRightEmpty := (ordinalMultiplication_zero_iff hZF 𝕀 hLeft hEmpty).mp hLeftRightValue
          have hSecondValueEq := (ordinalAddition_zero_iff hZF 𝕀 hLeftRightEmpty).mp hSecondValue
          subst middleValue secondValue
          obtain_dep ⟨_, _, hUnique⟩ := ordinalMultiplication_existsUnique hZF 𝕀 left hMiddle
          balance [Eq.trans, hUnique, (hUnique leftMiddleValue hLeftMiddleValue).symm]
        · obtain_dep ⟨predecessor, hPredecessorOrdinal, hSuccessor⟩ := hSuccessor
          obtain_dep ⟨middlePredecessor, hMiddlePredecessor, hMiddleValueSuccessor⟩ :=
            (ordinalAddition_successor_iff hZF 𝕀 hPredecessorOrdinal hSuccessor).mp hMiddleValue
          have hMiddlePredecessorOrdinal :=
            ordinalAddition_isOrdinal hZF 𝕀 hMiddle hPredecessorOrdinal hMiddlePredecessor
          obtain_dep ⟨firstPredecessor, hFirstPredecessor, hFirstAddition⟩ :=
            (ordinalMultiplication_successor_iff hZF 𝕀 hLeft hMiddlePredecessorOrdinal hMiddleValueSuccessor).mp
              hFirstValue
          obtain_dep ⟨rightPredecessor, hRightPredecessor, hRightAddition⟩ :=
            (ordinalMultiplication_successor_iff hZF 𝕀 hLeft hPredecessorOrdinal hSuccessor).mp
              hLeftRightValue
          have hLeftMiddleValueOrdinal :=
            ordinalMultiplication_isOrdinal hZF 𝕀 hLeft hMiddle hLeftMiddleValue
          have hRightPredecessorOrdinal :=
            ordinalMultiplication_isOrdinal hZF 𝕀 hLeft hPredecessorOrdinal hRightPredecessor
          obtain_dep ⟨secondPredecessor, hSecondPredecessor, _⟩ :=
            ordinalAddition_existsUnique hZF 𝕀 leftMiddleValue hRightPredecessorOrdinal
          have hPredecessorMem : ℳ.mem predecessor α := (hSuccessor predecessor).mpr (Or.inr fun _ => Iff.rfl)
          have hPredecessorEq := hPrevious predecessor hPredecessorMem firstPredecessor secondPredecessor
            ((readL predecessor firstPredecessor).mpr ⟨middlePredecessor, hMiddlePredecessor, hFirstPredecessor⟩)
            ((readR predecessor secondPredecessor).mpr
              ⟨leftMiddleValue, hLeftMiddleValue, rightPredecessor, hRightPredecessor, hSecondPredecessor⟩)
          subst secondPredecessor
          balance [Eq.symm, ordinalAddition_assoc]
        · have hFirstOuter := ordinalMultiplication_isNormalOrdinalFunction hZF 𝕀 hLeft hLeftNonempty
          have hFirstInner := ordinalAddition_isNormalOrdinalFunction hZF 𝕀 hMiddle
          have hSecondOuter := ordinalAddition_isNormalOrdinalFunction hZF 𝕀
            (ordinalMultiplication_isOrdinal hZF 𝕀 hLeft hMiddle hLeftMiddleValue)
          have hSecondInner := ordinalMultiplication_isNormalOrdinalFunction hZF 𝕀 hLeft hLeftNonempty
          refine hFirstOuter.compose_limit_eq_of_pointwise_eq hZF.1 hFirstInner hSecondOuter hSecondInner
            hLimit hMiddleValue hFirstValue hLeftRightValue hSecondValue ?_
          intro index hIndex firstInnerValue firstComposedValue secondInnerValue secondComposedValue
            hFirstInnerValue hFirstComposedValue hSecondInnerValue hSecondComposedValue
          exact hPrevious index hIndex firstComposedValue secondComposedValue
            ((readL index firstComposedValue).mpr ⟨firstInnerValue, hFirstInnerValue, hFirstComposedValue⟩)
            ((readR index secondComposedValue).mpr
              ⟨leftMiddleValue, hLeftMiddleValue, secondInnerValue, hSecondInnerValue, hSecondComposedValue⟩)
    exact hAgreement right hRight leftResult rightResult
      ((readL right leftResult).mpr ⟨middleRight, hMiddleRight, hLeftResult⟩)
      ((readR right rightResult).mpr ⟨leftMiddle, hLeftMiddle, leftRight, hLeftRight, hRightResult⟩)
  · have hLeftEmpty : ∀ value, ¬ ℳ.mem value left := by simpa only [not_exists] using hLeftNonempty
    have hLeftResultEmpty := ordinalMultiplication_empty_left hZF 𝕀 hLeftEmpty middleRight
      (ordinalAddition_isOrdinal hZF 𝕀 hMiddle hRight hMiddleRight) leftResult hLeftResult
    have hLeftMiddleEmpty := ordinalMultiplication_empty_left hZF 𝕀 hLeftEmpty middle hMiddle leftMiddle hLeftMiddle
    have hLeftRightEmpty := ordinalMultiplication_empty_left hZF 𝕀 hLeftEmpty right hRight leftRight hLeftRight
    have hRightResultEq := (ordinalAddition_zero_iff hZF 𝕀 hLeftRightEmpty).mp hRightResult
    subst rightResult
    balance [hZF.1.eq_of_empty_l]

/-- 序数乘法满足结合律。 -/
theoremₛ ordinalMultiplication_assoc
    .. (hZF)
    {𝒞} (𝕀)
    {left middle right leftMiddle middleRight leftAssociated rightAssociated}
    (hLeft hMiddle hRight)
    (hLeftMiddle : ℳ.IsOrdinalMultiplication 𝕀 leftMiddle left middle)
    (hMiddleRight : ℳ.IsOrdinalMultiplication 𝕀 middleRight middle right)
    (hLeftAssociated : ℳ.IsOrdinalMultiplication 𝕀 leftAssociated left middleRight)
    (hRightAssociated : ℳ.IsOrdinalMultiplication 𝕀 rightAssociated leftMiddle right) :
    leftAssociated = rightAssociated := by
  classical
  by_cases hLeftNonempty : ∃ value, ℳ.mem value left
  · by_cases hMiddleNonempty : ∃ value, ℳ.mem value middle
    · let env := pairEnv ℳ left middle
      let sL : BinSchema 2 := ⟨closedₛ (mulLeftAssoc_m 𝒞)⟩
      let sR : BinSchema 2 := ⟨closedₛ (mulRightAssoc_m 𝒞)⟩
      have readL x y : sL.denote env x y ↔
          ∃ mr, ℳ.IsOrdinalMultiplication 𝕀 mr middle x ∧ ℳ.IsOrdinalMultiplication 𝕀 y left mr :=
        readₛ (mulLeftAssoc_sat_l 𝕀 hZF.1 _)
      have readR x y : sR.denote env x y ↔
          ∃ lm, ℳ.IsOrdinalMultiplication 𝕀 lm left middle ∧ ℳ.IsOrdinalMultiplication 𝕀 y lm x :=
        readₛ (mulRightAssoc_sat_l 𝕀 hZF.1 _)
      have hAgreement := agreeOnOrdinals_of_progressive hZF env sL sR
        fun α hα hPrevious firstValue secondValue hFirstValue hSecondValue => by
          obtain_dep ⟨middleValue, hMiddleValue, hFirstValue⟩ := (readL α firstValue).mp hFirstValue
          obtain_dep ⟨leftMiddleValue, hLeftMiddleValue, hSecondValue⟩ := (readR α secondValue).mp hSecondValue
          rcases hα.classify hZF.1 with hEmpty | hSuccessor | hLimit
          · have hMiddleValueEmpty := (ordinalMultiplication_zero_iff hZF 𝕀 hMiddle hEmpty).mp hMiddleValue
            have hFirstValueEmpty := (ordinalMultiplication_zero_iff hZF 𝕀 hLeft hMiddleValueEmpty).mp hFirstValue
            have hSecondValueEmpty := (ordinalMultiplication_zero_iff hZF 𝕀
              (ordinalMultiplication_isOrdinal hZF 𝕀 hLeft hMiddle hLeftMiddleValue) hEmpty).mp hSecondValue
            exact hZF.1.eq_of_empty_l hFirstValueEmpty hSecondValueEmpty
          · obtain_dep ⟨predecessor, hPredecessorOrdinal, hSuccessor⟩ := hSuccessor
            obtain_dep ⟨middlePredecessor, hMiddlePredecessor, hMiddleAddition⟩ :=
              (ordinalMultiplication_successor_iff hZF 𝕀 hMiddle hPredecessorOrdinal hSuccessor).mp hMiddleValue
            have hMiddlePredecessorOrdinal :=
              ordinalMultiplication_isOrdinal hZF 𝕀 hMiddle hPredecessorOrdinal hMiddlePredecessor
            obtain_dep ⟨firstPredecessor, hFirstPredecessor, _⟩ :=
              ordinalMultiplication_existsUnique hZF 𝕀 left hMiddlePredecessorOrdinal
            have hLeftMiddleValueOrdinal :=
              ordinalMultiplication_isOrdinal hZF 𝕀 hLeft hMiddle hLeftMiddleValue
            obtain_dep ⟨firstAddition, hFirstAddition, _⟩ :=
              ordinalAddition_existsUnique hZF 𝕀 firstPredecessor hLeftMiddleValueOrdinal
            have hFirstValueEq := ordinalMultiplication_add hZF 𝕀
              hLeft hMiddlePredecessorOrdinal hMiddle
              hMiddleAddition hFirstValue hFirstPredecessor hLeftMiddleValue hFirstAddition
            obtain_dep ⟨secondPredecessor, hSecondPredecessor, hSecondAddition⟩ :=
              (ordinalMultiplication_successor_iff hZF 𝕀 hLeftMiddleValueOrdinal hPredecessorOrdinal hSuccessor).mp
                hSecondValue
            have hPredecessorMem : ℳ.mem predecessor α := (hSuccessor predecessor).mpr (Or.inr fun _ => Iff.rfl)
            have hPredecessorEq := hPrevious predecessor hPredecessorMem firstPredecessor secondPredecessor
              ((readL predecessor firstPredecessor).mpr ⟨middlePredecessor, hMiddlePredecessor, hFirstPredecessor⟩)
              ((readR predecessor secondPredecessor).mpr ⟨leftMiddleValue, hLeftMiddleValue, hSecondPredecessor⟩)
            subst secondPredecessor
            obtain_dep ⟨_, _, hUnique⟩ := ordinalAddition_existsUnique hZF 𝕀 firstPredecessor hLeftMiddleValueOrdinal
            balance [hFirstValueEq.trans, Eq.trans, hUnique, (hUnique secondValue hSecondAddition).symm]
          · obtain_dep ⟨range, hRange, hUnion⟩ := (ordinalMultiplication_limit_iff hZF 𝕀
              (ordinalMultiplication_isOrdinal hZF 𝕀 hLeft hMiddle hLeftMiddleValue) hLimit).mp hSecondValue
            exact compose_limit_union_eq_of_agree hZF.1
              (ordinalMultiplication_isNormalOrdinalFunction hZF 𝕀 hLeft hLeftNonempty)
              (ordinalMultiplication_isNormalOrdinalFunction hZF 𝕀 hMiddle hMiddleNonempty)
              hLimit hMiddleValue hFirstValue hRange hUnion
              (fun index hIndex =>
                let ⟨v, hv, _⟩ := ordinalMultiplication_existsUnique hZF 𝕀 leftMiddleValue (hLimit.1.mem hIndex)
                ⟨v, hv⟩)
              fun index hIndex firstV secondV hF hS =>
                hPrevious index hIndex firstV secondV
                  ((readL index firstV).mpr hF)
                  ((readR index secondV).mpr ⟨leftMiddleValue, hLeftMiddleValue, hS⟩)
      exact hAgreement right hRight leftAssociated rightAssociated
        ((readL right leftAssociated).mpr ⟨middleRight, hMiddleRight, hLeftAssociated⟩)
        ((readR right rightAssociated).mpr ⟨leftMiddle, hLeftMiddle, hRightAssociated⟩)
    · have hMiddleEmpty : ∀ value, ¬ ℳ.mem value middle := by simpa only [not_exists] using hMiddleNonempty
      have hMiddleRightEmpty := ordinalMultiplication_empty_left hZF 𝕀 hMiddleEmpty right hRight middleRight hMiddleRight
      have hLeftAssociatedEmpty := (ordinalMultiplication_zero_iff hZF 𝕀 hLeft hMiddleRightEmpty).mp hLeftAssociated
      have hLeftMiddleEmpty := (ordinalMultiplication_zero_iff hZF 𝕀 hLeft hMiddleEmpty).mp hLeftMiddle
      have hRightAssociatedEmpty := ordinalMultiplication_empty_left hZF 𝕀
        hLeftMiddleEmpty right hRight rightAssociated hRightAssociated
      exact hZF.1.eq_of_empty_l hLeftAssociatedEmpty hRightAssociatedEmpty
  · have hLeftEmpty : ∀ value, ¬ ℳ.mem value left := by simpa only [not_exists] using hLeftNonempty
    balance [hZF.1.eq_of_empty_l, ordinalMultiplication_empty_left, ordinalMultiplication_isOrdinal]
end ZF
end SetTheory
end YesMetaZFC
