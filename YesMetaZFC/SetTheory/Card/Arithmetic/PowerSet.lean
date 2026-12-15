import YesMetaZFC.SetTheory.Card.Arithmetic.Exponentiation
import YesMetaZFC.SetTheory.Card.Cantor
import YesMetaZFC.SetTheory.FunctionSpaceConstruction
import YesMetaZFC.Tactic.Witness.Let
/-!
# 幂集与二元函数集
本层构造子集到 `{zero, one}` 值特征函数的模型内部双射，并由此形式化
`|𝒫(A)| = 2 ^ |A|` 的核心集合等势结论。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure
/-- `function` 是 `subset` 关于 `source` 的 `{zero, one}` 值特征函数。 -/
noncomputable def IsCharacteristicFunctionOf {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (source two zero one subset function : ℳ.Domain) : Prop :=
  ℳ.IsSetFunctionFromTo 𝕀 function source two ∧
    ∀ input output,
      ℳ.PairMember 𝕀 input output function ↔
        ℳ.mem input source ∧ ((ℳ.mem input subset ∧ output = one) ∨ (¬ ℳ.mem input subset ∧ output = zero))
end Structure
namespace Definitional
namespace Project
namespace BinarySchema
/-- 固定子集后，特征函数在单个输入上的值关系。 -/
noncomputable def characteristicValue : BinarySchema 3 where
  code := closedₛ .disj (.conj (.mem (.bound 1) (.bound 2)) (Formula.extensionalEq (.bound 0) (.bound 4))) (.conj (.neg <| .mem (.bound 1) (.bound 2))
      (Formula.extensionalEq (.bound 0) (.bound 3)))
/-- 把幂集成员映到其特征函数图。 -/
noncomputable def characteristicFunction (𝒞 : OrderedPairConvention) : BinarySchema 4 where
  code := closedₛ .conj (Formula.isFunctionFromTo 𝒞 (.bound 0) (.bound 2) (.bound 3)) <|
    .forallE <| .forallE <|
      .iff (Formula.orderedPairMem 𝒞 (.bound 1) (.bound 0) (.bound 2)) <|
        .conj (.mem (.bound 1) (.bound 4)) <|
          .disj (.conj (.mem (.bound 1) (.bound 3)) (Formula.extensionalEq (.bound 0) (.bound 7))) (.conj (.neg <| .mem (.bound 1) (.bound 3))
              (Formula.extensionalEq (.bound 0) (.bound 6)))
end BinarySchema
namespace UnarySchema
/-- 从函数图中分离取值为 `one` 的输入。 -/
noncomputable def oneFiber (𝒞 : OrderedPairConvention) : UnarySchema 2 where
  code := closedₛ Formula.orderedPairMem 𝒞 (.bound 0) (.bound 2) (.bound 1)
end UnarySchema
namespace Formula
/-- 单点特征值关系的纸面解释。 -/
theoremₛ denote_characteristicValue_iff
    {ℳ : Structure.{u}} (hExt : Extensional ℳ) (env : Env ℳ 3) (input output : ℳ.Domain) :
    BinarySchema.characteristicValue.denote env input output ↔ (ℳ.mem input (env.bound 0) ∧ output = env.bound 2) ∨
      (¬ ℳ.mem input (env.bound 0) ∧ output = env.bound 1) := by
  simp only [BinarySchema.characteristicValue, schema_eval,
    Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_extensionalEq_iff_eq hExt]
  rfl
/-- 整体特征函数模式的纸面解释。 -/
theoremₛ denote_characteristicFunction_iff
    .. {𝒞} (𝕀 : 𝒞.Interpretation ℳ) (hExt) (env : Env ℳ 4) (subset function : ℳ.Domain) :
    (BinarySchema.characteristicFunction 𝒞).denote
        env subset function ↔
      ℳ.IsCharacteristicFunctionOf 𝕀 (env.bound 0) (env.bound 1) (env.bound 2) (env.bound 3) subset function := by
  simp only [BinarySchema.characteristicFunction, schema_eval,
    Structure.IsCharacteristicFunctionOf,
    Formula.satisfies_conj_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_iff_iff, Formula.satisfies_disj_iff,
    Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_isFunctionFromTo_iff 𝕀 hExt,
    Formula.satisfies_orderedPairMem_iff 𝕀,
    Formula.satisfies_extensionalEq_iff_eq hExt]
  rfl
/-- `one`-纤维模式的纸面解释。 -/
theoremₛ satisfies_oneFiber_iff
    .. (𝕀) (env : Env ℳ 2) (input) :
    (UnarySchema.oneFiber 𝒞).denote env input ↔
      ℳ.PairMember 𝕀 input (env.bound 1) (env.bound 0) := by
  simp only [schema_read, UnarySchema.oneFiber,
    Formula.satisfies_orderedPairMem_iff 𝕀]
  rfl
end Formula
end Project
end Definitional
namespace ZF
/-- 幂集与相应的 `{zero, one}` 值函数集等势。 -/
theoremₛ equinumerous_powerSet_functionSpace
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {source power two zero one space : ℳ.Domain} (hPower : ℳ.IsPowerSetOf power source) (hTwo : ∀ value, ℳ.mem value two ↔
      value = zero ∨ value = one) (hDistinct : zero ≠ one) (hSpace : ℳ.IsFunctionSpace 𝕀 space source two) :
    ℳ.Equinumerous 𝕀 power space := by
  let env : Env ℳ 4 := ⟨Fin.cases source <| Fin.cases two <| Fin.cases zero <| Fin.cases one Fin.elim0,
    fun _ => Classical.choice ℳ.nonempty⟩
  have sat := Definitional.Project.Formula.denote_characteristicFunction_iff 𝕀 hZF.1 env
  refine_balance [exists_setBijectionFromTo_of_denote,
    Definitional.Project.BinarySchema.characteristicFunction]
  · intro subset _
    let valEnv : Env ℳ 3 := ⟨Fin.cases subset <| Fin.cases zero <| Fin.cases one Fin.elim0,
      fun _ => Classical.choice ℳ.nonempty⟩
    have valSat := Definitional.Project.Formula.denote_characteristicValue_iff hZF.1 valEnv
    letₛ (point) fn := ⟪input ∈ source ↦ output ∈ two | valSat(input, output)⟫ using 𝕀 with hFn, hPairs
    case value =>
      intro input _
      classical
      by_cases hIn : ℳ.mem input subset
      · refine ⟨one, (hTwo one).mpr (Or.inr rfl), Or.inl ⟨hIn, rfl⟩, ?_⟩
        rintro output' (⟨_, rfl⟩ | ⟨hNot, _⟩)
        · rfl
        · exact absurd hIn hNot
      · refine ⟨zero, (hTwo zero).mpr (Or.inl rfl), Or.inr ⟨hIn, rfl⟩, ?_⟩
        rintro output' (⟨hMem, _⟩ | ⟨_, rfl⟩)
        · exact absurd hMem hIn
        · rfl
    refine ⟨fn, (sat subset fn).mpr ⟨hFn, fun input output => ?_⟩⟩
    rw [hPairs input output]
    rfl
  · intro subset _ first second hFirst hSecond
    rw [sat] at hFirst hSecond
    exact Structure.IsSetRelation.eq_of_pairMember_iff hZF.1 hFirst.1.1.1 hSecond.1.1.1 fun input output =>
      (hFirst.2 input output).trans (hSecond.2 input output).symm
  · intro subset function _ hValue
    rw [sat] at hValue
    exact (hSpace function).mpr hValue.1
  · intro first second function hFirstPower hSecondPower hFirst hSecond
    rw [sat] at hFirst hSecond
    have half {s₁ s₂} (hs₁ : ℳ.mem s₁ power)
        (hf₁ : ℳ.IsCharacteristicFunctionOf 𝕀 source two zero one s₁ function)
        (hf₂ : ℳ.IsCharacteristicFunctionOf 𝕀 source two zero one s₂ function) :
        ℳ.MemberSubset s₁ s₂ := by
      intro input hIn
      have hPair := (hf₁.2 input one).mpr ⟨(hPower s₁).mp hs₁ input hIn, Or.inl ⟨hIn, rfl⟩⟩
      rcases ((hf₂.2 input one).mp hPair).2 with ⟨hIn₂, _⟩ | ⟨_, hZero⟩
      · exact hIn₂
      · exact absurd hZero.symm hDistinct
    exact hZF.1.eq_of_same_members first second fun x =>
      ⟨fun hx => half hFirstPower hFirst hSecond x hx,
       fun hx => half hSecondPower hSecond hFirst x hx⟩
  · intro function hFunctionSpace
    have hFunction := (hSpace function).mp hFunctionSpace
    letₛ subset := ⟪x ∈ source | ⟨x, one⟩[_] ∈ function⟫ using 𝕀
    have hSubsetPower : ℳ.mem subset power := (hPower subset).mpr fun input hIn => ((hsubset input).mp hIn).1
    refine ⟨subset, hSubsetPower, (sat subset function).mpr ⟨hFunction, fun input output => ?_⟩⟩
    constructor
    · intro hPair
      have hInSrc := hFunction.input_mem_of_pairMember hPair
      rcases (hTwo output).mp (hFunction.output_mem_of_pairMember hPair) with rfl | rfl
      · refine ⟨hInSrc, Or.inr ⟨fun hSub => ?_, rfl⟩⟩
        exact hDistinct (hFunction.1.2 input output one hPair ((hsubset input).mp hSub).2)
      · exact ⟨hInSrc, Or.inl ⟨(hsubset input).mpr ⟨hInSrc, hPair⟩, rfl⟩⟩
    · rintro ⟨hInSrc, ⟨hSub, rfl⟩ | ⟨hNotSub, rfl⟩⟩
      · exact ((hsubset input).mp hSub).2
      · obtain_dep ⟨sel, hSelTwo, hSelPair⟩ := hFunction.2.2 input hInSrc
        rcases (hTwo sel).mp hSelTwo with rfl | rfl
        · exact hSelPair
        · exact absurd ((hsubset input).mpr ⟨hInSrc, hSelPair⟩) hNotSub
/-- 二元基数指数是相应幂集的基数。 -/
theoremₛ twoExponentiation_isCardinalOf_powerSet
    .. (hZF)
    {𝒞} (𝕀)
    {source power κ two twoSet zero one result} (hPower) (hκ : ℳ.IsCardinalOf 𝕀 κ source)
    (hTwoCardinal : ℳ.IsCardinalOf 𝕀 two twoSet) (hTwo : ∀ value, ℳ.mem value twoSet ↔
      value = zero ∨ value = one) (hDistinct) (hExponentiation :
      ℳ.IsCardinalExponentiation 𝕀 result two κ) :
    ℳ.IsCardinalOf 𝕀 result power := by
  obtain_dep ⟨baseSet, exponentSet, space, hBase, hExponent, hSpace, hResult⟩ := hExponentiation
  letₛ normalizedSpace := ⟪source ⟶ twoSet⟫ using 𝕀
  have hSpaceEquinumerous := equinumerous_functionSpace hZF 𝕀 hSpace hnormalizedSpace
    (hExponent.2.symm hZF 𝕀 |>.trans hZF 𝕀 hκ.2)
    (hBase.2.symm hZF 𝕀 |>.trans hZF 𝕀 hTwoCardinal.2)
  have hCharacteristic := equinumerous_powerSet_functionSpace hZF 𝕀 hPower hTwo hDistinct hnormalizedSpace
  exact ⟨hResult.1, hResult.2.trans hZF 𝕀 <| hSpaceEquinumerous.trans hZF 𝕀 <| hCharacteristic.symm hZF 𝕀⟩
/-- 引理 3.3：`κ < 2^κ`。 -/
theoremₛ cardinalLess_twoExponentiation
    .. (hZF)
    {𝒞} (𝕀)
    {source power κ two twoSet zero one result} (hPower hκ hTwoCardinal) (hTwo : ∀ value, ℳ.mem value twoSet ↔
      value = zero ∨ value = one) (hDistinct hExponentiation) :
    ℳ.CardinalLess 𝕀 κ result := by
  have hResultPower := twoExponentiation_isCardinalOf_powerSet hZF 𝕀
    hPower hκ hTwoCardinal hTwo hDistinct hExponentiation
  have hCantor := cardinalLess_powerSet hZF 𝕀 hPower
  constructor
  · obtain ⟨sourceBijection, hSourceBijection⟩ := hκ.2
    obtain ⟨cantorInjection, hCantorInjection⟩ := hCantor.1
    obtain ⟨resultBijection, hResultBijection⟩ := hResultPower.2
    letₛ powerToResult := ⟪invₛ(resultBijection)⟫
    obtain ⟨toPower, hToPower⟩ := ZF.exists_compositionInjection hZF 𝕀 hSourceBijection.1 hCantorInjection
    exact ZF.exists_compositionInjection hZF 𝕀 hToPower hpowerToResult.1
  · intro hEquinumerous
    exact hCantor.2 <| hκ.2.symm hZF 𝕀 |>.trans hZF 𝕀 <| hEquinumerous.trans hZF 𝕀 hResultPower.2
end ZF
end SetTheory
end YesMetaZFC
