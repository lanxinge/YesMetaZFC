import YesMetaZFC.SetTheory.Ord.Arithmetic.Identity
import YesMetaZFC.Tactic.Witness.Let
/-!
# 序数加法与乘法的正规性
本文件证明固定左参数后的序数加法是正规函数，并证明固定非零序数左参数后的序数
乘法是正规函数。乘法必须显式排除零左因子，因为常值零函数不严格递增。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace ZF
/-- 将固定左参数的单变量环境包装为 `Env ℳ 1`。 -/
private noncomputable def fixedEnv {ℳ : Structure.{u}} (left : ℳ.Domain) : Env ℳ 1 :=
  { bound := fun _ => left, free := fun _ => Classical.choice ℳ.nonempty }
/-- 统一的算术严格递增框架：共享 `env`/`hRelation` 桥接及空、后继三分、极限并分支。 -/
private theorem increasingOnOrdinals_of_arithmetic
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    (schema : Definitional.Project.BinarySchema 1)
    (left : ℳ.Domain) (rel : ℳ.Domain → ℳ.Domain → Prop)
    (hDenote : ∀ input output, schema.denote (fixedEnv left) input output ↔ rel input output)
    (hOrd : ∀ {α value}, ℳ.IsOrdinal α → rel α value → ℳ.IsOrdinal value)
    (hUnique : ∀ {α}, ℳ.IsOrdinal α → ∃ value, rel α value ∧ ∀ other, rel α other → other = value)
    (hSuccStep : ∀ {α immediate αValue},
      ℳ.IsOrdinal α → ℳ.IsOrdinal immediate → ℳ.SuccessorOf α immediate →
      rel α αValue →
      ∃ immediateValue, rel immediate immediateValue ∧ ℳ.mem immediateValue αValue)
    (hLimitStep : ∀ {α value}, ℳ.IsLimitOrdinal α → rel α value →
      ∃ range, (∀ member, ℳ.mem member range ↔
        ∃ index, ℳ.mem index α ∧ rel index member) ∧
        ℳ.IsUnionOf value range) :
    ℳ.IsIncreasingOnOrdinals rel := by
  have hRelation : schema.denote (fixedEnv left) = rel :=
    funext fun x => funext fun y => propext (hDenote x y)
  have hIncreasing : ℳ.IsIncreasingOnOrdinals (schema.denote (fixedEnv left)) := by
    refine_balance [increasingOnOrdinals_of_progressive]
    intro α hα hPrevious predecessor hPredOrd predVal αVal hPredVal hαVal
    rw [hRelation] at hPrevious hPredVal hαVal
    rcases hα.classify hZF.1 with hEmpty | ⟨immediate, hImmOrd, hSucc⟩ | hLimit
    · exact False.elim (hEmpty predecessor hPredOrd)
    · obtain_dep ⟨immVal, hImmVal, hImmValMem⟩ := hSuccStep hα hImmOrd hSucc hαVal
      have hImmMem : ℳ.mem immediate α := (hSucc immediate).mpr (Or.inr fun _ => Iff.rfl)
      rcases (hSucc predecessor).mp hPredOrd with hEarlier | hSame
      · have hEarlierVal : ℳ.mem predVal immVal :=
          hPrevious immediate hImmMem predecessor hEarlier predVal immVal hPredVal hImmVal
        exact (hOrd hα hαVal).transitive immVal hImmValMem predVal hEarlierVal
      · obtain rfl := hZF.1.eq_of_same_members predecessor immediate hSame
        obtain_dep ⟨_, _, hUniq⟩ := hUnique hImmOrd
        have hValEq : predVal = immVal := (hUniq predVal hPredVal).trans (hUniq immVal hImmVal).symm
        simpa [hValEq] using hImmValMem
    · obtain_dep ⟨range, hRange, hUnion⟩ := hLimitStep hLimit hαVal
      obtain_dep ⟨larger, hLarger, hPredLarger⟩ := hLimit.2.2 predecessor hPredOrd
      obtain_dep ⟨largerVal, hLargerVal, _⟩ := hUnique (hLimit.1.mem hLarger)
      have hPredValLarger :=
        hPrevious larger hLarger predecessor hPredLarger predVal largerVal hPredVal hLargerVal
      exact (hUnion predVal).mpr
        ⟨largerVal, (hRange largerVal).mpr ⟨larger, hLarger, hLargerVal⟩, hPredValLarger⟩
  rw [hRelation] at hIncreasing
  exact hIncreasing
/-- 统一的正规函数值支配输入框架：共享 `env`/`hRelation` 桥接与 `normalValuesDominateInputs`。 -/
private theorem normalDominates_of_arithmetic
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    (schema : Definitional.Project.BinarySchema 1)
    (left : ℳ.Domain) (rel : ℳ.Domain → ℳ.Domain → Prop)
    (hDenote : ∀ input output, schema.denote (fixedEnv left) input output ↔ rel input output)
    (hNormal : ℳ.IsNormalOrdinalFunction rel)
    {input output : ℳ.Domain} (hInput : ℳ.IsOrdinal input) (hOutput : rel input output) :
    input = output ∨ ℳ.mem input output := by
  have hRelation : schema.denote (fixedEnv left) = rel :=
    funext fun x => funext fun y => propext (hDenote x y)
  have hDom := normalValuesDominateInputs hZF (fixedEnv left) schema (hRelation ▸ hNormal) input hInput output
  rw [hRelation] at hDom
  exact hDom hOutput
/-- 固定序数左参数的序数加法在右参数上严格递增。 -/
theoremₛ ordinalAddition_isIncreasingOnOrdinals
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {left : ℳ.Domain} (hLeft : ℳ.IsOrdinal left) :
    ℳ.IsIncreasingOnOrdinals (fun right sum =>
        ℳ.IsOrdinalAddition 𝕀 sum left right) :=
  increasingOnOrdinals_of_arithmetic hZF (Definitional.Project.BinarySchema.ordinalAddition 𝒞) left _
    (fun x y => by simpa [fixedEnv] using
      Definitional.Project.BinarySchema.denote_ordinalAddition_iff 𝕀 hZF.1 (fixedEnv left) x y)
    (fun hα hV => ordinalAddition_isOrdinal hZF 𝕀 hLeft hα hV)
    (fun hα => ordinalAddition_existsUnique hZF 𝕀 left hα)
    (fun _ hImmOrd hSucc hαVal => by
      obtain_dep ⟨immVal, hImmVal, hVS⟩ := (ordinalAddition_successor_iff hZF 𝕀 hImmOrd hSucc).mp hαVal
      exact ⟨immVal, hImmVal, (hVS immVal).mpr (Or.inr fun _ => Iff.rfl)⟩)
    (fun hL hV => (ordinalAddition_limit_iff hZF 𝕀 hL).mp hV)
/-- 固定序数左参数的序数加法在非零极限右参数处连续。 -/
theoremₛ ordinalAddition_isContinuousOnOrdinals
    .. (hZF)
    {𝒞} (𝕀)
    {left} :
    ℳ.IsContinuousOnOrdinals (fun right sum =>
        ℳ.IsOrdinalAddition 𝕀 sum left right) :=
  fun _ _ hData => (ordinalAddition_limit_iff hZF 𝕀 hData.1).mp hData.2
/-- 固定序数左参数的序数加法是正规序数函数。 -/
theoremₛ ordinalAddition_isNormalOrdinalFunction
    .. (hZF) (𝕀) (hLeft) :
    ℳ.IsNormalOrdinalFunction (fun right sum =>
        ℳ.IsOrdinalAddition 𝕀 sum left right) :=
  ⟨ordinalAddition_isOrdinalClassFunction hZF 𝕀 hLeft,
    ordinalAddition_isIncreasingOnOrdinals hZF 𝕀 hLeft,
    ordinalAddition_isContinuousOnOrdinals hZF 𝕀⟩
/-- 固定非零序数左参数的序数乘法在右参数上严格递增。 -/
theoremₛ ordinalMultiplication_isIncreasingOnOrdinals
    .. (hZF) (𝕀) (hLeft) (hLeftNonempty : ∃ value, ℳ.mem value left) :
    ℳ.IsIncreasingOnOrdinals (fun right product =>
        ℳ.IsOrdinalMultiplication 𝕀 product left right) :=
  increasingOnOrdinals_of_arithmetic hZF (Definitional.Project.BinarySchema.ordinalMultiplication 𝒞) left _
    (fun x y => by simpa [fixedEnv] using
      Definitional.Project.BinarySchema.denote_ordinalMultiplication_iff 𝕀 hZF.1 (fixedEnv left) x y)
    (fun hα hV => ordinalMultiplication_isOrdinal hZF 𝕀 hLeft hα hV)
    (fun hα => ordinalMultiplication_existsUnique hZF 𝕀 left hα)
    (fun _ hImmOrd hSucc hαVal => by
      obtain_dep ⟨immVal, hImmVal, hValAdd⟩ :=
        (ordinalMultiplication_successor_iff hZF 𝕀 hLeft hImmOrd hSucc).mp hαVal
      have hImmValOrd : ℳ.IsOrdinal immVal := by balance [ordinalMultiplication_isOrdinal]
      letₛ zero := ⟪∅[ℳ]⟫ with hZero
      have hZeroOrd : ℳ.IsOrdinal zero := Structure.IsOrdinal.of_no_members hZero
      have hZeroLeft : ℳ.mem zero left := by balance [hLeft.empty_mem_of_nonempty, ZF.modelsKP]
      have hImmPlusZero : ℳ.IsOrdinalAddition 𝕀 immVal immVal zero :=
        (ordinalAddition_zero_iff hZF 𝕀 hZero).mpr rfl
      exact ⟨immVal, hImmVal, by balance [ordinalAddition_isIncreasingOnOrdinals]⟩)
    (fun hL hV => (ordinalMultiplication_limit_iff hZF 𝕀 hLeft hL).mp hV)
/-- 固定序数左参数的序数乘法在非零极限右参数处连续。 -/
theoremₛ ordinalMultiplication_isContinuousOnOrdinals
    .. (hZF) (𝕀) (hLeft) :
    ℳ.IsContinuousOnOrdinals (fun right product =>
        ℳ.IsOrdinalMultiplication 𝕀 product left right) := by
  intro α value hData
  balance [Iff.mp, ordinalMultiplication_limit_iff, hData.1, hData.2]
/-- 固定非零序数左参数的序数乘法是正规序数函数。 -/
theoremₛ ordinalMultiplication_isNormalOrdinalFunction
    .. (hZF) (𝕀) (hLeft hLeftNonempty) :
    ℳ.IsNormalOrdinalFunction (fun right product =>
        ℳ.IsOrdinalMultiplication 𝕀 product left right) :=
  ⟨ordinalMultiplication_isOrdinalClassFunction hZF 𝕀 hLeft,
    ordinalMultiplication_isIncreasingOnOrdinals hZF 𝕀 hLeft hLeftNonempty,
    ordinalMultiplication_isContinuousOnOrdinals hZF 𝕀 hLeft⟩
/-- 固定非零序数底数的幂在所有序数指数处非空。 -/
theoremₛ ordinalExponentiation_isNonemptyOnOrdinals
    .. (hZF)
    {𝒞} (𝕀)
    {base} (hBase : ℳ.IsOrdinal base) (hBaseNonempty : ∃ value, ℳ.mem value base) :
    ∀ exponent, ℳ.IsOrdinal exponent →
      ∀ power,
        ℳ.IsOrdinalExponentiation 𝕀 power base exponent →
          ∃ member, ℳ.mem member power := by
  have hRelation : (Definitional.Project.BinarySchema.ordinalExponentiation 𝒞).denote (fixedEnv base) =
        fun exponent power => ℳ.IsOrdinalExponentiation 𝕀 power base exponent :=
    funext fun x => funext fun y => propext (by simpa [fixedEnv] using
      Definitional.Project.BinarySchema.denote_ordinalExponentiation_iff 𝕀 hZF.1 (fixedEnv base) x y)
  have hNonempty :=
    nonemptyValuesOnOrdinals_of_progressive hZF (fixedEnv base)
      (Definitional.Project.BinarySchema.ordinalExponentiation 𝒞)
      (fun exponent hExponent hPrevious power hPower => by
        rw [hRelation] at hPrevious hPower
        rcases hExponent.classify hZF.1 with
          hZero | ⟨predecessor, hPredOrd, hSucc⟩ | hLimit
        · obtain_dep ⟨zero, _, hPowerSucc⟩ := (ordinalExponentiation_zero_iff hZF 𝕀 hBase hZero).mp hPower
          exact ⟨zero, (hPowerSucc zero).mpr (Or.inr fun _ => Iff.rfl)⟩
        · obtain_dep ⟨previous, hPrevPower, hProduct⟩ :=
            (ordinalExponentiation_successor_iff hZF 𝕀 hBase hPredOrd hSucc).mp hPower
          have hPredMem : ℳ.mem predecessor exponent := (hSucc predecessor).mpr (Or.inr fun _ => Iff.rfl)
          have hPrevNonempty := hPrevious predecessor hPredMem previous hPrevPower
          letₛ zero := ⟪∅[ℳ]⟫ with hZero
          have hZeroBase : ℳ.mem zero base := by balance [hBase.empty_mem_of_nonempty, ZF.modelsKP]
          have hPrevOrd := ordinalExponentiation_isOrdinal hZF 𝕀 hBase hPredOrd hPrevPower
          obtain_dep ⟨prevZero, hPrevZero, _⟩ :=
            ordinalMultiplication_existsUnique hZF 𝕀 previous (Structure.IsOrdinal.of_no_members hZero)
          exact ⟨prevZero, ordinalMultiplication_isIncreasingOnOrdinals hZF 𝕀 hPrevOrd hPrevNonempty
            zero base (Structure.IsOrdinal.of_no_members hZero) hBase hZeroBase prevZero power hPrevZero hProduct⟩
        · obtain_dep ⟨range, hRange, hUnion⟩ := (ordinalExponentiation_limit_iff hZF 𝕀 hBase hLimit).mp hPower
          obtain_dep ⟨index, hIndex⟩ := hLimit.2.1
          obtain_dep ⟨indexValue, hIndexValue, _⟩ :=
            ordinalExponentiation_existsUnique hZF 𝕀 hBase (hLimit.1.mem hIndex)
          obtain_dep ⟨member, hMember⟩ := hPrevious index hIndex indexValue hIndexValue
          exact ⟨member, (hUnion member).mpr ⟨indexValue, (hRange indexValue).mpr ⟨index, hIndex, hIndexValue⟩, hMember⟩⟩)
  rw [hRelation] at hNonempty
  exact hNonempty
/-- 固定大于一的序数底数后，序数幂在指数上严格递增。 -/
theoremₛ ordinalExponentiation_isIncreasingOnOrdinals
    .. (hZF)
    {𝒞} (𝕀)
    {base one} (hBase) (hOne : ℳ.IsOrdinalOne one) (hOneBase : ℳ.mem one base) :
    ℳ.IsIncreasingOnOrdinals (fun exponent power =>
        ℳ.IsOrdinalExponentiation 𝕀
          power base exponent) :=
  increasingOnOrdinals_of_arithmetic hZF (Definitional.Project.BinarySchema.ordinalExponentiation 𝒞) base _
    (fun x y => by simpa [fixedEnv] using
      Definitional.Project.BinarySchema.denote_ordinalExponentiation_iff 𝕀 hZF.1 (fixedEnv base) x y)
    (fun hα hV => ordinalExponentiation_isOrdinal hZF 𝕀 hBase hα hV)
    (fun hα => ordinalExponentiation_existsUnique hZF 𝕀 hBase hα)
    (fun _ hImmOrd hSucc hαVal => by
      obtain_dep ⟨immVal, hImmVal, hProduct⟩ :=
        (ordinalExponentiation_successor_iff hZF 𝕀 hBase hImmOrd hSucc).mp hαVal
      have hImmValOrd := ordinalExponentiation_isOrdinal hZF 𝕀 hBase hImmOrd hImmVal
      have hImmValNonempty := ordinalExponentiation_isNonemptyOnOrdinals hZF 𝕀 hBase ⟨one, hOneBase⟩
        _ hImmOrd immVal hImmVal
      obtain_dep ⟨immTimesOne, hImmTimesOne, _⟩ :=
        ordinalMultiplication_existsUnique hZF 𝕀 immVal (KP.ordinalOne_isOrdinal (ZF.modelsKP hZF) hOne)
      have hEq := ordinalMultiplication_one_right hZF 𝕀 hImmValOrd hOne hImmTimesOne
      have hCmp := ordinalMultiplication_isIncreasingOnOrdinals hZF 𝕀 hImmValOrd hImmValNonempty
        one base (KP.ordinalOne_isOrdinal (ZF.modelsKP hZF) hOne) hBase hOneBase immTimesOne _ hImmTimesOne hProduct
      exact ⟨immVal, hImmVal, by simpa [hEq] using hCmp⟩)
    (fun hL hV => (ordinalExponentiation_limit_iff hZF 𝕀 hBase hL).mp hV)
/-- 固定大于一的序数底数后，序数幂是正规序数函数。 -/
theoremₛ ordinalExponentiation_isNormalOrdinalFunction
    .. (hZF)
    {𝒞} (𝕀)
    {base one} (hBase hOne hOneBase) :
    ℳ.IsNormalOrdinalFunction (fun exponent power =>
        ℳ.IsOrdinalExponentiation 𝕀
          power base exponent) :=
  ⟨ordinalExponentiation_isOrdinalClassFunction hZF 𝕀 hBase,
    ordinalExponentiation_isIncreasingOnOrdinals hZF 𝕀 hBase hOne hOneBase,
    fun _ _ hData => (ordinalExponentiation_limit_iff hZF 𝕀 hBase hData.1).mp hData.2⟩
/-- 序数加法值不小于右参数。 -/
theoremₛ ordinalAddition_right_eq_or_mem
    .. (hZF)
    {𝒞} (𝕀)
    {sum left right} (hLeft) (hRight : ℳ.IsOrdinal right) (hSum : ℳ.IsOrdinalAddition 𝕀 sum left right) :
    right = sum ∨ ℳ.mem right sum :=
  normalDominates_of_arithmetic hZF (Definitional.Project.BinarySchema.ordinalAddition 𝒞) left _
    (fun x y => by simpa [fixedEnv] using
      Definitional.Project.BinarySchema.denote_ordinalAddition_iff 𝕀 hZF.1 (fixedEnv left) x y)
    (ordinalAddition_isNormalOrdinalFunction hZF 𝕀 hLeft) hRight hSum
/-- 非零左因子的序数乘法值不小于右参数。 -/
theoremₛ ordinalMultiplication_right_eq_or_mem
    .. (hZF)
    {𝒞} (𝕀)
    {product left right} (hLeft hLeftNonempty hRight) (hProduct :
      ℳ.IsOrdinalMultiplication 𝕀 product left right) :
    right = product ∨ ℳ.mem right product :=
  normalDominates_of_arithmetic hZF (Definitional.Project.BinarySchema.ordinalMultiplication 𝒞) left _
    (fun x y => by simpa [fixedEnv] using
      Definitional.Project.BinarySchema.denote_ordinalMultiplication_iff 𝕀 hZF.1 (fixedEnv left) x y)
    (ordinalMultiplication_isNormalOrdinalFunction hZF 𝕀 hLeft hLeftNonempty) hRight hProduct
/-- 底数大于一时，序数幂值不小于指数。 -/
theoremₛ ordinalExponentiation_exponent_eq_or_mem
    .. (hZF)
    {𝒞} (𝕀)
    {power base exponent one} (hBase hOne hOneBase) (hExponent : ℳ.IsOrdinal exponent)
    (hPower :
      ℳ.IsOrdinalExponentiation 𝕀 power base exponent) :
    exponent = power ∨ ℳ.mem exponent power :=
  normalDominates_of_arithmetic hZF (Definitional.Project.BinarySchema.ordinalExponentiation 𝒞) base _
    (fun x y => by simpa [fixedEnv] using
      Definitional.Project.BinarySchema.denote_ordinalExponentiation_iff 𝕀 hZF.1 (fixedEnv base) x y)
    (ordinalExponentiation_isNormalOrdinalFunction hZF 𝕀 hBase hOne hOneBase) hExponent hPower
end ZF
end SetTheory
end YesMetaZFC
