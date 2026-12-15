import YesMetaZFC.SetTheory.Ord.Closure
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion
/-!
# 序数算术的序数值闭包
本文件沿统一的序数值归纳接口证明加法、乘法与幂保持序数。三种运算共享反例分离、
最小反例和极限并闭包，只在各自的零步与后继步提供数学内容。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace ZF
/-- 统一的算术类函数序数值闭包框架：共享 `env`/`hRelation` 桥接与极限并闭包。 -/
private theorem ordinalClassFunction_of_arithmetic
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    (schema : Definitional.Project.BinarySchema 1)
    (left : ℳ.Domain) (rel : ℳ.Domain → ℳ.Domain → Prop)
    (hDenote : ∀ (env : Env ℳ 1), env.bound 0 = left →
      ∀ input output, schema.denote env input output ↔ rel input output)
    (hFunc : ℳ.IsClassFunctionOnOrdinals rel)
    (hZero : ∀ {α value}, (∀ x, ¬ ℳ.mem x α) → rel α value → ℳ.IsOrdinal value)
    (hSuccStep : ∀ {α predecessor value},
      ℳ.IsOrdinal predecessor → ℳ.SuccessorOf α predecessor →
      (∀ prev, rel predecessor prev → ℳ.IsOrdinal prev) →
      rel α value → ℳ.IsOrdinal value)
    (hLimitStep : ∀ {α value}, ℳ.IsLimitOrdinal α → rel α value →
      ∃ range, (∀ member, ℳ.mem member range ↔
        ∃ index, ℳ.mem index α ∧ rel index member) ∧
        ℳ.IsUnionOf value range) :
    ℳ.IsOrdinalClassFunction rel := by
  let env : Env ℳ 1 := {
    bound := fun _ => left
    free := fun _ => Classical.choice ℳ.nonempty
  }
  have hRelation : schema.denote env = rel := by
    funext input output
    exact propext (hDenote env rfl input output)
  have hSchemaClass : ℳ.IsOrdinalClassFunction (schema.denote env) := by
    refine_balance [ordinalClassFunction_of_progressive]
    · rw [hRelation]
      exact hFunc
    · intro α hα hPrevious value hValue
      rw [hRelation] at hPrevious hValue
      rcases hα.classify hZF.1 with hEmpty | ⟨predecessor, hPredOrd, hSucc⟩ | hLimit
      · exact hZero hEmpty hValue
      · have hPredMem : ℳ.mem predecessor α := (hSucc predecessor).mpr (Or.inr fun _ => Iff.rfl)
        exact hSuccStep hPredOrd hSucc (fun prev hPrev => hPrevious predecessor hPredMem prev hPrev) hValue
      · obtain_dep ⟨range, hRange, hUnion⟩ := hLimitStep hLimit hValue
        refine_balance [Structure.IsOrdinal.of_union, ZF.modelsKP]
        intro member hMember
        obtain_dep ⟨index, hIndex, hMemberValue⟩ := (hRange member).mp hMember
        balance [hPrevious]
  rw [hRelation] at hSchemaClass
  exact hSchemaClass
/-- 固定序数左参数的序数加法是序数值类函数。 -/
theoremₛ ordinalAddition_isOrdinalClassFunction
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {left : ℳ.Domain} (hLeft : ℳ.IsOrdinal left) :
    ℳ.IsOrdinalClassFunction (fun right sum =>
        ℳ.IsOrdinalAddition 𝕀 sum left right) :=
  ordinalClassFunction_of_arithmetic hZF
    (Definitional.Project.BinarySchema.ordinalAddition 𝒞) left _
    (fun env hB x y => by
      simpa [hB] using Definitional.Project.BinarySchema.denote_ordinalAddition_iff 𝕀 hZF.1 env x y)
    (ordinalAddition_isClassFunctionOnOrdinals hZF 𝕀 left)
    (fun hE hV => by simpa [(ordinalAddition_zero_iff hZF 𝕀 hE).mp hV] using hLeft)
    (fun hPred hS hPrev hV => by
      obtain_dep ⟨prev, hPV, hVS⟩ := (ordinalAddition_successor_iff hZF 𝕀 hPred hS).mp hV
      balance [KP.successor_isOrdinal, ZF.modelsKP, hPrev])
    (fun hL hV => (ordinalAddition_limit_iff hZF 𝕀 hL).mp hV)
/-- 两个序数的序数加法值仍是序数。 -/
theoremₛ ordinalAddition_isOrdinal
    .. (hZF)
    {𝒞} (𝕀)
    {sum left right} (hLeft) (hRight : ℳ.IsOrdinal right) (hSum : ℳ.IsOrdinalAddition 𝕀 sum left right) :
    ℳ.IsOrdinal sum := (ordinalAddition_isOrdinalClassFunction
    hZF 𝕀 hLeft).2 right sum hRight hSum
/-- 固定序数左参数的序数乘法是序数值类函数。 -/
theoremₛ ordinalMultiplication_isOrdinalClassFunction
    .. (hZF) (𝕀) (hLeft) :
    ℳ.IsOrdinalClassFunction (fun right product =>
        ℳ.IsOrdinalMultiplication 𝕀 product left right) :=
  ordinalClassFunction_of_arithmetic hZF
    (Definitional.Project.BinarySchema.ordinalMultiplication 𝒞) left _
    (fun env hB x y => by
      simpa [hB] using Definitional.Project.BinarySchema.denote_ordinalMultiplication_iff 𝕀 hZF.1 env x y)
    (ordinalMultiplication_isClassFunctionOnOrdinals hZF 𝕀 left)
    (fun hE hV => Structure.IsOrdinal.of_no_members ((ordinalMultiplication_zero_iff hZF 𝕀 hLeft hE).mp hV))
    (fun hPred hS hPrev hV => by
      obtain_dep ⟨prev, hPV, hVA⟩ := (ordinalMultiplication_successor_iff hZF 𝕀 hLeft hPred hS).mp hV
      balance [ordinalAddition_isOrdinal, hPrev])
    (fun hL hV => (ordinalMultiplication_limit_iff hZF 𝕀 hLeft hL).mp hV)
/-- 两个序数的序数乘法值仍是序数。 -/
theoremₛ ordinalMultiplication_isOrdinal
    .. (hZF)
    {𝒞} (𝕀)
    {product left right} (hLeft hRight) (hProduct :
      ℳ.IsOrdinalMultiplication 𝕀 product left right) :
    ℳ.IsOrdinal product := (ordinalMultiplication_isOrdinalClassFunction
    hZF 𝕀 hLeft).2 right product hRight hProduct
/-- 固定序数底数的序数幂是序数值类函数。 -/
theoremₛ ordinalExponentiation_isOrdinalClassFunction
    .. (hZF)
    {𝒞} (𝕀)
    {base} (hBase : ℳ.IsOrdinal base) :
    ℳ.IsOrdinalClassFunction (fun exponent power =>
        ℳ.IsOrdinalExponentiation 𝕀 power base exponent) :=
  ordinalClassFunction_of_arithmetic hZF
    (Definitional.Project.BinarySchema.ordinalExponentiation 𝒞) base _
    (fun env hB x y => by
      simpa [hB] using Definitional.Project.BinarySchema.denote_ordinalExponentiation_iff 𝕀 hZF.1 env x y)
    (ordinalExponentiation_isClassFunctionOnOrdinals hZF 𝕀 hBase)
    (fun hE hV => KP.ordinalOne_isOrdinal (ZF.modelsKP hZF)
      ((ordinalExponentiation_zero_iff hZF 𝕀 hBase hE).mp hV))
    (fun hPred hS hPrev hV => by
      obtain_dep ⟨prev, hPV, hVM⟩ := (ordinalExponentiation_successor_iff hZF 𝕀 hBase hPred hS).mp hV
      balance [ordinalMultiplication_isOrdinal, hPrev])
    (fun hL hV => (ordinalExponentiation_limit_iff hZF 𝕀 hBase hL).mp hV)
/-- 序数底数与序数指数的幂仍是序数。 -/
theoremₛ ordinalExponentiation_isOrdinal
    .. (hZF)
    {𝒞} (𝕀)
    {power base exponent} (hBase) (hExponent : ℳ.IsOrdinal exponent) (hPower :
      ℳ.IsOrdinalExponentiation 𝕀 power base exponent) :
    ℳ.IsOrdinal power := (ordinalExponentiation_isOrdinalClassFunction
    hZF 𝕀 hBase).2 exponent power hExponent hPower
end ZF
end SetTheory
end YesMetaZFC
