import YesMetaZFC.SetTheory.Card.Syntax
import YesMetaZFC.SetTheory.SetConstruction
/-!
# 基数算术公式
基数加法、乘法和指数继续采用关系式接口。每个定义显式量化集合代表元与相应集合构造，
不在基数存在性证明完成前引入宿主层总函数。
-/
namespace YesMetaZFC
namespace SetTheory
namespace Definitional
namespace Project
namespace Formula
/-- `sum` 是 `left + right`：某两个不交代表元之并的基数。 -/
noncomputable def isCardinalAddition (𝒞 : OrderedPairConvention)
    {depth : Nat} (sum left right : Term depth) : Formula 1 depth :=
  .existsE <| .existsE <| .existsE <|
    .conj (isCardinalOf 𝒞 left.weaken.weaken.weaken (.bound 2)) <|
    .conj (isCardinalOf 𝒞 right.weaken.weaken.weaken (.bound 1)) <|
    .conj (isDisjoint (.bound 2) (.bound 1)) <|
    .conj (isUnionOfTwo (.bound 0) (.bound 2) (.bound 1)) (isCardinalOf 𝒞 sum.weaken.weaken.weaken (.bound 0))
/-- 基数加法公式的自由变量闭合性合同。 -/
@[simp] theorem isCardinalAddition_freeClosed (𝒞 : OrderedPairConvention)
    {depth : Nat} (sum left right : Term depth) :
    sum.freeSupport = [] → left.freeSupport = [] → right.freeSupport = [] →
      (isCardinalAddition 𝒞 sum left right).FreeClosed := by
  intro hSum hLeft hRight
  refine ⟨isCardinalOf_freeClosed 𝒞 _ _ ?_ (Definitional.Term.freeSupport_bound 2),
    isCardinalOf_freeClosed 𝒞 _ _ ?_ (Definitional.Term.freeSupport_bound 1),
    ⟨by simp [isDisjoint, Definitional.Formula.FreeClosed, Definitional.Term.freeSupport_weaken,
      Definitional.Term.freeSupport_newest, Definitional.Term.freeSupport_bound],
     by simp [isUnionOfTwo, Definitional.Formula.FreeClosed, Definitional.Term.freeSupport_weaken,
       Definitional.Term.freeSupport_newest, Definitional.Term.freeSupport_bound],
     isCardinalOf_freeClosed 𝒞 _ _ ?_ (Definitional.Term.freeSupport_bound 0)⟩⟩ <;>
    simp [Definitional.Term.freeSupport_weaken, hLeft, hRight, hSum]
/-- `product` 是 `left · right`：两个代表元笛卡尔积的基数。 -/
noncomputable def isCardinalMultiplication (𝒞 : OrderedPairConvention)
    {depth : Nat} (product left right : Term depth) : Formula 1 depth :=
  .existsE <| .existsE <| .existsE <|
    .conj (isCardinalOf 𝒞 left.weaken.weaken.weaken (.bound 2)) <|
    .conj (isCardinalOf 𝒞 right.weaken.weaken.weaken (.bound 1)) <|
    .conj (isCartesianProduct 𝒞 (.bound 0) (.bound 2) (.bound 1)) (isCardinalOf 𝒞 product.weaken.weaken.weaken (.bound 0))
derive_free_closed isCardinalMultiplication
/-- `power` 是 `base ^ exponent`：从指数代表元到基数代表元的函数集基数。 -/
noncomputable def isCardinalExponentiation (𝒞 : OrderedPairConvention)
    {depth : Nat} (power base exponent : Term depth) : Formula 1 depth :=
  .existsE <| .existsE <| .existsE <|
    .conj (isCardinalOf 𝒞 base.weaken.weaken.weaken (.bound 2)) <|
    .conj (isCardinalOf 𝒞 exponent.weaken.weaken.weaken (.bound 1)) <|
    .conj (isFunctionSpace 𝒞 (.bound 0) (.bound 1) (.bound 2)) (isCardinalOf 𝒞 power.weaken.weaken.weaken (.bound 0))
derive_free_closed isCardinalExponentiation
end Formula
end Project
end Definitional
end SetTheory
end YesMetaZFC
