import YesMetaZFC.Model.SetTheory.FunctionSemantics
/-!
# 基数论基础公式
本文件定义集合编码单射、双射、等势、基数比较，以及初始序数意义下的基数。所有定义
仍然只生成纯隶属公式，并显式携带有序对编码约定。
-/
namespace YesMetaZFC
namespace SetTheory
namespace Definitional
namespace Project
namespace Formula
/-- `function` 是从 `source` 到 `target` 的单射。 -/
noncomputable defₛ isInjectionFromTo (𝒞 : OrderedPairConvention)
    {depth} (function source target : Term depth) :
    Formula 1 depth :=
  .conj (isFunctionFromTo 𝒞 function source target) (isInjective 𝒞 function)
derive_free_closed isInjectionFromTo
/-- `function` 是从 `source` 到 `target` 的双射。 -/
noncomputable defₛ isBijectionFromTo (𝒞)
    .. (function source target) :
    Formula 1 depth :=
  .conj (isInjectionFromTo 𝒞 function source target) (isSurjectiveOnto 𝒞 function source target)
derive_free_closed isBijectionFromTo
/-- `left` 与 `right` 等势。 -/
noncomputable defₛ equinumerous (𝒞)
    {depth} (left right : Term depth) : Formula 1 depth :=
  .existsE <|
    isBijectionFromTo 𝒞 Term.newest left.weaken right.weaken
derive_free_closed equinumerous
/-- `left` 的基数不大于 `right` 的基数。 -/
noncomputable defₛ cardinalLessOrEqual (𝒞)
    .. (left right) : Formula 1 depth :=
  .existsE <|
    isInjectionFromTo 𝒞 Term.newest left.weaken right.weaken
derive_free_closed cardinalLessOrEqual
/-- `left` 的基数严格小于 `right` 的基数。 -/
noncomputable defₛ cardinalLess (𝒞)
    .. (left right) : Formula 1 depth :=
  .conj (cardinalLessOrEqual 𝒞 left right) <|
    .neg (equinumerous 𝒞 left right)
derive_free_closed cardinalLess
/-- `κ` 是初始序数，即不与任何更小序数等势。 -/
noncomputable defₛ isCardinal (𝒞)
    {depth} (κ : Term depth) : Formula 1 depth :=
  .conj (isOrdinal κ) <|
    Formula.forallMem κ <|
      .neg (equinumerous 𝒞 Term.newest κ.weaken)
derive_free_closed isCardinal
/-- `κ` 是集合 `set` 的基数。 -/
noncomputable defₛ isCardinalOf (𝒞)
    {depth} (κ set : Term depth) : Formula 1 depth :=
  .conj (isCardinal 𝒞 κ) (equinumerous 𝒞 κ set)
derive_free_closed isCardinalOf
end Formula
end Project
end Definitional
end SetTheory
end YesMetaZFC
