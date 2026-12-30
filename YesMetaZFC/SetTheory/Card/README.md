# 基数、有限性和共尾度

[集合论](../README.md) · [基数入口](../Card.lean) · [序数](../Ord/README.md) · [不可达基数](../../LargeCardinals/README.md)

[Syntax](Syntax.lean) 给出公式，[Basic](Basic.lean) 给出模型读法。比较两个集合的大小，优先保留实际单射图。若要把集合换成基数代表，先核对是否已经有良序或选择假设。

| 已有资料 | 可用结论 |
| --- | --- |
| 两个方向的单射 | [CantorBernstein](CantorBernstein.lean) 给出等势。[Cantor](Cantor.lean) 处理集合与其幂集的严格比较。 |
| 序数或一般集合 | [OrdinalCardinality](OrdinalCardinality.lean) 取序数的基数代表。任意集合的 [`cardinal_rep_l`](ChoiceCardinality.lean) 使用 ZFC。 |
| 内部有限集与有限列 | [Finite](Finite.lean) 处理有限性和删除归纳，[FiniteChoice](FiniteChoice.lean) 在 ZF 下处理有限域选值。[FiniteSequenceSyntax](FiniteSequenceSyntax.lean)、[FiniteSequenceRecursion](FiniteSequenceRecursion.lean)、[FiniteSequenceNumbering](FiniteSequenceNumbering.lean) 给出有限序列及其编号。 |
| 可数或小集合族 | [FiniteSequenceCountable](FiniteSequenceCountable.lean) 在 ZF 中给有限列的大小界。族并的界另查 [CountableUnion](CountableUnion.lean) 和 [RegularSmallUnion](RegularSmallUnion.lean)，注意选取一族编号所需的理论前提。 |
| 基数运算 | [Arithmetic/Equinumerosity](Arithmetic/Equinumerosity.lean) 提供等势构造，分别用于[加法](Arithmetic/Addition.lean)、[乘法](Arithmetic/Multiplication.lean)、[指数](Arithmetic/Exponentiation.lean)与[幂集表示](Arithmetic/PowerSet.lean)。 |

## 从 Hartogs 数到正则性

1. [Aleph/Hartogs](Aleph/Hartogs.lean) 处理 Hartogs 数。沿 [Recursion](Aleph/Recursion.lean)、[Existence](Aleph/Existence.lean) 和 [Index](Aleph/Index.lean) 查看阿列夫层级及其索引。
2. [Cofinality/Basic](Cofinality/Basic.lean) 和 [Existence](Cofinality/Existence.lean) 固定共尾度。[Boundedness](Cofinality/Boundedness.lean) 与 [RangeBound](Cofinality/RangeBound.lean) 把小定义域条件转成序数界。由给定正则长度的序列计算共尾度，见 [RegularLength](Cofinality/RegularLength.lean)。
3. [Properties/Regularity](Properties/Regularity.lean) 处理共尾度的正则性。[SuccessorRegularity](Properties/SuccessorRegularity.lean) 的后继正则性用到 ZFC。[Singularity](Properties/Singularity.lean) 从族并刻画奇异性，[StrongLimitCover](Properties/StrongLimitCover.lean) 处理指定共尾度的强极限。
