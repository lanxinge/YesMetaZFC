# 滤子、超滤与投影

[集合论](../README.md) · [理想](../Ideal/README.md) · [组合应用](../Combinatorics/README.md)

选择接口时先确定子集在哪一层取值。

| 数据 | 读法与入口 |
| --- | --- |
| 宿主类型上的谓词族 | [Filter.lean](../Filter.lean) 的滤子允许包含空集。要排除这种情形，另取 `Filter.Proper`。 |
| 隶属结构内部的集合族 | [Internal](Internal.lean) 用集合和成员关系表达滤子。[Extension](Extension.lean) 处理单元素扩张与超滤判据，[Tarski](Tarski.lean) 给出扩张定理。 |
| 只认可某些子集或函数的源 | [Source](Source.lean) 规定源所拥有的子集与函数，[SourceUltrafilter](SourceUltrafilter.lean) 在该范围内判定集合，[Relative](Relative.lean) 处理容许子集代数。 |

## 沿映射换底

[Pushforward](Pushforward.lean) 处理模型内部的函数推前及有限对一条件。[Projection](Projection.lean) 和 [OntoProjection](OntoProjection.lean) 分别处理容许集合代数之间的投影和满映射。推前后讨论自由性时，要保留相应的纤维条件。

## 有限交与可数族

[Finite](Finite.lean) 和 [FiniteBase](FiniteBase.lean) 处理有限约束与有限基。[Countable](Countable.lean) 描述内部可数交性质。[CountablePseudointersection](CountablePseudointersection.lean) 构造自由滤子可数子族的无限伪交，[CenteredPseudointersection](CenteredPseudointersection.lean) 进一步控制强有限交性质。模有限下降链见 [AlmostChain](AlmostChain.lean)，在理想正集上的扩张见 [IdealExtension](IdealExtension.lean)。
