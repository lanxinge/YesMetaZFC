# 集合论模型中的语义与传输

[模型导览](../README.md) · [聚合入口](../SetTheory.lean) · [对象集合论](../../SetTheory/README.md)

先确定要解释的是宿主给出的公式，还是模型中代表公式的集合码。普通结构语义使用 [Structure](Structure.lean)、[Theory](Theory.lean) 和 [ProjectSemantics](ProjectSemantics.lean)。一阶推导的两个方向分别查 [ProjectSoundness](ProjectSoundness.lean) 与 [ProjectCompleteness](ProjectCompleteness.lean)。对模型内部的语法和赋值，查 [Internal](Internal/README.md)。

## 跨结构工作

| 任务 | 入口 |
| --- | --- |
| 传递给定的项、公式或模型理论 | [Embedding](Embedding/README.md)、[ProjectEmbedding](ProjectEmbedding.lean)、[ProjectElementary](ProjectElementary.lean) 与 [ProjectLevy](ProjectLevy.lean) |
| 在内部秩层反射有限公式 | [Reflection](Reflection/README.md) 和 [有限公式反射导览](LevyReflection/README.md)中的 [Bounded](LevyReflection/Bounded.lean)。构造共同小壳见 [PredicateHull](LevyReflection/PredicateHull.lean)，判断共尾图的初等性见 [Gaifman](LevyReflection/Gaifman.lean)。 |
| 处理可数性与见证选择 | [Countable](Countable.lean)、[CountableGround](CountableGround.lean)、[DependentChoice](DependentChoice.lean) 与 [ClassChoice](ClassChoice.lean)。分别核对外部枚举、内部函数图及选择假设。 |
| 搬运模型图 | [Images](Images/README.md)、[Relations](Relations/README.md)、[DirectedSystem](DirectedSystem/README.md)、[ReducedPower](ReducedPower/README.md) |
| 在模型中计算类型和真值 | [Truth](Truth/README.md)、[Types](Types/README.md)、[EM](EM/README.md)、[Game](Game/README.md)、[Demand](Demand/README.md)、[Source](Source/README.md) |

## 非标准自然数与截面

[StandardCut/Numeral](Nonstandard/StandardCut/Numeral.lean) 和 [Spill](Nonstandard/StandardCut/Spill.lean) 处理标准数码与溢流。[Arithmetic/Reduct](Nonstandard/Arithmetic/Reduct.lean) 将内部 $\omega$ 读成算术结构，[PA](Nonstandard/Arithmetic/PA.lean) 验证其算术理论。[Trace](Nonstandard/Arithmetic/Trace.lean) 与 [Tennenbaum](Nonstandard/Arithmetic/Tennenbaum.lean) 分析标准迹和运算的可计算性。一般截面的工具另见 [CutSpill](../Nonstandard/CutSpill.lean)。

## 进一步应用

[OmegaLogic](OmegaLogic/README.md) 讨论力迫后的秩层满足与后承。[Multiverse](Multiverse/README.md) 讨论观察者、世界码和复宇宙公理。引用时要区分观察背景的真值、被观察模型的真值和宿主层的模型存在性。
