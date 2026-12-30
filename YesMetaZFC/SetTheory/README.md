# 集合论源码导览

[主库源码地图](../README.md) · [集合论聚合入口](../SetTheory.lean) · [模型语义](../Model/SetTheory/README.md) · [数学 DSL](../Tactic/README.md)

这里的集合通常是背景隶属结构的成员。说“存在函数”时要区分宿主函数和模型中的函数图。谈论可数性、良序、幂集及真值时，先固定模型、自然数集和有序对解释。跨模型使用的外部良基性、单射或初等图须从具体定理核对。

## 选择理论与公式

| 需求 | 入口 |
| --- | --- |
| 确定对象理论 | [语言](Language.lean)、[理论](Theory/Basic.lean)、[公理的公共部分](Axioms/Common.lean)。按需查 [Z](Axioms/Z.lean)、[KP](Axioms/KP.lean)、[完整公式隶属归纳](Axioms/KPInduction.lean)、[ZF](Axioms/ZF.lean)、[ZFC](Axioms/ZFC.lean)、[ZFC⁻](Axioms/ZFCMinus.lean) 与 [DC](Axioms/DependentChoice.lean)。 |
| 组合公式、类或模式 | [定义原子与 Project](Definitional/README.md) 说明何时导入定义审计。可构造公理见 [Constructible](Axioms/Constructible.lean)。 |
| 在 KP 中给出有界操作与见证 | [Kuratowski](KP/Kuratowski.lean)、[Natural](KP/Natural.lean)、[Finite](KP/Finite.lean)、[Ordinal](KP/Ordinal.lean)、[TransitiveInduction](KP/TransitiveInduction.lean)。一级存在式的矩阵、图和运算见 [Sigma1Matrix](KP/Sigma1Matrix.lean)、[Sigma1Graph](KP/Sigma1Graph.lean)、[Sigma1Operations](KP/Sigma1Operations.lean)。 |
| 在秩层中解释编码 | [平坦有序对](FlatPairing/Rank.lean)、[内部有限元组](FlatPairing/Finite.lean)、[结构码](FlatPairing/StructureSource.lean) 和[赋值更新](FlatPairing/AssignmentSource.lean)。选定的配对约定要与模型中的实际图一致。 |
| 从宿主定理取得模型读法 | [Shallow/Basis](Shallow/Basis.lean)、[Point](Shallow/Point.lean)、[Operations](Shallow/Operations.lean)、[Formula](Shallow/Formula.lean)。使用方式见[浅反射战术](../Tactic/Shallow/README.md)。 |

## 基础构造

- [分离](Separation.lean)、[收集](Collection.lean)、[累积层](Cumulative.lean)、[秩](CumulativeRank.lean) 与[最早见证层](CumulativeSelection.lean)是内部存在性证明的常用入口。
- [良基关系](WellFounded/Basic.lean)、[良基递归](WellFounded/Recursion.lean)、[秩函数](WellFounded/Rank.lean) 和 [Mostowski 坍塌](Collapse/README.md) 处理集合关系。力迫意义的坍缩另见 [Model/Forcing/Collapse](../Model/Forcing/Collapse/README.md)。
- [序数](Ord/README.md) 与[基数](Card/README.md) 分别给出递归、序型、共尾度和基数算术。使用选择时可区分[可数选择](CountableChoice.lean)、[依赖选择](DependentChoice.lean) 与[选择公理](Choice.lean)。
- [滤子](Filter/README.md) 与[理想](Ideal/README.md) 包含宿主层及模型内部的不同接口。内部布尔代数见 [Algebra](Boolean/Algebra.lean)、[完全同态](Boolean/CompleteHom.lean)、[主区间](Boolean/Interval.lean) 与[投影核](Boolean/ProjectionKernel.lean)。

## 专题

| 路线 | 从哪里开始 |
| --- | --- |
| 内模型与细结构 | [InnerModel](InnerModel/README.md) → [Jensen](InnerModel/Jensen/README.md) → [DoddJensen](InnerModel/DoddJensen/README.md) |
| 基数特征与几乎不交族 | [Combinatorics](Combinatorics/README.md)、[Topology](Topology/README.md) |
| 描述集合论、博弈与决定性 | [Descriptive](Descriptive/README.md)、[LargeCardinal/Determinacy](LargeCardinal/Determinacy/README.md) |
| 大基数与迭代 | [LargeCardinal](LargeCardinal/README.md)、[Extender](LargeCardinal/Extender/README.md)、[Iteration](LargeCardinal/Iteration/README.md) |
| 平稳塔与最大性 | [力迫](../Model/Forcing/INDEX.md) → [Stationary](Stationary/README.md) → [Pmax](Pmax/README.md) |

上述目录按数学任务分组。`import YesMetaZFC.SetTheory` 的具体导入由[入口文件](../SetTheory.lean)决定。Pmax 等独立分支可直接导入目标文件。
