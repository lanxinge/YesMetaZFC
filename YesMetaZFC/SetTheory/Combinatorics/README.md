# 模有限组合与基数特征

[集合论](../README.md) · [组合论入口](../Combinatorics.lean) · [滤子](../Filter/README.md) · [拓扑应用](../Topology/README.md)

本目录的 AD 指 almost disjoint，即几乎不交。决定性公理见[描述集合论](../Descriptive/README.md)。各项定义在背景模型内部解释，尤其是有限误差、无限子族、编号和选择函数。

## 几乎不交族与有限块

1. [FiniteError](FiniteError.lean) 和 [FinitePreimage](FinitePreimage.lean) 处理模有限包含与单射原像。[CountableAD](CountableAD.lean) 构造可数族，[BinaryAlmostDisjoint](BinaryAlmostDisjoint.lean) 使用二叉前缀，[ADDisjointify](ADDisjointify.lean) 从一列中逐项剥离早先成员。
2. [ADMaximal](ADMaximal.lean) 在指定载体内讨论极大性。将 MAD 族限制到无限自然数子集时，查 [MadRestriction](MadRestriction.lean) 的条件。
3. [BlockSequence](BlockSequence.lean) 和 [BlockWidth](BlockWidth.lean) 定义块列、指标迹与宽度理想。[BlockAvoidance](BlockAvoidance.lean)、[BlockDiagonal](BlockDiagonal.lean) 和 [BlockTraceDecision](BlockTraceDecision.lean) 分别处理有限避让、对角抽取和共同指标集。
4. [FinitePackets](FinitePackets.lean) 和 [PositivePackets](PositivePackets.lean) 将正性要求放到有限包上。需要单点时另查 [PointExtraction](PointExtraction.lean)。

## 从函数族到滤子

| 问题 | 源码与结论 |
| --- | --- |
| 无界、支配与正则性 | [Eventual](Eventual.lean)、[Bounding](Bounding.lean)、[Dominating](Dominating.lean) 及 [IncreasingScale](IncreasingScale.lean) |
| 分裂数与支配数 | [Splitting](Splitting.lean) 规定分裂族。[IntervalPartition](IntervalPartition.lean) 给出区间划分，[`ev_s_le_d_l`](SplittingDomination.lean) 构造 $\mathfrak s\le\mathfrak d$ 的见证。正集版本见 [PositiveSplitting](PositiveSplitting.lean)。 |
| 伪交、稠密开集与序列树 | [Pseudointersection](Pseudointersection.lean)、[PseudointersectionNumber](PseudointersectionNumber.lean)、[Distributivity](Distributivity.lean)、[TreeRecursion](TreeRecursion.lean) 和 [BranchAntichain](BranchAntichain.lean) |
| 超滤子的近相干性 | [UltrafilterProjection](UltrafilterProjection.lean)、[NearCoherence](NearCoherence.lean)、[NearCoherenceWitnesses](NearCoherenceWitnesses.lean)、[NearCoherenceSplitting](NearCoherenceSplitting.lean) |
| 按支配族递归构造滤子 | [CanjarStep](CanjarStep.lean) → [CanjarHistory](CanjarHistory.lean) → [CanjarBudget](CanjarBudget.lean) → [CanjarRun](CanjarRun.lean)。不等式应用见 [Mildenberger](Mildenberger.lean)。 |

## 纸面问题

[块归约](../../../markdown/MAD_BLOCK_REDUCTION.md)、[同时抽取](../../../markdown/MAD_SIMULTANEOUS_COLUMNS.md)、[列分裂](../../../markdown/MAD_COLUMN_SPLITTING.md) 和[增长速度](../../../markdown/MAD_SLOW_SPLITTING.md) 记录不同的组合问题。涉及奇异基数时另读[排程条件](../../../markdown/MAD_DEADLINE.md)及[内模型输入](../../../markdown/MAD_INNER_MODELS.md)。核对某一个推论时，还需对照该推论实际需要的输入与源码结论。
