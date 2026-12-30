# 正次数超幂、理论表与移位

[扩展器导览](../README.md) · [次数迭代](../../Iteration/Degree/README.md) · [谓词 Jensen 层](../../../InnerModel/Jensen/README.md)

这里比较有限次数超幂。先确定手中的资料是代表名与取值、已经坍塌的商，还是带次数和理论表的作用。三种输入分别从 [`Eu_base_d`](Values.lean)、[`Eu_quot_d`](Quotient.lean) 和 [`Eu_action_d`](Action.lean) 进入。

## 由名字得到真值

1. [Names](Names.lean) 与 [FiniteSupport](FiniteSupport.lean) 描述名字和有限支撑。[Quotient](Quotient.lean) 读取目标的真实谓词，[Predicate](Predicate.lean) 计算可定义截面。
2. [`Eu_quot_d.los_l`](Los.lean) 给出带谓词的一级真值对应。纯语言的低级公式见 [PureLos](PureLos.lean)。两者的公式范围和可用名字要分别核对。
3. [Master](Master.lean) 处理完整理论表。[LowerInduction](LowerInduction.lean)、[LowerDegrees](LowerDegrees.lean) 回收低级投射和理论行。需要从某一行上推时，查 [PairResult](PairResult.lean) 的 `Eu_action_d.successor_l`。
4. 单个表项的阶段判定见 [StageTruth](StageTruth.lean) 和 [StageEquivalence](StageEquivalence.lean)。需要将所有输入压回一个阶段时，还要检查 [StageSupport](StageSupport.lean) 与 [StageLocalization](StageLocalization.lean) 的支撑条件。

## 比较商与复制

| 目的 | 入口与边界 |
| --- | --- |
| 从零次商比较正次数商 | [Factor](Factor.lean) 构造有界初等因子，[`Eu_quot_d.compare_l`](LowPart.lean) 给出低层的固定性。 |
| 判断两个次数的投射是否相同 | [`Eu_factor_d.projection_l`](ProjectumAgreement.lean) 计算共同截点。识别目标投射时需读出生成条件。较高次数的结论见 [DegreeProjection](DegreeProjection.lean)。 |
| 查询目标中的子集 | [WeakSubsets](WeakSubsets.lean) 讨论弱可顺从性，[DifferentBounds](DifferentBounds.lean) 给出不同界下的分离见证。 |
| 搬运名字并比较两张表 | [ShiftSource](ShiftSource.lean) 规定移位的输入，[ShiftTruth](ShiftTruth.lean) 比较测度测试，[ShiftMap](ShiftMap.lean) 构造商上的图，[ShiftStep](ShiftStep.lean) 在方块和表的假设下恢复次数条件。 |

把一次移位接入迭代区间，见 [Degree/ShiftSuccessor](../../Iteration/Degree/ShiftSuccessor.lean)。纸面说明见[有限次数超幂](../../../../../markdown/MS_DEGREE_ULTRAPOWER.md)和[移位](../../../../../markdown/MS_DEGREE_SHIFT.md)。
