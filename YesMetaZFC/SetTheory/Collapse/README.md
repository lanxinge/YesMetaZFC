# 模型内部的 Mostowski 坍塌

[集合论](../README.md) · [坍塌入口](../Collapse.lean) · [力迫中的坍缩](../../Model/Forcing/Collapse/README.md)

先判断关系是模型隶属在子集上的限制，还是由一个集合图给出的任意关系。前者主要使用 `Mc_*`，后者主要使用 `Wc_*`。任意良基关系允许不同点有相同前驱。需要双射时，要检查源的外延性。

## 隶属子结构

[Congruence](Congruence.lean) 建立递归取值的同余，[Uniqueness](Uniqueness.lean) 证明传递坍塌的唯一性。在 KPi 中，[Mostowski](Mostowski.lean) 的 `mc_quotient_l` 和 `mc_collapse_l` 分别处理商与外延情形。实际公式和参数沿图搬运见 [Transport](Transport.lean)。

已知传递参数或序数时，可直接查 [EmbeddingFixed](EmbeddingFixed.lean) 与 [OrdinalParameter](OrdinalParameter.lean)。要通过坍塌双射回拉大小界，见 [Cardinality](Cardinality.lean)。

## 由集合编码的关系

| 输入与任务 | 入口 |
| --- | --- |
| 关系的良基性、下降列 | [RelationSyntax](RelationSyntax.lean)、[RelationSequence](RelationSequence.lean)、[RelationLeastDescent](RelationLeastDescent.lean) |
| 有界值域上的良基递归 | [RelationEvaluationExistence](RelationEvaluationExistence.lean) 的 `wf_bounded_recursion_l` |
| 从局部取值图到坍塌 | [RelationExistence](RelationExistence.lean)、[RelationCongruence](RelationCongruence.lean)、[RelationMap](RelationMap.lean) |
| 有外延性时构造同构 | [RelationIso](RelationIso.lean) 的 `wc_iso_l`，以及 [RelationBounded](RelationBounded.lean) 的有界证书 |
| 需要秩和基数界 | [RelationRank](RelationRank.lean)、[RegularRank](RegularRank.lean)、[RelationEnumerationRank](RelationEnumerationRank.lean)、[RelationGap](RelationGap.lean) |

关系在模型内部良基与宿主层 `WellFounded` 分开使用。涉及实际外部下降或可达性时，应核对调用方如何取得该假设。
