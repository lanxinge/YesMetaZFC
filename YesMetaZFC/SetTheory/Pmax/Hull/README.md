# 带测度的扩壳与同步坍塌

[返回 Pmax](../README.md) · [纸面证明](../../../../markdown/PMAX_HULL.md) · [聚合模块](../Hull.lean)

比较两份坍塌中的投影时，需要追踪同一组参数、同一棵树和同一份实数编码。只要一棵树的投影，可从 [CollapsedProjection](CollapsedProjection.lean) 进入。若多个参数要共用一次坍塌，先看 [FamilyCollapse](FamilyCollapse.lean) 的 `mh_tree_family_hmem_l`。

| 问题 | 模块 |
| --- | --- |
| 源结构保留哪些公理 | [TransitiveKP](TransitiveKP.lean)、[WeakGround](WeakGround.lean)、[Sigma1Replacement](Sigma1Replacement.lean) 区分 KP、弱地模型证书和替代。 |
| 怎样确定共同的遗传片段 | [RegularCover](RegularCover.lean) 给出正则截面，[CandidateRoot](CandidateRoot.lean) 追踪其像。[HereditaryCollapse](HereditaryCollapse.lean) 与 [HereditaryPower](HereditaryPower.lean) 分别比较载体和幂集。 |
| 如何在坍塌前后读投影 | [ProjectionSyntax](ProjectionSyntax.lean) 编码前缀，[ProjectionSet](ProjectionSet.lean) 收集实际投影集合，[CollapsedAlphabet](CollapsedAlphabet.lean) 和 [CollapsedProjection](CollapsedProjection.lean) 比较字母表及投影。 |
| 投影如何限制高度 | [ProjectionRank](ProjectionRank.lean) 固定一个实数的前缀截面。[NonanalyticHeight](NonanalyticHeight.lean) 使用可数标号给出的解析表示检查高度界。 |
| 怎样接入树族与迭代 | [TreeFamily](TreeFamily.lean)、[MeasuredExtension](MeasuredExtension.lean) 处理树族与测度扩壳。[PartitionSequence](PartitionSequence.lean) 取得实际分割序列，[BranchCover](BranchCover.lean) 用分支界定阶段档案的传递载体。 |

使用投影的迭代参数版本见 [Parameter](../Parameter/README.md)。窗口覆盖和模型内部局部秩见 [Iteration](../Iteration/README.md)。
