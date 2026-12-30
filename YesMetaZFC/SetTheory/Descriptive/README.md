# 描述集合论与博弈

[集合论导览](../README.md) · [聚合入口](../Descriptive.lean) · [大基数下的决定性](../LargeCardinal/Determinacy/README.md)

实数、有限列、树和策略均按模型内部的集合解释。先选定实数域和有限列编码，再使用相应的投影、博弈或点类接口。各项结果的 ZF、ZFC、决定性或选择前提应按具体声明分别读取。

## 空间、树与点类

| 路线 | 入口 |
| --- | --- |
| Baire 和 Cantor 空间 | [拓扑](Topology/README.md)、[实数对](RealPair/README.md) 与[关系编码](Coding/README.md) |
| 用树表示实数集 | [树和投影](Tree/README.md)、[正规形](Normal/README.md) 与[解析集](Analytic/README.md) |
| 分离与完美集 | [Borel 码](Borel/README.md)、[完美集](Perfect/README.md)、[Suslin 定理](Analytic/Suslin.lean) 和[相对版本](Projective/Strict.lean) |
| 射影层级与对角论证 | [Projective](Projective/README.md) 与 [`us_diagonal_l`](Projective/Strict.lean) |
| 泛 Baire 集及其强迫读法 | [UniversallyBaire](UniversallyBaire.lean) 定义 `Ub_top_d` 和 `Gamma_infty_d`，[FilterReading](FilterReading.lean) 给出从滤子连续读取实数的构造。需要这些模块时按文件导入。 |

## 从策略到 AD⁺

1. [Game](Game/README.md) 处理内部局面、获胜策略和决定性。策略的实数编码见 [GameWitness](Game/GameWitness.lean)，闭博弈见 [ClosedDeterminacy](Game/ClosedDeterminacy.lean)，深度调度见 [Demand](Demand/README.md)。
2. [ADPlusCriteria](Game/ADPlusCriteria.lean) 给出 `ad_plus_iff_l`。应分别检查实数上的依赖选择、各实数集的无穷 Borel 码和小于 $\Theta$ 的序数着法博弈。完整 DC 与 AD⁺ 合取的读法见 [`ad_plus_dc_axiom_sat_l`](Game/ADPlus.lean)。
3. [Scale/LeastPrefix](Scale/LeastPrefix.lean) 从最左分支取有限前缀，[RealQuery](Scale/RealQuery.lean) 将比较变成实数查询，[Convergence](Scale/Convergence.lean) 验证收敛性质。在 AD 与依赖选择等前提下，[`ss_plus_l`](Scale/Semiscale.lean) 把正反两侧的半尺度转成码和策略。
4. [OrdinalGame/Suslin](OrdinalGame/Suslin.lean) 和 [Reading](OrdinalGame/Reading.lean) 读取截面的良基性，[Strategy](OrdinalGame/Strategy.lean) 消去辅助标号。[Preimage](OrdinalGame/Preimage.lean) 的 `os_games_l` 处理连续原像博弈。
5. [Selection](Selection/Clique.lean) 从部分解出发，经过[核的删点](Selection/Kernel.lean)与[稳定性](Selection/Stability.lean)，在[可数要求下实现](Selection/Realization.lean)这些解。[Partition](Partition/Homogeneous.lean) 处理固定指数分割，截面秩和应答表见 [SectionRank](Partition/SectionRank.lean)、[AnswerTable](Partition/AnswerTable.lean)。

要从 Woodin 序列和上方可测基数出发证明相对内模型满足 AD⁺ 与 DC，使用 [LRealPlus](../LargeCardinal/Determinacy/LRealPlus.lean)。仅从实数 DC 推出该内模型的完整 DC，见 [LarDC](../InnerModel/Relative/LarDC.lean)。
