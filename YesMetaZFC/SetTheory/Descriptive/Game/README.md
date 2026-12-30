# 博弈与策略

[上级导览](../README.md)

| 模块 | 数学内容 |
| --- | --- |
| [ADPlus](ADPlus.lean) 和 [ADPlusCriteria](ADPlusCriteria.lean) | AD⁺ 的闭句、三项条件及其与原 AD 的关系。`Axioms.ad_plus_dc` 为原闭句与完整 DC 的合取 |
| [Alternating](Alternating.lean) 和 [AnswerContinuity](AnswerContinuity.lean) | 比较博弈的两方应答，连续性与先手的前缀增益 |
| [Closed](Closed.lean) | 闭集的规范前缀树表示 |
| [ClosedDeterminacy](ClosedDeterminacy.lean) | 首次违规者输的闭收益集合；首次违规的唯一性及玩家 II 违规后的吸收；首次违规收益的完整一阶表示；全部有限轮均合法的内部历史树 |
| [Contraction](Contraction.lean) | 通过模型内部的逐位稳定值求解递缩方程 |
| [EvenSchedule](EvenSchedule.lean) | 固定偶数时序的策略 |
| [FirstViolationMonotone](FirstViolationMonotone.lean) | 非法对局总有内部最早违规；只放宽本方合法步时的闭收益单调性 |
| [GameAttemptRank](GameAttemptRank.lean) | 获胜策略在合法有限历史上的实际后继；原获胜策略的有限历史控制集合；II 获胜策略的合法尝试树有实际序数秩 |
| [GameShift](GameShift.lean) | 自然数博弈、策略与获胜；AD 的原一阶句子；内部回合在后继处换手；插入一手后换手的实际策略 |
| [GameStrategyProjection](GameStrategyProjection.lean) | 只在本方回合定义的实际策略；只定义在本方回合的策略全域化；本方回合策略到固定时序策略 |
| [GameWitness](GameWitness.lean) | 全部有限局面的规范自然数编号；自然数博弈的全部策略由实数编码；博弈基础数据的有界识别；只量化实数及有限局面的有界决定性公式 |
| [RealDependentChoice](RealDependentChoice.lean) | 实数依赖选择的闭句、同实数模型之间的下传及在 [L(A, ℝ) 中的提升](../../InnerModel/Relative/LarChoice.lean) |
| [WadgeBound](WadgeBound.lean) 和 [WadgeComparison](WadgeComparison.lean) | 指定实数集的 Wadge 比较和可用序数界 |
