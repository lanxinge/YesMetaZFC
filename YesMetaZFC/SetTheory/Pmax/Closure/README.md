# 从可数闭性到 Pmax 最大性

[返回 Pmax](../README.md) · [可数闭性的纸面证明](../../../../markdown/PMAX_CLOSURE.md) · [证明依赖图](../../../../markdown/PMAX_DAG.md)

本目录的终端声明以 $L(\mathbb R)$ 为地模型。使用 `co_pmax_zfc_lr_l`、`co_pmax_max_l` 或 `co_pmax_max_local_l` 时，须同时提供外部良基性和相应的大基数等假设，详见[总览](../README.md)。

## 由一条链取得下界

[InitialStageNative](InitialStageNative.lean) 由原链的实数码初始化。[ScheduledChainLimit](ScheduledChainLimit.lean) 处理调度和理想对齐。[DescendingLowerBoundLR](DescendingLowerBoundLR.lean) 用准备定理取得实际下界，并覆盖一般非增链。进入 [ForcingOrderLR](ForcingOrderLR.lean) 后，`co_pmax_forcing_lr_l` 在 $L(\mathbb R)$ 中给出实际偏序。扩张保留的遗传可数对象见 [ExtensionHC](ExtensionHC.lean)。

## 在泛型扩张中读回名字

| 任务 | 入口 |
| --- | --- |
| 覆盖所有可数高度 | [DenseHeight](DenseHeight.lean) 构造稠密集，[GenericHistory](GenericHistory.lean) 收集泛型中的共尾历史并追加末行。 |
| 让给定名字进入某个末行 | [NameRunLR](NameRunLR.lean) 在准备行中运行原名字，[NameRunClub](NameRunClub.lean) 给出闭点，[NameRunLowerBound](NameRunLowerBound.lean) 取得严格下界，[NameRunAbsorption](NameRunAbsorption.lean) 核对真实泛型取值。 |
| 识别真实理想 | [GenericIdealNull](GenericIdealNull.lean) 对零集构造避开的 club，[GenericIdealTrace](GenericIdealTrace.lean) 给出 `co_pmax_generic_ideal_lr_l`。 |
| 得到选择公理 | [CanonicalWellOrder](CanonicalWellOrder.lean) 和 [CriticalPairedAxiom](CriticalPairedAxiom.lean) 处理规范函数比较。[PowersetExtension](PowersetExtension.lean) 给出幂集参数和编码，[ExtensionChoice](ExtensionChoice.lean) 将结果组装成 ZFC 证书。 |

## 传递带参数的见证

[WitnessDense](WitnessDense.lean) 在给定条件下取得稠密性，[WitnessDenseLR](WitnessDenseLR.lean) 在原内模型中分离稠密集。[WitnessGeneric](WitnessGeneric.lean) 由实际泛型命中取得末行见证。[WitnessMaximality](WitnessMaximality.lean) 定义 `Co_pmax_max_d` 并证明显式名字界版本。

[WitnessForced](WitnessForced.lean) 的两条入口在参数解释的量词上有区别。`co_pmax_max_l` 从既定解释和力迫证据推出结论。`co_pmax_max_local_l` 先按力迫秩界选出解释，再给出相对于该解释的蕴涵。
