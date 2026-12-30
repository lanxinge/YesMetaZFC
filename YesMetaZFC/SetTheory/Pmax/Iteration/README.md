# Pmax 泛型迭代与外部良基性

[返回 Pmax](../README.md) · [迭代提升的纸面证明](../../../../markdown/PMAX_ITERATION_LIFT.md) · [理想商与超幂](../../Ideal/README.md)

这里沿理想的泛型超幂迭代条件模型。任意原关系历史、已经取得传递坍塌的阶段和背景中真实良基的整段历史是三个不同输入。检查终端定理时，优先读 [SmallModelIterability](SmallModelIterability.lean) 的 `il_small_history_wf_l`。它显式要求 `WellFounded M.mem` 和源结构的 [`Il_source_axiom_d`](LocalTheory.lean) 等证据。

## 后继与极限

| 任务 | 入口 |
| --- | --- |
| 后继商及箭头 | [SuccessorLos](SuccessorLos.lean) 给出内部 Łoś 方程，[SuccessorIdentityClass](SuccessorIdentityClass.lean) 从恒等类读取临界点与滤子。[RelationSuccessor](RelationSuccessor.lean) 处理原关系版本。 |
| 相同输入的唯一性 | [RelationSuccessorUnique](RelationSuccessorUnique.lean) 比较同一原滤子确定的传递后继，[RelationLimitUnique](RelationLimitUnique.lean) 比较共同前缀的传递极限和各入腿。 |
| 保留后续迭代所需资料 | [RelationLimit](RelationLimit.lean)、[RelationLimitBudget](RelationLimitBudget.lean) 处理极限和闭性。[TransitiveStage](TransitiveStage.lean) 读回良基双行的实际模型及迭代图。 |

## 从局部秩排除坏历史

1. [LocalTheory](LocalTheory.lean) 的 `il_source_theory_l` 将反射后的原句还原为弱地模型、局部秩和窗口覆盖。构造并传递局部秩见 [OrdinalWindow](OrdinalWindow.lean)。给定参数后，从 [WindowSeedCover](WindowSeedCover.lean) 取实际遗传片段。
2. [SuccessorHistoryWellFounded](SuccessorHistoryWellFounded.lean) 的 `il_lifted_successor_wf_l` 在良基前驱中构造下一步。由此 `il_lifted_first_bad_limit_l` 将首次外部失败限制到极限行。
3. [RelationHistoryArchiveForcing](RelationHistoryArchiveForcing.lean) 处理非零条件迫使坏历史的情形。禁止词、下降秩和小坍缩分别见 [RelationHistoryRankProgram](RelationHistoryRankProgram.lean) 与 [RelationHistoryHeightStage](RelationHistoryHeightStage.lean)。
4. [LimitExternalWellFounded](LimitExternalWellFounded.lean) 和 [ExternalIterability](ExternalIterability.lean) 处理极限与大根的整段历史。小模型的结论再用于[条件资格的绝对性](../Condition/IterabilityAbsolute.lean)。
