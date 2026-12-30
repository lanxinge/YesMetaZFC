# Pmax 条件、加强与准备

[返回 Pmax](../README.md) · [准备偏序](../Prep/README.md) · [迭代](../Iteration/README.md) · [闭性与最大性](../Closure/README.md)

[ConditionOrder](ConditionOrder.lean) 定义 `Co_pmax_condition_d` 和 `Co_pmax_lt_d`。给定集合码 $p$ 时，前者提供实际传递载体、成员图、可数性、内部序数、理想和参数。后者记录把原条件连接到加强条件的迭代见证。

## 资格与加强

- [ConditionTheory](ConditionTheory.lean) 说明条件所用的 $\mathrm{ZFC}^{\circ}$ 和正则遗传片段。[ConditionNative](ConditionNative.lean) 从这些公理读出第一行的迭代数据。
- [IterabilityAbsolute](IterabilityAbsolute.lean) 编码可数坏历史。[ConditionAbsolute](ConditionAbsolute.lean) 比较共同 $HC$ 中同一条件码的资格，[OrderAbsolute](OrderAbsolute.lean) 比较一对条件码的加强关系。[ConditionSet](ConditionSet.lean) 收集实际条件和关系图。
- [OrderHistoryUnique](OrderHistoryUnique.lean) 比较共同传递历史，[OrderCompatible](OrderCompatible.lean) 处理复合加强时旧历史和尾腿的保留。

## 从原条件取得带参数加强

1. [LevyMAExtension](LevyMAExtension.lean) 与 [PreparationPrecipitous](PreparationPrecipitous.lean) 给出两步准备。检查大小壳是否使用同一滤子时看 [PreparationGeneric](PreparationGeneric.lean)，核对非平稳理想时看 [PreparationPrecipCollapse](PreparationPrecipCollapse.lean)。
2. [PreparationIterationLocal](PreparationIterationLocal.lean) 在准备扩张内构造局部下降秩与窗口覆盖。[PreparationArchive](PreparationArchive.lean) 恢复原历史的记录。
3. [FamilyPrepared](FamilyPrepared.lean) 的 `Co_prepared_q_d` 汇集加强见证和参数正确性。[FamilyBudget](FamilyBudget.lean) 的 `Co_family_budget_d` 固定所选 Woodin 坐标、树和测度资料。
4. 在 [FamilyBudget](FamilyBudget.lean) 中，已有这份资料并需要核对起始槽位时用 `co_pmax_prepare_budget_l`。从 Woodin 极限及上方可测基数直接取得严格加强时用 `co_pmax_prepare_lr_l`。

带指定见证的版本见 [WitnessPrepared](WitnessPrepared.lean)。原小偏序的力迫句如何给出 W2，见 [WitnessForceReflection](WitnessForceReflection.lean)。接着读 [WitnessDenseLR](../Closure/WitnessDenseLR.lean) 查看稠密集如何进入 $L(\mathbb R)$。
