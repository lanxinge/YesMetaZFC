# 内部主前缀序列

实际 ω 递归状态、逐项选择、一致性、整列名称比较、共尾尾段、融合及主性。

[总索引](../../../INDEX.md) · [上级目录](../README.md)

## 模块

按主题列出现有模块。原平铺文件名用于查阅合并前的记录。

| 当前文件 | 原平铺文件 | 内容 |
| --- | --- | --- |
| [Coherence.lean](Coherence.lean) | `IterationThreadSyntax.lean`、`IterationThreadStep.lean`、`IterationThread.lean`、`IterationThreadCoherence.lean` | 变动主前缀与商名称的内部递归状态。指定稠密集的变动前缀递归步。变动主前缀与稠密名称的实际内部 ω 序列。内部递归序列的全部前缀一致性 |
| [Comparison.lean](Comparison.lean) | `IterationThreadOrder.lean`、`IterationThreadComparison.lean` | 全部早期名称在同一旧偏序中的加强关系。任意早期名称的逐阶段比较不变量 |
| [Bounds.lean](Bounds.lean) | `IterationThreadBounds.lean` | 全部稠密选择名称的统一后期比较 |
| [Limit.lean](Limit.lean) | `IterationThreadLimit.lean` | 任意内部极限的实际主前缀序列 |
| [Fusion.lean](Fusion.lean) | `IterationThreadTail.lean`、`IterationThreadFusion.lean` | 实际主前缀序列的任意共尾尾段。实际递归序列的融合条件 |
| [Master.lean](Master.lean) | `IterationThreadRealization.lean`、`IterationThreadMaster.lean` | 实际融合对任意早期名称的完整尾部加强。实际融合条件的主性 |
| [Omega.lean](Omega.lean) | `IterationThreadOmega.lean` | 首个内部极限的自动主前缀序列 |
