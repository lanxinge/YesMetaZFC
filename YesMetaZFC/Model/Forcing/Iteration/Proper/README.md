# 完整 proper 迭代引理

固定前缀主加强、内部区间复合、后继与极限、超限归纳及全阶段保持装配。

[总索引](../../INDEX.md) · [上级目录](../README.md)

## 子目录

| 目录 | 职责 |
| --- | --- |
| [Model](Model/README.md) | 条件支撑、稠密枚举、实际辅助图、共同 N 与 proper 原公式规则。 |
| [Prefix](Prefix/README.md) | 旧商名称在变动主前缀下的比较、后继保持及极限还原。 |
| [Thread](Thread/README.md) | 实际 ω 递归状态、逐项选择、一致性、整列名称比较、共尾尾段、融合及主性。 |

## 模块

按主题列出现有模块。原平铺文件名用于查阅合并前的记录。

| 当前文件 | 原平铺文件 | 内容 |
| --- | --- | --- |
| [Lemma.lean](Lemma.lean) | `IterationProperLemma.lean` | proper 迭代引理的内部命题与区间复合 |
| [Natural.lean](Natural.lean) | `IterationProperNatural.lean` | 内部有限阶段的完整区间迭代引理 |
| [Induction.lean](Induction.lean) | `IterationProperLimit.lean`、`IterationProperInduction.lean` | 任意内部极限的完整 proper 区间步骤。任意内部序数上的完整 proper 区间迭代引理 |
| [Successor.lean](Successor.lean) | `IterationMaster.lean`、`IterationProperSuccessor.lean` | 坐标后继的固定前缀主条件。proper 后继的固定前缀主加强 |
| [SuccessorGeneric.lean](SuccessorGeneric.lean) | `IterationSuccessorGeneric.lean` | proper 迭代引理的完整相邻后继结论 |
| [Preservation.lean](Preservation.lean) | `IterationProperGround.lean`、`IterationProper.lean` | 零前缀的迭代引理给出旧条件的真实主加强。任意内部长度的可数支撑 proper 保持 |
| [Extension.lean](Extension.lean) | `IterationProperPreservation.lean` | 可数支撑迭代的 ZFC、ω₁ 与旧可数性保持 |
| [Dense.lean](Dense.lean) | `IterationProperDense.lean` | 已证明迭代区间的稠密主加强 |
| [Omega.lean](Omega.lean) | `IterationProperOmega.lean` | 首个内部极限的完整 proper 区间迭代引理 |
