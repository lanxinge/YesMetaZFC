# 前缀商名称

阶段包含、商偏序名称、见证选择、前缀投影、尾部比较和稠密名称。

[总索引](../../INDEX.md) · [上级目录](../README.md)

## 模块

按主题列出现有模块。原平铺文件名用于查阅合并前的记录。

| 当前文件 | 原平铺文件 | 内容 |
| --- | --- | --- |
| [Quotient.lean](Quotient.lean) | `IterationQuotient.lean` | 任意阶段在指定前缀泛型下的旧条件名称 |
| [ProjectionName.lean](ProjectionName.lean) | `IterationProjectionName.lean` | 旧条件名称的前缀投影 |
| [Inclusion.lean](Inclusion.lean) | `IterationNames.lean` | 实际阶段包含下不改写名称 |
| [Generic.lean](Generic.lean) | `InternalGenericName.lean` | 实际泛型滤子的内部名称 |
| [QuotientOrder.lean](QuotientOrder.lean) | `IterationGenericName.lean`、`IterationQuotientOrder.lean` | 沿阶段包含保持名称被泛型接受。任意阶段商名称的实际尾部加强 |
| [QuotientComparison.lean](QuotientComparison.lean) | `IterationQuotientComparison.lean` | 商名称的加强与实际尾部比较 |
| [QuotientTransfer.lean](QuotientTransfer.lean) | `IterationQuotientEntry.lean`、`IterationQuotientTransfer.lean` | 前缀被接受后进入新阶段商偏序。变动前缀时的商成员与实际尾部比较 |
| [Bounded.lean](Bounded.lean) | `IterationBounded.lean` | 坐标阶段包含保持原有界力迫 |
| [Dense.lean](Dense.lean) | `InternalDenseProjection.lean`、`IterationDense.lean` | 稠密集向前段的投影及内部见证。同一内部模型中的稠密前缀见证 |
| [DenseName.lean](DenseName.lean) | `IterationDenseName.lean` | 指定稠密集中的商条件名称 |
| [Representation.lean](Representation.lean) | `IterationRepresentation.lean` | 给定坐标后继的实际重编码图 |
| [Witness.lean](Witness.lean) | `IterationWitness.lean` | 固定前缀的后继见证装配 |
| [NameOrder.lean](NameOrder.lean) | `IterationSelection.lean`、`IterationNameOrder.lean` | 随前缀泛型变化的后继坐标。商条件名称以下的后继尾部 |
