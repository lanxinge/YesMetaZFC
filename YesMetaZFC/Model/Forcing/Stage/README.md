# 阶段完全嵌入

完全嵌入、复合、名称搬运、原子对应、泛型回拉及扩张嵌入。

[总索引](../INDEX.md)

## 子目录

| 目录 | 职责 |
| --- | --- |
| [Atomic](Atomic/README.md) | 完全嵌入下等号力迫的正向保持与反射。 |
| [NameMap](NameMap/README.md) | 真实内部搬运图的规格、存在、唯一性、复合和恒等。 |

## 模块

按主题列出现有模块。原平铺文件名用于查阅合并前的记录。

| 当前文件 | 原平铺文件 | 内容 |
| --- | --- | --- |
| [Embedding.lean](Embedding.lean) | `StageEmbedding.lean` | 内部阶段嵌入与极大反链 |
| [Transport.lean](Transport.lean) | `OrderTransport.lean` | 内部偏序的可定义重编码 |
| [Composition.lean](Composition.lean) | `StageComposition.lean` | 阶段完全嵌入的内部复合 |
| [CCC.lean](CCC.lean) | `StageCCC.lean` | CCC 沿实际满阶段嵌入搬运 |
| [Names.lean](Names.lean) | `StageNames.lean` | 阶段完全嵌入的名称搬运 |
| [Reduction.lean](Reduction.lean) | `StageReduction.lean` | 完全嵌入的约减公式与受限加强 |
| [Generic.lean](Generic.lean) | `StageGeneric.lean` | 完全嵌入下泛型滤子的回拉 |
| [Extension.lean](Extension.lean) | `StageExtension.lean` | 阶段泛型扩张之间的实际嵌入 |
| [AntichainChoice.lean](AntichainChoice.lean) | — | 模型内部的极大反链选择 |
| [AntichainDense.lean](AntichainDense.lean) | — | 正锥内稠密集的实际极大反链 |
| [AntichainRefine.lean](AntichainRefine.lean) | — | 稠密细化保留原反链的大小 |
