# 内部初等嵌入与解释传输（`Model/SetTheory/Embedding`）

[返回模型论总览](../../README.md) · [返回内部模型总览](../Internal/README.md)

本目录在集合论模型内部形式化两个集合结构码之间的初等嵌入图（`Smap_d`）、初等子模型迹、带额外集合谓词的初等性（用于 Woodin 基数与扩展器），以及完整初等嵌入的有限尝试树。

---

## 模块职责与阅读顺序

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Elementary.lean](Elementary.lean) & [ElementarySyntax.lean](ElementarySyntax.lean) | 模型内部结构码之间的初等映射 `Smap_d`（对全体内部公式码与完整赋值保持真值）、恒等与复合律、内部子结构初等性及内部编码理论的模型性保持。 |
| [ElementaryTrace.lean](ElementaryTrace.lean) | **`selem_hull_l`**、**`selem_hull_bound_l`**、**`selem_hull_collapse_l`**、**`selem_club_hull_l`**：从内部 Skolem 闭包构造包含指定可数（或 $\kappa$-小）种子的内部初等子模型、接合 Mostowski 传递坍塌并生成指定内部 club 中的可数初等模型。 |
| [Range.lean](Range.lean) & [Theory.lean](Theory.lean) | 内部初等映射的复合、同一初等像在不同结构呈现间的初等性传递，以及关系初等图对所属结构完整内部理论的保持。 |
| [RankFixed.lean](RankFixed.lean) | 内部初等嵌入在序数与自然数上的基本性质：逐点固定内部自然数 $n \in \omega$、搬运有限函数、在序数上不下降（$j(\alpha) \ge \alpha$），以及从初等像中逐元素回收内部可数集合。 |
| [PredicateTrace.lean](PredicateTrace.lean) & [Relative.lean](Relative.lean) | 带额外集合谓词 $A$ 的内部初等嵌入 $j : (M, \in, A \cap M) \prec (N, \in, A' \cap N)$（直接服务于 Woodin 基数的 $A$-strong 定义），以及从带谓词内部初等图回拉宿主集合论公式的真值。 |
| [Reflect.lean](Reflect.lean) | 隶属满单射嵌入对集合结构码之间完整内部初等图的正向保持与反向反射。 |
| [AttemptRelative.lean](AttemptRelative.lean) | 完整初等嵌入的有限部分图尝试节点、尝试树分支解码以及利用有限真值证书对全体内部公式初等性的等价核验（供迭代树返回定理的联合尝试树调用）。 |
