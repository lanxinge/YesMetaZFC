# 传递关系源模型（`Model/SetTheory/Source`）

[返回模型论总览](../../README.md) · [返回内部模型总览](../Internal/README.md)

本目录在 $\mathrm{ZF}$ / $\mathrm{ZFC}$ 下形式化具有良好闭包性质的**内部传递源模型（Source Models）**（如正则 $H(\chi)$、极限秩层 $V_\delta$ 及其可数传递初等坍塌壳），提供源内部的全公式分离、小定义域收集与统一化、有限序列空间保持、相对秩层装配及树枝绝对性。

---

## 模块职责与阅读顺序

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Basic.lean](Basic.lean) & [Elementary.lean](Elementary.lean) | 宿主对象语言（Project AST）定义原子的消去展开，以及利用源模型的完整内部初等性保持宿主公式并回拉存在见证（`selem_source_l`、`selem_witness_l`）。 |
| [Theory.lean](Theory.lean) & [BinaryRelation.lean](BinaryRelation.lean) | 源模型内部的基本集合代数运算、有界关系选择、全体内部公式码的分离模式，以及任意内部二元程序在源模型上的关系真值图。 |
| [CollectionBasis.lean](CollectionBasis.lean) & [ClosureSyntax.lean](ClosureSyntax.lean) | 源模型内部的小集合编号、函数图编号、**小定义域收集（Collection）与小定义域统一化（Uniformization）**，以及有限序列空间在源模型与后继超幂模型中的保持。 |
| [FinitePartial.lean](FinitePartial.lean) & [Relation.lean](Relation.lean) | 证明源模型包含背景中所有取值于源的内部有限函数与有限部分图；提供源内函数族的逐点求值、有界分离族函数图与坐标重排图。 |
| [Cantor.lean](Cantor.lean) | 源模型内部的 Cantor–Bernstein 双射构造（无需跳出源模型）。 |
| [Presentation.lean](Presentation.lean) | **`sc_presentation_l`** 与 **`sc_h_collapse_l`**：源模型内部小外延良基关系的 Mostowski 传递坍塌闭包、求值图还原及跨源传递子模型编码识别。 |
| [RankClosure.lean](RankClosure.lean) & [RankSizeInitial.lean](RankSizeInitial.lean) | 严格相对秩段的集合代数与相对累积层级 `sc_hierarchy_iff_l`；源内部的不可数共尾性、相对幂集闭包与原始强不可达基数的内部刻画（`Sc_inaccessible_d`）。 |
| [InaccessibleSyntax.lean](InaccessibleSyntax.lean) | 任意集合载体上的公式相对化与内部强不可达性の一阶公式表达。 |
| [OmegaClosed.lean](OmegaClosed.lean) | 源内部传递包络、外部下降链向源内的反射，以及具有枝反射（branch reflection）性质的源模型上可定义良基关系的良基性保持。 |
| [Field.lean](Field.lean) & [Transport.lean](Transport.lean) | 初等源内部的子集布尔代数、限制超滤，以及不同源模型之间函数代表与真值集合的搬运。 |
