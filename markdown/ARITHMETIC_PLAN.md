# 算术子库：功能边界、架构原则与扩展路线

当前算术子库的详细接口索引与来源说明见 [ARITHMETIC_STATUS.md](ARITHMETIC_STATUS.md)。本文档说明算术子库的架构边界、维护准则以及后续可选的扩展方向。

---

## 1. 已实现的功能契约

源代码位于 `YesMetaZFC/Logic/Arithmetic/` 与 `YesMetaZFC/Model/Arithmetic/`，将结论严格区分为四个层次：**宿主可执行计算**、**标准模型语义表示**、**任意（含非标准）模型内部总性**以及**对象理论一阶可推导性（`Derives`）**。

| 模块范围 | 已形式化的核心接口 | 数学边界说明 |
| --- | --- | --- |
| **$\mathrm{Q}$ 与 $\mathrm{PA}$ 基础** | 单排序四函数算术语言 $\{0, S, +, \times\}$、7 条 $\mathrm{Q}$ 公理、全公式 $\mathrm{PA}$ 归纳模式、基本算术代数与序关系的 `Derives` 推导、标准模型 `Nat` | 模型内部的归纳仅作用于实际一阶算术公式；标准模型导出的一致性是 Lean 元层结论，而非对象理论内部的自证一致性。 |
| **二阶算术 $\mathrm{Z}_2$ 与 $\mathrm{PA}$ 翻译** | “数 + 集”双排序签名、完整二阶理解模式、集合归纳、全公式归纳推导、标准模型、$\mathrm{PA} \to \mathrm{Z}_2$ 推导翻译与 $\mathrm{Z}_2 \to \mathrm{PA}$ 数域模型约化 | 支持带任意有限数/集混合参数；$\mathrm{Z}_2$ 采用多排序一阶（Henkin）语义，不宣称 Full 二阶完备性或 $\mathrm{Z}_2$ 对 $\mathrm{PA}$ 的保守性。 |
| **RCA₀ 的最小扩张与一阶保守性** | 任意 IΣ₁ 数域都能扩张为 RCA₀。给定非空旧集族时，带参数 Σ⁰₁ 归纳刻画扩张存在性，正反可定义集构成最小扩张。 | 保守性允许自由数变量、有限局部假设和任意共同的附加纯数公理。[最小性](../YesMetaZFC/Model/Arithmetic/RCA0/DeltaMinimality.lean) · [推导](../YesMetaZFC/Model/Arithmetic/RCA0/Conservativity.lean) |
| **ACA₀ 与单射值域** | RCA₀ 加单射值域公理推出 Σ⁰₁ 理解，从而与 ACA₀ 具有相同的 Hilbert 推导。 | 模型等价覆盖非标准数域，推导等价保留自由数、集变量与有限局部假设。[单射值域](../YesMetaZFC/Model/Arithmetic/ACA0/RangeComprehension.lean) |
| **内部算术与有限序列编码** | 线性全序、可定义非空类最小元、带余除法、平方分层配对、有限截段统一上界、正公共倍数、Gödel $\beta$-函数读取与任意内部有限长度可定义序列的编码 | 所有序列长度、模数、上界与见证均为模型内部元素（不偷换为宿主 `Nat` 或 `List`）；$\mathrm{PA}$ 算术公式与 $\mathrm{Z}_2$ 混合公式分别提供对应实例。 |
| **原始递归程序与可证总性** | 七构造子原始递归程序 `code_m`、图公式编译、$\beta$-有限计算历史、任意 $\mathrm{PA}$ 模型内部总性与唯一性、标准数码表示、$\mathrm{PA}$ 可推导总性及 $\mathrm{Z}_2$ 内部全函数集合图 | 针对每个外部给定的原始递归程序证明其在对象理论内部对全体输入总且唯一（并非在 $\mathrm{PA}$ 内部构造针对非标准程序码的万能求值器）。 |

---

## 2. 核心设计决策

1. **按最小理论强度分层下探**：
   - 外部数码的具体加、乘与不等式计算仅需 Robinson 算术 $\mathrm{Q}$；
   - 纯算术公式的数学归纳、带余除法、平方分层配对、$\beta$-函数编码与原始递归程序总性全部下探至一阶 $\mathrm{PA}$；
   - 仅当公式携带集合参数或需要在模型集域中构造全函数集合图时，才使用二阶算术 $\mathrm{Z}_2$。
2. **无 `noncomputable` 的关系式模型接口**：
   - 在任意抽象算术模型上，配对与左右反配对投影均采用关系接口（`Pairing.graph_l`、`left_l`、`right_l`）配合存在唯一性定理，不在 `Type` 层调用 `Classical.choose` 构造不可计算的模型函数。
3. **统一逻辑底座复用**：
   - 直接复用项目顶层的类型化一阶 AST、变量替换、Hilbert 推导核 `Derives`、可靠性与 Henkin 强完备性，不维护第二套平行的逻辑内核。
   - 可选的 `Provability` 模块通过对**所有一阶模型**上已证的语义结论调用一阶完备性定理来导出 `Derives`，绝不将标准模型 `Nat` 上的真值非法当作一阶可证性。

---

## 3. 维护与扩展验收准则

在维护或扩展算术子库时，遵循仓库统一工程规范（详见 [AGENTS.md](AGENTS.md)、[ProofNaming.md](ProofNaming.md) 与 [ENGINEERING.md](ENGINEERING.md)）：

1. **严格核对声明契约**：明确区分理论（$\mathrm{Q}/\mathrm{PA}/\mathrm{Z}_2$）、变量排序、束缚/自由上下文、合法输入 guard（如除数非零 $d \neq 0$）以及模型内部自然数与宿主 `Nat`；不把宿主外部谓词直接喂给对象理论的归纳模式。
2. **遵守命名与规模红线**：宿主数据与计算函数使用 `_l` 后缀，语法、元理论与对象推导使用 `_m` 后缀；单文件严格控制在 2,000 行以内，不引入 `sorry`、自定义公理或 `noncomputable` 数据实例。
3. **全源构建验证**：任何改动均需通过 `python scripts/lean_cache.py build --native` 全源检查（自动覆盖所有核心模块及可选的 `Provability` 模块）。

---

## 4. 后续可选扩展方向

- **WKL₀ 的逆向等价**已有标准数域上与 Σ⁰₁ 分离、Cantor 柱覆盖紧致性的模型等价。后续可将这两条反向推导推广到允许非标准数域的对象理论，并明确所需的归纳片段。[Σ⁰₁ 分离](../YesMetaZFC/Model/Arithmetic/RCA0/SeparationScheme.lean) · [Cantor 紧致性](../YesMetaZFC/Model/Arithmetic/RCA0/CantorSentence.lean)
- **算术层面的语法编码与不完备性**：在 $\mathrm{Q}$ / $\mathrm{PA}$ 内部直接接入公式编码、代入与可证明性谓词，建立算术理论自身的不动点引理与哥德尔不完备定理（与当前集合论层面的 `PureRosser` / `PureSecondIncompleteness` 形成对照）。
- **外部 Mathlib 互操作桥**：在独立的外部适配工程中建立本库七构造子原始递归程序 `code_m` 与 Mathlib `Nat.Primrec` 的等价桥接，同时保持本核心仓库的零外部依赖特性。
