# 算术子库接口、设计边界与来源说明

[按文件查句法入口](../YesMetaZFC/Logic/Arithmetic/README.md) · [按模型与理论查结论](../YesMetaZFC/Model/Arithmetic/README.md)

本文档提供独立算术子库（$\mathrm{Q}$、$\mathrm{PA}$、$\mathrm{Z}_2$、内部有限序列编码与原始递归表示）的完整接口导航与技术边界说明。扩展规划与维护流程见 [ARITHMETIC_PLAN.md](ARITHMETIC_PLAN.md)，逻辑目录导览见 [YesMetaZFC/Logic/Arithmetic/README.md](../YesMetaZFC/Logic/Arithmetic/README.md)。

---

## 1. 模块分层与基本约定

- **两大核心入口**：
  - `YesMetaZFC.Logic.Arithmetic`：算术最小签名、$\mathrm{Q}/\mathrm{PA}/\mathrm{Z}_2$ 公理模式、一阶形式推导、$\mathrm{PA} \to \mathrm{Z}_2$ 翻译与原始递归关系图编译（纯句法层，不依赖 `Model`）。
  - `YesMetaZFC.Model.Arithmetic`：任意一阶模型语义、标准模型与元层一致性、模型内部配对与 $\beta$-序列编码、原始递归程序在任意模型中的总性及 $\mathrm{Z}_2$ 内部全函数图。
- **可选完备性导出模块**：`Model.Arithmetic.PA.Provability`、`Z2.Provability`、`PA.PairingProvability`、`PA.BetaProvability`、`Z2.BetaProvability`、`PrimitiveRecursive.Provability` 按需独立导入，不进入默认轻量入口。
- **零外部依赖**：所有模块均属于同一 `YesMetaZFC` Lake 库（使用根目录 `lean-toolchain` 固定的工具链），不依赖 Mathlib 或具体集合论模型（宿主层自然数平方根引理直接复用工具链自带的 `Init.Data.Nat.Sqrt.Lemmas`）。
- **显式参数传递**：以下表格省略公共命名空间前缀 `YesMetaZFC.`；所有结构与模型满足性假设均作为显式参数传入，不注册全局模型 typeclass。

---

## 2. 公理系统：$\mathrm{Q}$、$\mathrm{PA}$ 与二阶算术 $\mathrm{Z}_2$

| 命名空间 | 核心公开接口 | 数学内容与适用范围 |
| --- | --- | --- |
| `Logic.Arithmetic` | `signature_m`、`zero_m` / `succ_m` / `add_m` / `mul_m`、`numeral_m` | 单排序四函数算术语言 $\{0, S, +, \times\}$；外部自然数数码表示为有限后继链 $S^n(0)$。 |
| `Logic.Arithmetic.Q` | `theory_m`、`derives_m`、`numeral_add_m` / `numeral_mul_m` / `numeral_ne_m` | Robinson 算术 $\mathrm{Q}$ 的 7 条基础公理；在任意 $\mathrm{Q}$ 扩张理论和局部上下文中推导标准数码的加、乘与不等式。 |
| `Logic.Arithmetic.PA` | `theory_m`、`induction_derives_m` / `induction_rule_m` / `induction_term_m` | 一阶 Peano 算术 $\mathrm{PA}$：$\mathrm{Q}$ 加上所有带有限自由参数的算术公式数学归纳模式，以及加乘交换/结合/分配、消去与序关系的一阶 `Derives` 推导。 |
| `Model.Arithmetic` | `standard_m`、`q_models_m` / `pa_models_m`、`q_consistent_m` / `pa_consistent_m` | 宿主 `Nat` 构成的标准算术模型；结合一阶推导可靠性在 Lean 元层证明 $\mathrm{Q}$ 与 $\mathrm{PA}$ 的一致性。 |
| `Logic.Arithmetic.Robinson` | `template_m` | $\mathrm{Q}$ 与双排序 $\mathrm{Z}_2$ 共用的 7 条数域公理模板。 |
| `Logic.Arithmetic.Z2` | `theory_m`、`comprehension_derives_m`、`induction_derives_m` | “数 + 集合”双排序二阶算术 $\mathrm{Z}_2$：包含集合外延性、集合归纳公理与**完整理解模式（Comprehension）**，并从中推导出全公式归纳模式。 |
| `Model.Arithmetic.Z2` | `comprehension_m`、`induct_m`、`models_m` | 任意 $\mathrm{Z}_2$ 模型的理解与归纳语义接口，以及基于 `(Nat, Nat → Prop)` 的标准二阶算术模型。 |
| `Logic.Arithmetic.PA.Translation` | `formula_m`、`derives_m` | 将 $\mathrm{PA}$ 的全部项、公式、变量替换、量词绑定与一阶形式推导正向翻译为 $\mathrm{Z}_2$ 推导。 |
| `Model.Arithmetic.Z2` | `reduct_m`、`formula_sat_m`、`reduct_models_m` | 保留整个内部数域的 $\mathrm{Z}_2 \to \mathrm{PA}$ 模型约化及逐公式真值对应。 |

---

### IΣ₁ 数域与内部见证收集

任意 RCA₀ 模型的整个数域都满足一阶 IΣ₁。对带数和集参数的 Σ⁰₁ 公式，若每个 `i < K` 都有见证，就有模型内的统一数界 `B`，使每个 `i < K` 都有小于 `B` 的见证。`Collection.rca_derives_m` 给出每个收集闭句的 Hilbert 推导，`Collection.derives_m` 将所需公理降至 Robinson 数公理和带参数的 Σ⁰₁ 归纳。这里的 `K` 可以是非标准数。[数域约化](../YesMetaZFC/Model/Arithmetic/ISigma1/Reduct.lean) · [Σ⁰₁ 收集](../YesMetaZFC/Model/Arithmetic/RCA0/SigmaCollection.lean)

同一组弱公理下，由有界矩阵经合取、析取、数存在和有界全称生成的公式，均等价于单个数存在量词加有界矩阵。证明先在模型内为每个有界索引收集局部证书，再用一个数统一限制这些证书。[正规形](../YesMetaZFC/Model/Arithmetic/RCA0/NormalForm.lean)

### RCA₀ 的最小扩张与一阶保守性

给定数域及非空集族 `C`，允许有限个原数、集参数，同时以正存在公式定义成员与非成员。若原结构满足 Robinson 数公理及带参数的 Σ⁰₁ 归纳，这些可定义集便构成同数域上包含 `C` 的最小 RCA₀ 模型。`host_iff_m` 也给出反向判据。特别地，每个 IΣ₁ 数域都可以先配上唯一的空集，再取得这一扩张。[模型扩张](../YesMetaZFC/Model/Arithmetic/RCA0/DeltaExpansion.lean) · [存在性与最小性](../YesMetaZFC/Model/Arithmetic/RCA0/DeltaMinimality.lean)

`RCA0.relative_conservative_m` 证明，在两边同时加入任意一批纯数公理后，RCA₀ 与 IΣ₁ 仍有相同的一阶推导。公式可以含自由数变量和有限个局部假设。两边的比较使用同一个 Hilbert 推导核。[相对保守性](../YesMetaZFC/Model/Arithmetic/RCA0/Conservativity.lean)

从空集开始时，最小扩张中的集合恰好是自身及补集均可由一阶 Σ₁ 公式和有限个数参数定义的集合。若弱理论显式保留集合外延性，还可比较含自由集参数的算术矩阵：加入 Δ₁ 理解保持这类局部推导及其全称闭句。去掉外延性时，两个成员谓词都为空的不同标签给出反模型。允许无界集存在量词时，只含空集的模型已能分开两个理论。[一阶定义刻画](../YesMetaZFC/Model/Arithmetic/RCA0/DeltaDefinitions.lean) · [带参数保守性](../YesMetaZFC/Model/Arithmetic/RCA0/ParameterConservativity.lean) · [边界反例](../YesMetaZFC/Model/Arithmetic/RCA0/ParameterSeparation.lean)

### ACA₀ 的可定义集模型与保守性

`Logic.Arithmetic.ACA0.arith_m` 在双排序 AST 上判定公式是否只有数量词，保留集参数和集相等。对每个数域结构，`section_def_m` 证明带混合参数的算术截面仍可在原语言中用有限个数参数定义。若数域满足 PA，则 `models_m` 给出 ACA₀ 扩张，`least_m` 给出任意 ACA₀ 集域中对应集合的唯一表示，包括数域非标准的情形。[模型扩张](../YesMetaZFC/Model/Arithmetic/ACA0/Expansion.lean) · [最小性](../YesMetaZFC/Model/Arithmetic/ACA0/Minimality.lean)

按需导入 `YesMetaZFC.Model.Arithmetic.ACA0.Conservativity`。`conservative_m` 给出 ACA₀ 对 PA 的一阶保守性。`relative_conservative_m` 允许两侧增加同一批算术闭句公理，并保留公式原有的自由数变量和有限局部假设。[保守性](../YesMetaZFC/Model/Arithmetic/ACA0/Conservativity.lean)

### ACA₀ 中的弱 König 引理

`Tree.wkl_derives_m` 给出弱 König 引理在双排序 Hilbert 核中的推导。二叉词用根 1 和两个后继 $2a,2a+1$ 编码。`path_exists_m` 从每个内部长度都有树内步行，推出集域中存在一组方向位，其所有内部长度的前缀都留在树中。非标准长度也使用原数域的 β 码记录。[对象句](../YesMetaZFC/Logic/Arithmetic/ACA0/Tree.lean) · [路径与推导](../YesMetaZFC/Model/Arithmetic/ACA0/WeakKoenig.lean)

### RCA₀、WKL₀ 与递归 ω 模型

RCA₀ 使用有界矩阵上的 Σ⁰₁ 归纳和条件 Δ⁰₁ 理解，WKL₀ 加入上面的弱 König 闭句。标准数域搭配递归数集满足 RCA₀。正反可枚举证书与可计算布尔特征函数之间的对应由 `RecSet_d.characteristic_m` 和 `char_iff_m` 给出。[公理](../YesMetaZFC/Logic/Arithmetic/RCA0/Axioms.lean) · [递归模型](../YesMetaZFC/Model/Arithmetic/RCA0/RecursiveModel.lean) · [特征函数](../YesMetaZFC/Logic/Arithmetic/Recursive/Decision.lean)

`wkl_independent_m` 证明 RCA₀ 在同一 Hilbert 核中既不能推出弱 König 引理，也不能推出其否定。递归模型中的反例是一棵前缀封闭、每层非空且无递归路径的二叉树。正侧模型是标准数域的可定义集扩张。[对角树](../YesMetaZFC/Logic/Arithmetic/Recursive/KleeneTree.lean) · [独立性定理](../YesMetaZFC/Model/Arithmetic/RCA0/WKLSeparation.lean)

### 真实算术的可数非标准初等模型

有限可满足的一元算术类型可在某个与原模型初等等价的可数模型中实现，原模型的基数任意。将“不同于第 n 个标准数码”列入类型即得到可数非标准模型。取原模型为标准自然数，数码映射保持所有带参数一阶公式，且目标中有一个数大于全部标准数码。数码嵌入保持加乘并单射只用 Robinson 算术。Henkin 完成结果的每个闭项商类均由某个见证常量表示，各排序的枚举直接取常量编号。[一元类型实现](../YesMetaZFC/Model/Arithmetic/PA/TypeRealization.lean) · [可数非标准初等模型](../YesMetaZFC/Model/Arithmetic/PA/NonstandardModel.lean) · [可数 Henkin 模型](../YesMetaZFC/Model/Henkin/StrongCompleteness.lean)

### 指定集合参数的最小 ACA₀ 扩张

固定数域和起始谓词族，用带有限参数的算术公式逐步生成集合。若已有 ACA₀ 扩张能容纳这些参数，生成结构也是 ACA₀ 模型，且包含于每个容纳这些参数的扩张。标准自然数上任意起始族都可使用，PA 模型上取空起始族恰好恢复原来的带参数一阶可定义集。[生成与算术绝对性](../YesMetaZFC/Model/Arithmetic/ACA0/GeneratedSets.lean) · [最小扩张](../YesMetaZFC/Model/Arithmetic/ACA0/GeneratedModel.lean)

标准截段提供了非标准数域上的反例。它含零且对后继封闭，把它列为内部集合时，RCA₀ 的集合归纳就迫使每个数都是标准数码。对满足 Robinson 数公理的固定数域，全谓词扩张满足 Z₂ 当且仅当外部数码穷尽数域，这也是每一个指定集族都能扩张成 ACA₀ 模型的充要条件。[标准截段与模型边界](../YesMetaZFC/Model/Arithmetic/ACA0/StandardCut.lean)

### 单射值域与算术理解

`Range.models_iff_m` 证明 RCA₀ 加单射值域公理与 ACA₀ 在任意双排序模型上等价，覆盖非标准数域。`Range.derives_iff_m` 给出 Hilbert 推导等价，保留自由数变量、自由集变量和有限局部假设。[对象闭句](../YesMetaZFC/Logic/Arithmetic/ACA0/InjectionRange.lean) · [模型与推导等价](../YesMetaZFC/Model/Arithmetic/ACA0/RangeComprehension.lean)

对每个有见证的索引 `i`，以 `i` 和它的最小见证编码一个输入，并令该输入输出配对码 `(0,i)`。其他输入 `t` 输出 `(1,t)`。用有界理解形成单射图，并在值域中检查平方码，便能恢复原公式的数存在投影。这一步所用归纳仅为带参数的有界归纳。单见证正规形将该结论推广到 Σ⁰₁ 理解，再用有限数元组的编码逐层处理算术公式。[单射图](../YesMetaZFC/Model/Arithmetic/ACA0/RangeGraph.lean) · [Σ⁰₁ 理解与 ACA₀](../YesMetaZFC/Model/Arithmetic/RCA0/SigmaArithmetic.lean)

### ACA₀ 的 ω 模型与图灵跳跃

在任意非空布尔实数族上，`omega_aca_iff_jump_m` 证明 ACA₀ 的模型性等价于图灵理想闭包加逐个 oracle 的跳跃闭包。有限并合并公式中的多个集参数，每个存在数量词则对一个已编码的谓词作可枚举投影。对每个 oracle X，跳跃自身相对 X 可枚举，所有 X 可枚举谓词都可用固定程序编号与输入配对归约到它。对角化给出跳跃的特征函数不能由 X 计算。[ω 模型分类](../YesMetaZFC/Model/Arithmetic/ACA0/OmegaClassification.lean) · [跳跃完备性与严格性](../YesMetaZFC/Logic/Arithmetic/Recursive/Jump.lean) · [有限应答表模拟](../YesMetaZFC/Logic/Arithmetic/Recursive/FiniteOracle.lean)

在给定 ACA₀ 的 ω 模型且 X 属于其集域时，X 生成的最小子模型恰由可归约到 X 某个有限跳跃的实数组成。更一般地，这个向下闭包满足 ACA₀ 恰好需要每个有限层分别有表示。同层表示唯一，严格更高层不能由低层计算，生成子模型中的任一实数都无法计算全部有限层。[有限跳跃与严格层级](../YesMetaZFC/Logic/Arithmetic/Recursive/JumpHull.lean) · [最小子模型与交集](../YesMetaZFC/Model/Arithmetic/ACA0/JumpHull.lean)

在 WKL₀ 上，单射值域闭句的正反两侧均不可推导。更一般地，对每个 oracle X，存在一个含 X 却遗漏 X 跳跃的可数 Scott 集。Henkin 公理把 X 编入一个非标准数的偶数位，其余常量按公式码承担见证。给定 X 跳跃的布尔表示时，所得命名子模型的所有标准位集均可由它计算；Scott 集内部总能严格提高既有的图灵度，故这个上界在集外。相应地，任意已给可数实数族都能整体扩张成一个满足 WKL₀ 而不满足 ACA₀ 的 ω 模型。[独立性与可数扩张](../YesMetaZFC/Model/Arithmetic/RCA0/ACASeparation.lean) · [相对上界](../YesMetaZFC/Model/Arithmetic/RCA0/BoundedScott.lean) · [相对不可分离](../YesMetaZFC/Logic/Arithmetic/Recursive/RelativeSeparation.lean)

### Cantor 空间基本柱覆盖

对象闭句 `compact_m` 表示每个覆盖全部内部二进制序列的柱覆盖都有有限子覆盖。一个数编码一条“阶段、词”记录，有限性限制配对记录的编号，因而允许重复及同阶段列出任意多个词。用有限前缀避开前若干记录构造逃避树，反向则由无路径树的失败前缀构造覆盖。RCA₀ 加此句与 WKL₀ 在所有 ω 模型上等价，此句在 RCA₀ 上的正反两侧均不可推导。[对象句](../YesMetaZFC/Logic/Arithmetic/RCA0/Cantor.lean) · [模型等价](../YesMetaZFC/Model/Arithmetic/RCA0/CantorSentence.lean) · [两侧独立性](../YesMetaZFC/Model/Arithmetic/RCA0/CantorIndependence.lean)

### 图灵理想、Scott 集与 ω 模型

对任意非空布尔实数族，取标准自然数为数域、该族所表示的数集为集域。此结构满足 RCA₀ 当且仅当该族是图灵理想（`omega_rca_iff_m`），满足 WKL₀ 当且仅当该族是 Scott 集（`omega_wkl_iff_m`）。两个等价都适用于不可数实数族。从理想得到理解时把有限个集参数合并为一个 oracle。从理解恢复向下闭包时，把归约的正反计算证书各编成含一个集参数的公式，再用标准数域上的有限见证上界化为 Σ⁰₁ 和 Π⁰₁ 定义。[分类定理](../YesMetaZFC/Model/Arithmetic/RCA0/OmegaClassification.lean) · [计算证书与理解](../YesMetaZFC/Model/Arithmetic/RCA0/ComputableComprehension.lean) · [见证正规形](../YesMetaZFC/Model/Arithmetic/RCA0/NormalForm.lean)

任意非标准 PA 模型的标准系统均给出 WKL₀ 的 ω 模型。反向实现定理表明，每个可数 Scott 集都是某个可数非标准 PA 模型的标准系统。两处可数性在 `countable_wkl_iff_m` 中分别写出。[标准系统](../YesMetaZFC/Model/Arithmetic/RCA0/StandardSystem.lean)

在所有这些 ω 模型上，WKL₀ 与 RCA₀ 加对象语言 Σ⁰₁ 分离模式有相同的模型。给定两个不交的相对可枚举谓词，树上每个节点核查有限多份证书，沿无限路径得到分离集。反向在二叉树的每个节点比较同一深度的两个子树，分离集选择仍可延伸的一侧，沿这些选择的原始递归给出路径。[分离模式](../YesMetaZFC/Logic/Arithmetic/RCA0/Separation.lean) · [模型等价定理](../YesMetaZFC/Model/Arithmetic/RCA0/SeparationScheme.lean)

每个给定的实数序列可同时放进可数 Scott 集，因此每个可数 RCA₀ 的 ω 模型都可在原数域上扩张为可数 WKL₀ 模型。对带有限数、集参数的算术矩阵，其全称闭包在所有 RCA₀ 的 ω 模型上有效，当且仅当在所有可数 WKL₀ 的 ω 模型上有效。任意大小的初始模型中，一个反例只需转移有限个集参数。这一结论的量化范围是标准数域上的模型。[可数 Scott 集覆盖](../YesMetaZFC/Model/Arithmetic/PA/Scott/Cover.lean) · [ω 模型有效性](../YesMetaZFC/Model/Arithmetic/RCA0/OmegaConservation.lean)

## 3. 模型内部算术、平方分层配对与 Gödel $\beta$-编码

| 模块 / 命名空间 | 核心公开接口 | 已形式化的性质与前提条件 |
| --- | --- | --- |
| `Model.Arithmetic.PA.LinearOrder` | `le_total_m`、`lt_succ_m`、`le_cases_m` | 任意 $\mathrm{PA}$ 模型全数域上的线性全序性质与离散后继序性质。 |
| `Model.Arithmetic.PA.Minimum`、`Z2.Minimum` | `minimum_m` | 任意由算术公式（或带数/集混合参数的 $\mathrm{Z}_2$ 公式）定义的非空内部数类必存在最小元。 |
| `Model.Arithmetic.PA.Division` | `exists_m` / `unique_m` / `exists_unique_m` | 对显式非零的内部除数 $d$，存在唯一内部商 $q$ 与余数 $r$ 满足 $q \cdot d + r = n \land r < d$。 |
| `Model.Arithmetic.Pairing`、`PA.Pairing`、`PA.Unpairing` | `graph_l`、`total_m` / `unique_m`、`surjective_m` / `injective_m`、`left_l` / `right_l` | 平方分层配对（$m < n$ 时为 $n^2 + m$，否则为 $m^2 + m + n$）在整个模型内部数域上的存在唯一性、双射性与左右投影恢复。 |
| `Model.Arithmetic.PA`、`Z2` | `bound_m` | 若可定义关系在内部有限截段 $i < N$ 上的每个输入都有唯一输出，则存在统一的内部值域上界（不要求截段外总定义）。 |
| `Model.Arithmetic.PA.Divisibility` | `exists_m` / `bounded_m` | 任意内部有限截段存在超过指定下界的正公共倍数（通过内部公式归纳构造，不依赖宿主阶乘）。 |
| `Model.Arithmetic.PA.Beta` | `total_m` / `unique_m` | 采用模数 $\mathop{\mathrm{succ}}\nolimits((\mathop{\mathrm{succ}}\nolimits i) \cdot c)$（含 $c = 0$ 时模 $1$ 的情形）的 Gödel $\beta$-函数读取总性与唯一性。 |
| `Model.Arithmetic.PA.Beta`、`Z2.Beta` | `sequence_m`、`extend_m` / `singleton_m` | 任意内部有限长度下可定义有限序列的 $\beta$-编码存在性（$\mathrm{Z}_2$ 版本支持携带集合参数），以及保留全部旧前缀读值的单步序列延长。 |

> **配对约定注意**：算术子库固定使用上述**平方分层配对（Square-Shell Pairing）**：
>
> $$
> \mathop{\mathrm{pair}}\nolimits(m, n) = \begin{cases} n^2 + m & \text{若 } m < n, \\ m^2 + m + n & \text{若 } m \ge n. \end{cases}
> $$
>
> `Logic.Arithmetic.NatPairing` 提供该约定在宿主 `Nat` 上的可执行编解码函数 `pair_l` / `unpair_l`，`Model.Arithmetic.PrimitiveRecursive.NatPairing` 证明其与标准模型语义及双向复合完全一致。（注：这与一阶公平枚举调度中使用的二进制配对是不同函数，切勿混用。）

### 3.1 经典推理与无选择数据构造（Choice-Free Type Data）的边界

为了保证算术子库中**绝不添加 `noncomputable`**、也不借用经典选择公理从存在命题中抽取宿主 `Type` 层的非标准模型元素或不可计算函数，任意抽象 $\mathrm{PA}$ 模型上的配对与反配对统一采用**关系接口（Relational Interfaces）**：

| 算术操作 | 模型内部关系接口 | 调用方式 |
| --- | --- | --- |
| **二元配对** | `Pairing.graph_l m n p : Prop` | 用 `total_m` 在 `Prop` 证明中取得配对见证 $p$，用 `unique_m` 证明输出相等 |
| **最大坐标** | `PA.Pairing.max_l m n k : Prop` | 平方区间界定理显式接收最大坐标的关系证据 |
| **左右反配对投影** | `left_l z m : Prop`、`right_l z n : Prop` | 用 `total_m`、`left_unique_m`、`right_unique_m` 取得并比较左右坐标 |

- 这种设计允许在 `Prop` 证明内部自由使用经典逻辑（如排中律或调用一阶完备性定理），同时确保没有任何 `Type` 层数据构造依赖 `Classical.choose`，也无需假定抽象非标准模型上的序关系在宿主层可计算判定。

---

## 4. 原始递归程序与可证表示定理

原始递归函数采用**零、后继、左投影、右投影、配对、复合、原始递归**（递归步输入打包为 $\langle x, \langle i, y \rangle \rangle$）的显式七构造子语法闭包定义：

| 命名空间 | 核心公开接口 | 已形式化的定理结论 |
| --- | --- | --- |
| `Logic.Arithmetic.PrimitiveRecursive` | `code_m`、`run_l` / `eval_l`、`primitive_l`、`primitive_m` / `complete_m` | 原始递归程序的有限语法码、宿主 `Nat` 上的可执行求值器，以及程序码与七构造子函数闭包的双向等价。 |
| `Logic.Arithmetic.PrimitiveRecursive` | `graph_m` | 按程序语法结构递归编译出 $\mathrm{PA}$ 签名中的算术关系图公式（支持任意束缚/自由变量上下文）。 |
| `Model.Arithmetic.PA.History` | `graph_sat_m`、`total_m` / `unique_m` | 基于 Gödel $\beta$-编码的内部有限计算历史公式，由内部公式归纳证明历史存在性与确定性转移唯一性。 |
| `Model.Arithmetic.PrimitiveRecursive` | `graph_sat_m`、`exists_unique_m` / `total_m` / `unique_m` | 编译出的图公式与模型内部递归关系精确对应；**在任意 $\mathrm{PA}$ 模型中，每个给定的原始递归程序对任意内部输入都有唯一内部输出**。 |
| `Model.Arithmetic.PrimitiveRecursive` | `numeral_m` / `numeral_iff_m`、`relation_standard_m` / `standard_m` | 在任意 $\mathrm{PA}$ 模型中，标准数码输入的唯一内部输出恰好是宿主可执行求值对应的标准结果数码（排除一切非标准伪输出）。 |
| `Model.Arithmetic.PrimitiveRecursive.Provability` | `total_m` / `unique_m`、`numeral_m` / `evaluates_m` / `rejects_m` | **在 $\mathrm{PA}$（及其任意扩张）中逐程序可形式推导总性与单值函数性**；对任意标准输入，正确结果数码可证、错误结果数码可反驳。 |
| `Model.Arithmetic.Z2.PrimitiveRecursive` | `graph_m` / `function_m` / `unique_m` | 在任意 $\mathrm{Z}_2$ 模型的集合域中构造原始递归程序对应的内部全函数集合图并证明外延唯一性。 |

> **适用范围说明**：上述总性定理是针对每个给定的外部语法程序 `c : code_m`，证明在对象理论中对所有内部输入一致成立（$\forall c : \texttt{code\_m},\ \mathrm{PA} \vdash \forall x\,\exists! y\,G_c(x,y)$），而不是在 $\mathrm{PA}$ 内部构造针对非标准程序码的统一万能求值器。

---

## 5. 代码来源、重构说明与构建验证

本算术子库重构自作者早期的 [BMS-Well-Ordering-Lean](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean) 仓库（本地 `bm4v` 工作树基点 `013b0edbb7808bbefa2f2aaa5fc6d700196b3016` 中 `ConstructibleBridge/BMSConstructibleBridge/` 下的 16 个算术与原始递归模块；Apache-2.0 署名声明保存在根目录 [NOTICE](../NOTICE) 中）。

重构并非简单的目录复制，而是按最小数学前提进行了彻底的架构解耦：
1. 移除了 BMS 专用的 `pair/start/step` 原始符号与语言级布尔 guard，将理论基底拆分为最小单排序算术语言上的 $\mathrm{Q}$、$\mathrm{PA}$ 与双排序 $\mathrm{Z}_2$；
2. 将数码计算下探至 $\mathrm{Q}$，将纯算术公式归纳、带余除法、平方分层配对与 $\beta$-序列编码下探至一阶 $\mathrm{PA}$，仅在涉及集合参数或内部函数集合图时使用 $\mathrm{Z}_2$；
3. 彻底消除了对 Mathlib 代数类型类的依赖，并将配对与投影从非可计算选择函数改为纯关系接口，直接接入 YesMetaZFC 的统一 AST、一阶推导核 `Derives` 与完备性基础设施。

### 原始读取文件的 SHA-256 存档记录

| 原始来源文件 | 原始字节 SHA-256 |
| --- | --- |
| `SecondOrderSyntax.lean` | `6204ccd8bf29e924a70c679d55170bc281f663ae8c007bc0933bc76c1af63429` |
| `SecondOrderArithmetic.lean` | `e2afb09cc8318a6c15bbfdf8650dff2f878834da53f6b5a1f70311a8ddc6497e` |
| `SecondOrderModel.lean` | `7e9fb58b74ffc73d4ed40ca04a6cc4570fa602a063b43140cdfc380e822f16b1` |
| `SecondOrderNumbers.lean` | `c70af63162d9da17353c35fd5599d53ea4d9e3b4c71edd10f92b376fd5c6278f` |
| `SecondOrderMultiplication.lean` | `d95f8e28ecbb5b94795d1803f78a027e18f37a137048d4adfeff75a661fbf6e0` |
| `SecondOrderOrder.lean` | `2246e4bbe577a9ac4c4d115806d39ba01cb1c03c640f0b0d7873d84bc3a4a817` |
| `SecondOrderMinimum.lean` | `2131648443f2965c3e542f13b9368a896b263002fd41aec6e26efa461aa81e44` |
| `SecondOrderDivision.lean` | `3ff85c3c439e7cc07cb190f17f35bf15bbd5515dcb61aaf331f495113bf7822c` |
| `SecondOrderPairing.lean` | `b097b993919532838766d14c4b9191b69e44bcaa5608c642203c5e7381364e1d` |
| `SecondOrderPairingBounds.lean` | `3a4b774eaae005d7a6956fdf173588f939ea18c3db8b57b620c8c8638ebabcc3` |
| `SecondOrderUnpairing.lean` | `01833e6004d40497955f95aafcb34a9f26126ba9758be5569a27bf963271054d` |
| `SecondOrderFiniteRange.lean` | `ff42f6ad108a80f649e367f4bfa6067c7bd24bf5442a6b106d158d97e99e073e` |
| `SecondOrderBetaSequence.lean` | `1ff262a3ccc9fa007cf56d8d6c6dc6fc19218ca7422fa9febdd280b3dd251eec` |
| `PrimitiveProgram.lean` | `62daaca531f13756d0b72a65e7e693bdc774afa20f8050cc103e0679ab881fc3` |
| `PrimitiveHistory.lean` | `3e1e9a59e44da145cf8351103b5e03be462ba22bedd9e3345ab24fa82ab6c782` |
| `PrimitiveFormulas.lean` | `6c619059612cacd63f1fe9ce9e8542e46e5178df99ce5831ea100b894cc8611c` |

### 构建验证命令

```bash
python scripts/lean_cache.py build --native
```
全源构建会自动扫描并编译全部算术核心模块及可选的 `Provability` 模块。
