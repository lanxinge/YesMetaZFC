# 算术理论子库（$\mathrm{Q}$、$\mathrm{PA}$ 与二阶算术 $\mathrm{Z}_2$）

本目录（`YesMetaZFC/Logic/Arithmetic/`）与配套的模型语义目录（`YesMetaZFC/Model/Arithmetic/`）共同构成独立的算术理论与元数学子库，提供 Robinson 算术 $\mathrm{Q}$、一阶 Peano 算术 $\mathrm{PA}$ 以及双排序二阶算术 $\mathrm{Z}_2$ 的语法签名、公理系统、形式推导、内部有限序列编码（Gödel $\beta$-函数）以及原始递归程序的可证总性与表示定理。

- **完整接口索引与来源说明**：见 [markdown/ARITHMETIC_STATUS.md](../../../markdown/ARITHMETIC_STATUS.md)
- **功能边界与扩展路线**：见 [markdown/ARITHMETIC_PLAN.md](../../../markdown/ARITHMETIC_PLAN.md)
- 模型和反推数学见 [Model/Arithmetic](../../Model/Arithmetic/README.md)。下文 `PA`、`Q`、`Z2` 等缩写也用作命名空间，导入时请按具体文件选择模块。

---

## 1. 导入入口与职责分层

算术子库将**句法推导（`Logic`）**、**模型语义（`Model`）** 与 **基于完备性桥的对象可证性导出（`Provability`）** 严格分层，按需导入：

| 导入入口 | 包含的核心内容 |
| --- | --- |
| `import YesMetaZFC.Logic.Arithmetic` | 算术最小签名（$0, S, +, \times$）、数码计算、$\mathrm{Q}$ 公理、$\mathrm{PA}$ 归纳模式、$\mathrm{Z}_2$ 理解模式与全公式归纳，以及 $\mathrm{PA} \to \mathrm{Z}_2$ 语法/推导翻译与原始递归图公式编译 |
| `import YesMetaZFC.Logic.Arithmetic.PA.Axioms` 或 `import YesMetaZFC.Logic.Arithmetic.PA.Addition` | [Axioms](PA/Axioms.lean) 定义一阶 PA 公理，提供 `induction_derives_m` 和 `induction_rule_m`。[Addition](PA/Addition.lean) 包含项上的 `induction_term_m` 和加法推导。 |
| `import YesMetaZFC.Model.Arithmetic` | 任意 $\mathrm{Q}/\mathrm{PA}/\mathrm{Z}_2$ 模型语义、标准模型与元层一致性、模型内部线性序/最小元/带余除法/平方分层配对/$\beta$-序列编码，以及原始递归程序在任意 $\mathrm{PA}$ 模型中的总性与数码表示 |
| `import YesMetaZFC.Model.Arithmetic.PA.Provability`（等可选模块） | 通过对全部一阶模型上已证的语义结论应用一阶完备性，导出全序性、带余除法、最小化、配对双射、$\beta$-函数读取与原始递归程序总性的**一阶 `Derives` 句法可证性** |

---

## 2. 模块架构与核心能力

### 2.1 一阶算术 $\mathrm{Q}$ 与 $\mathrm{PA}$ 的基本运算推导
- **标准数码与 $\mathrm{Q}$ 公理**（`Logic.Arithmetic.Q`）：提供 7 条 Robinson 算术公理以及外部自然数数码在任意 $\mathrm{Q}$ 扩张理论中的加法、乘法与不等式形式推导。
- **$\mathrm{PA}$ 算术代数与序**（`PA.Axioms`、`PA.Addition`、`PA.Multiplication`、`PA.Cancellation`、`PA.Order`、`PA.StrictOrder`）：
  - 在一阶推导核 `Derives` 中直接证明加法的交换律与结合律、乘法的零律/单位律/后继律/交换律/双侧分配律/结合律、加法消去律，以及可定义序关系的自反、传递、反对称、后继保序与严格序反自反性。
  - 所有推导定理均支持任意 $\mathrm{PA}$ 扩张理论、任意自由参数、局部上下文假设与任意算术项（不局限于外部标准数码）。
  - 任意 $\mathrm{PA}$ 模型中的对应代数性质位于 `Model.Arithmetic.PA.Operations`（直接由推导可靠性导出）。

### 2.2 双排序二阶算术 $\mathrm{Z}_2$ 与 $\mathrm{PA} \to \mathrm{Z}_2$ 翻译
- **$\mathrm{Z}_2$ 公理系统**（`Logic.Arithmetic.Z2`）：采用“自然数 + 集合”双排序一阶逻辑呈现，数域公理与 $\mathrm{Q}$ 共用 `Robinson` 模板，包含集合外延性、集合归纳公理以及允许任意数/集量词和有限混合参数的**完整二阶理解模式（Comprehension Schema）**，并由此在对象理论内部导出全公式数学归纳法。
- **正向翻译与模型约化**（`PA.Interpretation` / `PA.Translation`、`Model.Arithmetic.Z2.Reduct`）：
  - 将 $\mathrm{PA}$ 的全部项、公式、变量代入与形式推导正向翻译至 $\mathrm{Z}_2$；
  - 任意 $\mathrm{Z}_2$ 模型的数域部分可直接约化为 $\mathrm{PA}$ 模型（`reduct_models_m`）。
  - *边界说明*：$\mathrm{Z}_2$ 采用多排序一阶语义（Henkin 语义），模型的集合域不默认等同于宿主外部全幂集；$\mathrm{PA} \to \mathrm{Z}_2$ 翻译仅断言正向可解释性，不宣称 $\mathrm{Z}_2$ 对 $\mathrm{PA}$ 保守。

**算术理解子系统 ACA₀** 沿用同一双排序语言，允许理解公式带有限个数与集参数，并将量词限制于数域。任意 PA 模型都可扩张为 ACA₀ 模型，集域取其带数参数的一阶可定义子集。在两侧加入任意相同的算术理论后，一阶公式在任意有限局部假设下的推导仍然等价。[保守性定理](../../../YesMetaZFC/Model/Arithmetic/ACA0/Conservativity.lean)

**RCA₀ 与 WKL₀** 以 Σ⁰₁ 归纳和条件 Δ⁰₁ 理解为基础。弱 König 引理在 ACA₀ 中有对象推导，在 RCA₀ 上双侧独立。反例模型以递归集为其集域，能表示对角树的每个有限阶段。[公理与公式复杂度](RCA0/Axioms.lean) · [独立性证明](../../Model/Arithmetic/RCA0/WKLSeparation.lean)

在标准自然数域上，图灵理想恰好给出 RCA₀ 的全部 ω 模型，Scott 集恰好给出 WKL₀ 的全部 ω 模型。两条分类都允许任意大小的非空实数族。[ω 模型分类](../../Model/Arithmetic/RCA0/OmegaClassification.lean)

### 2.3 模型内部算术、平方分层配对与 Gödel $\beta$-编码
在任意（含非标准）$\mathrm{PA}$ 或 $\mathrm{Z}_2$ 模型内部，仅对**实际由算术/混合公式定义的性质**应用内部归纳：
1. **线性序与可定义最小元**（`PA.LinearOrder`、`PA.Minimum`、`Z2.Minimum`）：证明模型全数域上的线性全序性，以及任意由算术公式（或带数/集混合参数的 $\mathrm{Z}_2$ 公式）定义的非空数类必有最小元。
2. **内部带余除法与整除**（`PA.Division`、`PA.Divisibility`）：对任意非零内部除数 $d$，证明商 $q$ 与余数 $r$（满足 $q \cdot d + r = n \land r < d$）的存在唯一性；对任意内部有限截段证明存在超过指定下界的正公共倍数（无需在宿主层构造阶乘函数）。
3. **平方分层配对（Square-Shell Pairing）**（`Pairing`、`PA.PairingBounds`、`PA.Unpairing`）：
   - 采用多项式配对公式：$m < n$ 时为 $n^2 + m$，否则为 $m^2 + m + n$。
   - 证明该配对在任意 $\mathrm{PA}$ 模型的全数域上构成双射，并给出左右投影的关系图与存在唯一性。
4. **统一值域界与 Gödel $\beta$-函数**（`FiniteRange`、`PA.Beta`、`Z2.Beta`）：
   - 对在内部截段 $i < N$ 上具有唯一输出的可定义关系证明统一值域上界（`bound_m`）；
   - 固定模数 $\mathop{\mathrm{succ}}\nolimits((\mathop{\mathrm{succ}}\nolimits i) \cdot c)$（兼容 $c = 0$ 时的模 $1$ 退化情形），证明 $\beta$-读取的总性、唯一性以及任意内部有限长度可定义序列的编码与延长定理（`sequence_m`、`extend_m`）。

### 2.4 原始递归程序表示与可证总性
- 在 `Logic.Arithmetic.PrimitiveRecursive` 中定义由**零、后继、左/右投影、配对、复合、原始递归**七种构造子生成的原始递归程序 `code_m`，并将其编译为 $\mathrm{PA}$ 语言中的关系图公式 `graph_m`。
- 在 `Model.Arithmetic.PrimitiveRecursive` 中通过 $\beta$-编码的内部有限计算历史（`PA.History`）证明：**每个给定的原始递归程序在任意 $\mathrm{PA}$ 模型中对所有内部输入都有唯一内部输出**（`exists_unique_m`），在标准数码输入上精确输出对应结果数码（`numeral_iff_m`），并在 `Provability` 中导出 $\mathrm{PA}$ 对每个给定程序总性与函数性的一阶形式推导（在 $\mathrm{Z}_2$ 中进一步构造出属于模型集域的全函数集合图）。

## 3. 按理论选择源码

| 理论或任务 | 句法与推导入口 |
| --- | --- |
| Q 与 PA | [Q/Axioms](Q/Axioms.lean)、[Q/Derivation](Q/Derivation.lean)、[Q/Numeral](Q/Numeral.lean) 和 [PA/Axioms](PA/Axioms.lean)。从 PA 向双排序语言翻译见 [PA/Translation](PA/Translation.lean)。 |
| 弱归纳与二阶算术 | [InductionFragment](InductionFragment.lean)、[ISigma1/Axioms](ISigma1/Axioms.lean)、[Z2/Syntax](Z2/Syntax.lean)、[Z2/Axioms](Z2/Axioms.lean)、[Z2/Induction](Z2/Induction.lean) |
| RCA₀、WKL₀ 与 ACA₀ | [RCA0/Axioms](RCA0/Axioms.lean)、[带参归纳](RCA0/ParamInduction.lean)、[分离](RCA0/Separation.lean)、[Cantor 柱覆盖](RCA0/Cantor.lean)、[ACA0/Axioms](ACA0/Axioms.lean)、[单射值域](ACA0/InjectionRange.lean) |
| 原始递归与可计算性 | [程序](PrimitiveRecursive/Program.lean)、[图公式](PrimitiveRecursive/Formula.lean)、[有限计算历史](History.lean)、[相对递归](Recursive/Oracle.lean)、[跳跃](Recursive/Jump.lean)、[Kleene 树](Recursive/KleeneTree.lean) |
| 有效编码 | [Effective/Syntax](Effective/Syntax.lean)、[Transform](Effective/Transform.lean)、[PA 公理枚举](Effective/PA.lean) 和 [NumericProof](Effective/NumericProof.lean) |
