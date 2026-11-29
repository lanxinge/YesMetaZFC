# 算术子库接口、设计边界与来源说明

本文档提供独立算术子库（$\mathrm{Q}$、$\mathrm{PA}$、$\mathrm{Z}_2$、内部有限序列编码与原始递归表示）的完整接口导航与技术边界说明。扩展规划与维护流程见 [ARITHMETIC_PLAN.md](ARITHMETIC_PLAN.md)，逻辑目录导览见 [YesMetaZFC/Logic/Arithmetic/README.md](../YesMetaZFC/Logic/Arithmetic/README.md)。

---

## 1. 模块分层与基本约定

- **两大核心入口**：
  - `YesMetaZFC.Logic.Arithmetic`：算术最小签名、$\mathrm{Q}/\mathrm{PA}/\mathrm{Z}_2$ 公理模式、一阶形式推导、$\mathrm{PA} \to \mathrm{Z}_2$ 翻译与原始递归关系图编译（纯句法层，不依赖 `Model`）。
  - `YesMetaZFC.Model.Arithmetic`：任意一阶模型语义、标准模型与元层一致性、模型内部配对与 $\beta$-序列编码、原始递归程序在任意模型中的总性及 $\mathrm{Z}_2$ 内部全函数图。
- **可选完备性导出模块**：`Model.Arithmetic.PA.Provability`、`Z2.Provability`、`PA.PairingProvability`、`PA.BetaProvability`、`Z2.BetaProvability`、`PrimitiveRecursive.Provability` 按需独立导入，不进入默认轻量入口。
- **零外部依赖**：所有模块均属于同一 `YesMetaZFC` Lake 库（固定使用 Lean 4.33.1 工具链），不依赖 Mathlib 或具体集合论模型（宿主层自然数平方根引理直接复用工具链自带的 `Init.Data.Nat.Sqrt.Lemmas`）。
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

## 3. 模型内部算术、平方分层配对与 Gödel $\beta$-编码

| 模块 / 命名空间 | 核心公开接口 | 已形式化的性质与前提条件 |
| --- | --- | --- |
| `Model.Arithmetic.PA.LinearOrder` | `le_total_m`、`lt_succ_m`、`le_cases_m` | 任意 $\mathrm{PA}$ 模型全数域上的线性全序性质与离散后继序性质。 |
| `Model.Arithmetic.PA.Minimum`、`Z2.Minimum` | `minimum_m` | 任意由算术公式（或带数/集混合参数的 $\mathrm{Z}_2$ 公式）定义的非空内部数类必存在最小元。 |
| `Model.Arithmetic.PA.Division` | `exists_m` / `unique_m` / `exists_unique_m` | 对显式非零的内部除数 $d$，存在唯一内部商 $q$ 与余数 $r$ 满足 $q \cdot d + r = n \land r < d$。 |
| `Model.Arithmetic.Pairing`、`PA.Pairing`、`PA.Unpairing` | `graph_l`、`total_m` / `unique_m`、`surjective_m` / `injective_m`、`left_l` / `right_l` | 平方分层配对（$m < n$ 时为 $n^2 + m$，否则为 $m^2 + m + n$）在整个模型内部数域上的存在唯一性、双射性与左右投影恢复。 |
| `Model.Arithmetic.PA`、`Z2` | `bound_m` | 若可定义关系在内部有限截段 $i < N$ 上的每个输入都有唯一输出，则存在统一的内部值域上界（不要求截段外总定义）。 |
| `Model.Arithmetic.PA.Divisibility` | `exists_m` / `bounded_m` | 任意内部有限截段存在超过指定下界的正公共倍数（通过内部公式归纳构造，不依赖宿主阶乘）。 |
| `Model.Arithmetic.PA.Beta` | `total_m` / `unique_m` | 采用模数 $\operatorname{succ}((\operatorname{succ} i) \cdot c)$（含 $c = 0$ 时模 $1$ 的情形）的 Gödel $\beta$-函数读取总性与唯一性。 |
| `Model.Arithmetic.PA.Beta`、`Z2.Beta` | `sequence_m`、`extend_m` / `singleton_m` | 任意内部有限长度下可定义有限序列的 $\beta$-编码存在性（$\mathrm{Z}_2$ 版本支持携带集合参数），以及保留全部旧前缀读值的单步序列延长。 |

> **配对约定注意**：算术子库固定使用上述**平方分层配对（Square-Shell Pairing）**：
> \[
> \operatorname{pair}(m, n) = \begin{cases} n^2 + m & \text{若 } m < n, \\ m^2 + m + n & \text{若 } m \ge n. \end{cases}
> \]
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
