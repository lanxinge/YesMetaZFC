# 集合可计算性、C 风格 `setfn!` DSL 与 $\Delta_1$ 等价定理

[返回内模型总览](../README.md)

本目录在 $\mathrm{KP}$ 与 $\mathrm{KPi} + V=L$ 下发展基于 rudimentary 基础运算的集合可计算性理论（Admissible Set Computation），提供：
1. **有界集合计算程序（`Cp_code`）与 C 风格 `setfn!` 宏**：在基础 $\mathrm{KP}$ 下总且唯一，支持与无自由变量 $\Delta_0$ 公式及 $\Sigma_1$ 见证验证器的双向编译；
2. **沿 $J_\alpha$ 层级扫描的无界搜索程序（`Cs_code`）**：在 $\mathrm{KPi} + V=L$ 下证明 **$\Delta_1$ 可定义关系与总 $J$-搜索布尔程序双向等价**（`cd_equiv_l`）。

---

## 模块职责与阅读顺序

### 1. 有界集合程序、DSL 与 $\Delta_0 / \Sigma_1$ 双向编译（仅需基础 $\mathrm{KP}$）

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Program.lean](Program.lean) | 定义 $n$ 元有界集合程序语法 `Cp_code n`（寄存器读取、13 项 rudimentary 原语调用、局部变量绑定与集合有界并 `union_for`）及关系式求值规格 `Cp_eval_d`。 |
| [Totality.lean](Totality.lean) | 证明 `cp_eval_unique_l`（仅需外延性）与 `cp_eval_total_l`（在任意 $\mathrm{KP}$ 模型中，每个 `Cp_code` 程序对任意内部输入均有唯一输出）。 |
| [Formula.lean](Formula.lean) | `cp_graph_s` 与 `cp_negative_s`：将程序求值关系 $f(\bar{x}) = y$ 及其否定 $f(\bar{x}) \neq y$ 编译为互补的 $\Sigma_1$ 公式（从而在 $\mathrm{KP}$ 下具有 $\Delta_1$ 函数图）。 |
| [Boolean.lean](Boolean.lean) & [Laws.lean](Laws.lean) | 以 $\emptyset$ 表示假、$\{\emptyset\}$ 表示真，在 `Cp_code` 中实现隶属测试、子集、相等与布尔联结词（`not`/`and`/`or`）及其代数律。 |
| [Filter.lean](Filter.lean) | 基于布尔判断程序在有界集合上进行条件筛选（对应 $\Delta_0$ 分离的程序化实现）。 |
| [Decision.lean](Decision.lean) & [Delta0.lean](Delta0.lean) | `cp_delta_l` 与 `cp_delta_roundtrip_l`：实现任意无自由变量 $\Delta_0$ 公式与 `Cp_code` 布尔判定程序之间的**双向编译与真值/语法往返等价**。 |
| [Sigma1.lean](Sigma1.lean) | `cp_verifier_l` 与 `cp_verifier_roundtrip_l`：将单存在量词 $\Sigma_1$ 公式（`S1_binary` 正规形 $\exists w\,\varphi_0(w, \bar{x})$）的 $\Delta_0$ 矩阵编译为见证验证程序，并将程序的接受运行反向编译回 $\Sigma_1$ 公式。 |
| [DSL.lean](DSL.lean) & [Library.lean](Library.lean) | 提供 **`setfn!`** 宏（支持 `set` 局部绑定、`-`/`&`/`\|` 集合运算符、13 项原语及 `union_for` 循环），并在 `Library.lean` 中给出二元交集 `cp_intersection_sat_l`、笛卡尔积 `cp_product_sat_l` 等验证实例。 |

### 2. $J$-层级搜索程序与 $\Delta_1$ 可计算性等价（$\mathrm{KPi} + V=L$）

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Stage.lean](Stage.lean) | 定义单步阶段程序在给定层 $J_\alpha$ 上的运行规格（返回 $\emptyset$ 表示未命中继续搜索，返回单元素集 $\{y\}$ 表示以输出 $y$ 停机）。 |
| [Search.lean](Search.lean) | 定义沿内部 $J_\alpha$ 层级逐层扫描的搜索程序 `Cs_code` 与最早停机关系 `Cs_scan_d`（要求在某个 $J_\alpha$ 命中且对所有 $\beta < \alpha$ 的 $J_\beta$ 均返回 $\emptyset$）；在 $\mathrm{KP}$ 中将执行关系内部化为 $\Sigma_1$ 公式，在 $\mathrm{KPi}$ 中证明输出唯一性 `cs_eval_unique_l`。 |
| [SearchTotal.lean](SearchTotal.lean) | `cs_scan_exists_l`：在 $\mathrm{KPi}$ 中对一阶公式应用内部隶属归纳，证明只要某层 $J_\alpha$ 命中（返回非空），就必存在唯一的最早停机层。 |
| [Delta1.lean](Delta1.lean) | `cd_compile_l`：给定由两条互补 $\Sigma_1$ 正规形定义的 $\Delta_1$ 关系，编译出在每层 $J_\alpha$ 同时搜索正、反见证的布尔搜索程序（命中正见证返回 $\{1\}$，命中反见证返回 $\{0\}$）；在 $\mathrm{KPi} + V=L$ 下证明该程序处处停机且精确判定原关系（`cd_eval_total_l`、`cd_eval_iff_l`）。 |
| [Readback.lean](Readback.lean) | `cs_pair_l` 与 **`cd_equiv_l`**：将任意总 $J$-搜索布尔程序反向编译为互补的 $\Sigma_1$ 定义对，完成 **$\Delta_1$ 可定义性与总 $J$-搜索可计算性的双向等价定理**（`D1_defined_d R ↔ Cs_computable_d R`）。 |
