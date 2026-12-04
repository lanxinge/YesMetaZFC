# $J$-构造推导码（ProofCode）与最小推导码全局良序

[返回内模型总览](../README.md)

本目录（导出入口 [ProofCode.lean](../ProofCode.lean)）在模型内部将每个可构造对象 $x \in L$ 的生成历史编码为一棵有限高度的**构造推导树**（叶节点引用某层 $J_\alpha$，内部节点引用 13 项 rudimentary 基础运算之一），并利用推导码名三元组 $(\alpha, n, c)$ 的字典良序与每个对象的**唯一最小推导码名**，在 $\mathrm{KPi}$ 下构造出可构造宇宙 $L$ 的第一个全局 $\Delta_1$ 良序（`lo_*` 接口）。

---

## 模块职责与阅读顺序

### 1. 构造推导树的内部编码、求值与 $L$ 覆盖性

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Syntax.lean](Syntax.lean) & [Rules.lean](Rules.lean) | 叶码 `(0, α)`（表示取 $J_\alpha$ 层）与运算码 `(k+1, (a, (b, c)))`（表示对三个子码的结果施加第 $k+1$ 个 rudimentary 运算）；局部语法规则与有界自然数标签均由 $\Delta_0$ 公式定义。 |
| [Certificate.lean](Certificate.lean) & [Uniqueness.lean](Uniqueness.lean) | 求值历史证书（每行记录内部自然数高度、推导码与输出集合值）；`pc_eval_s` 给出求值关系的 $\Sigma_1$ 正规形，`pc_eval_unique_l` 通过模型内部归纳证明同一推导码的求值结果唯一。 |
| [WellFormed.lean](WellFormed.lean) & [Erasure.lean](Erasure.lean) | 纯语法合法性历史（仅记录 `(高度, 码)`，不查询 $J_\alpha$ 的集合值）；`pc_eval_valid_l` 在 $\mathrm{KP}$ 中擦除值列得到语法证书，反向的 `ps_eval_total_l` 在 $\mathrm{KPi}$ 中为任意合法语法码构造唯一求值结果（`ps_valid_iff_l`）。 |
| [Construction.lean](Construction.lean) | 叶证书与 13 项运算子证书的拼接构造。 |
| [Coverage.lean](Coverage.lean) | **覆盖性主定理 `pc_coded_iff_l`**：通过 rudimentary 步迭代与 $J_\alpha$ 层级内部归纳，证明模型中任意对象属于 $L$ 当且仅当它具有合法的构造推导码（`Pc_coded_d x ↔ L_d x`）。 |
| [Table.lean](Table.lean) & [SetCover.lean](SetCover.lean) | `pc_table_s` 与 `pc_set_cover_l`：为任意给定合法码集合编译完整的求值函数表，并为任意子集 $X \subseteq L$ 构造覆盖 $X$ 的合法码集合与满射求值图。 |
| `Parser/`（[Names](Parser/Names.lean)、[Step](Parser/Step.lean)、[Certificate](Parser/Certificate.lean)、[Correctness](Parser/Correctness.lean)） | 模型内部语法层检查器 `Pg_level_d T n Y`：在传递容器 $T$ 中通过 $\Delta_0$ 分离提取语法高度不超过内部自然数 $n$ 的全体合法码（`pg_level_height_l`）。 |

### 2. 规范码名 $(\alpha, n, c)$ 的字典良序與前驱初段

规范码名取三元组 $p = (\alpha, n, c)$，其中 $\alpha \in \mathrm{Ord}$，$n \in \omega$，$c \in \mathop{\mathrm{rud}}\nolimits(\alpha)$ 且在 $\mathop{\mathrm{rud}}\nolimits(\alpha)$ 内的语法树高度 $\le n$：

| 子目录 / 模块 | 核心数学内容与接口 |
| --- | --- |
| `Order/`（[Names](Order/Names.lean)、[Decode](Order/Decode.lean)、[Rule](Order/Rule.lean)、[Linear](Order/Linear.lean)、[Height](Order/Height.lean)、[ShapeMinimum](Order/ShapeMinimum.lean)、[Minimum](Order/Minimum.lean)、[WellOrder](Order/WellOrder.lean)、[Bound](Order/Bound.lean)、[Certificate](Order/Certificate.lean)、[Equations](Order/Equations.lean)、[Definability](Order/Definability.lean)、[Construction](Order/Construction.lean)、[Table](Order/Table.lean)、[Global](Order/Global.lean)） | 按“先比较层序数 $\alpha$ $\to$ 再比较高度界 $n$ $\to$ 最后按语法树结构字典序比较 $c$”定义码名序 `pn_lt_s` 及其互补反序 `pn_not_lt_s`（`pn_delta1_l`）。由于序数界 $\alpha$ 排在最前，任意码名 $(\alpha, n, c)$ 的全部前驱均落在有界集合 $(\alpha+1) \times \omega \times \mathop{\mathrm{rud}}\nolimits(\alpha)$ 内（`pn_initial_bound_l`）；通过内部高度归纳证明任意非空合法码名集必有最小元（`pn_min_l`）。 |
| `Initial/`（[Bounding](Initial/Bounding.lean)、[Formula](Initial/Formula.lean)、[EvaluationTable](Initial/EvaluationTable.lean)、[Correctness](Initial/Correctness.lean)） | `pi_initial_s` 与 `pi_initial_sat_l`：精确构造给定码名的全体合法严格前驱集合，并在该有界前驱集上生成完整的求值表。 |
| `Minimum/`（[Representative](Minimum/Representative.lean)、[Formula](Minimum/Formula.lean)） | `pm_min_exists_l`、`pm_min_unique_l` 与 `pm_min_s`：在目标码名的前驱加端点完整求值表中分离出所有求值为同一对象 $x$ 的同值纤维，并取码名序最小元，从而为每个 $x \in L$ 赋予**全局唯一的最小码名**（且该最小码名关系为 $\Sigma_1$，无需否定无界求值）。 |

### 3. 可构造宇宙 $L$ 的全局 $\Delta_1$ 良序（`ProofCode/Global/`）

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Global/Order.lean](Global/Order.lean) | 按对象的唯一最小码名先后定义 $L$ 上的全局严格良序 `lo_lt_s`；证明严格全序性（`lo_compare_l`、`lo_trans_l`）、非空子集最小元存在性（`lo_min_l`）以及正反 $\Sigma_1$ 证书互补性（`lo_delta1_l`）。 |
| [Global/Initial.lean](Global/Initial.lean) & [Table.lean](Global/Table.lean) | `lo_initial_s` 与 `lo_order_table_l`：证明每个 $x \in L$ 的全体全局前驱构成模型内部的集合（函数图为无参数 $\Sigma_1$），并为任意 $L$-子集构造 `IsSetCodedWellOrder` 实例。 |
| [Global/Jensen.lean](Global/Jensen.lean) | `lo_l_absolute_l`、`lo_rel_sat_l` 与 `lo_initial_in_l_l`：证明比较关系与前驱初段在背景模型与内模型 $L$ 之间绝对，且每个 $x \in L$ 的前驱初段集合本身属于 $L$。 |
| [Global/Statement.lean](Global/Statement.lean) | `lo_universe_l` 与 `lo_l_model_l`：证明在 $\mathrm{KPi} + V=L$ 下整个宇宙（以及在 $\mathrm{KPi}$ 下内模型 $L$）满足全局良序与初段集合性一阶句子 `lo_universe_s`。 |
