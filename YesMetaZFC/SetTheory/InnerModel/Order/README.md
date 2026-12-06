# 有序微层级与 $J_\alpha$ 层内的统一局部 $\Sigma_1$ 良序

[返回内模型总览](../README.md)

本目录在 $\mathrm{KPi}$ 背景下解决精细结构理论（Fine Structure Theory）中的一个关键问题：**如何构造一条单一的无参数 $\Sigma_1$ 公式 `js_less_s`，使得在每一个非空宏观层 $J_\alpha$ 内部（无需假设 $J_\alpha$ 可容许或满足 $\mathrm{KP}$），该公式都直接定义全局 Jensen 良序 `Js_lt_d` 在 $J_\alpha$ 上的限制，且每个 $x \in J_\alpha$ 的完整全局前驱初段均留在同一个 $J_\alpha$ 中。**

> **与 `ProofCode` 全局良序的区别**：[ProofCode](../ProofCode/README.md) 中的 `lo_*` 良序通过搜索对象的最小构造推导码定义，在并类 $L$ 上是 $\Delta_1$ 的，但不能直接在缺少收集公理的小 $J_\alpha$ 层内部局部求值。本目录通过 **有序微层级端延拓（End-Extension along Micro-Stages）** 构造出层内局部 $\Sigma_1 / \Delta_1$ 的 Jensen 良序 `Js_lt_d`，供 $\Sigma_1$ 凝聚引理与 $L \models \mathrm{GCH}$ 证明直接调用。

---

## 核心构造路线与四阶段模块划分

### 阶段 1：单步微后继 $S(U) = s(U \cup \{U\})$ 的端延拓良序（仅需基础 $\mathrm{KP}$）

给定已良序化的传递集 $(U, <_U)$，微后继层定义为单步扩张 $S(U) := s(U \cup \{U\})$。新加入的元素按“首先固定对象 $U$ 本身 $\to$ 随后按 13 个 rudimentary 运算编号 $k \in \{1,\dots,13\}$ $\to$ 再按输入三元组在 $(U \cup \{U\})^3$ 中的字典序最小原像”依次排在旧元素之后（端延拓）：

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Coordinates.lean](Coordinates.lean) & [Tuple.lean](Tuple.lean) | 基于给定集合编码良序的输入三元组字典良序、最小元提取与前驱界。 |
| [Append.lean](Append.lean) & [Selection.lean](Selection.lean) | 向已有良序集追加单个新元素（$U \mapsto U \cup \{U\}$），以及在纤维映射下按最小输入原像对新生成元素排序。 |
| [Join.lean](Join.lean) & [JoinOrder.lean](JoinOrder.lean) | 将多步有限运算产生的新元素按不相交首达顺序拼接为统一的端延拓良序。 |
| [Step.lean](Step.lean) & [Successor.lean](Successor.lean) | **`rw_successor_correct_l`**：构造微后继 $(S(U), <_{S(U)})$，证明它是 $(U, <_U)$ 的严格端延拓（旧元素保持原序，所有新元素排在旧元素之后）。 |
| [Operator.lean](Operator.lean)、[OperatorInsert.lean](OperatorInsert.lean)、[OperatorWitness.lean](OperatorWitness.lean)、[Sigma1.lean](Sigma1.lean) | **`rw_successor_s`** 与 **`rw_successor_sat_l`**：证明微后继良序算子由 $\Delta_0$ 验证矩阵给出，具有单值 $\Sigma_1$ 函数图。 |
| [LocalStep.lean](LocalStep.lean) & [LocalSuccessor.lean](LocalSuccessor.lean) | **`rw_successor_absolute_l`**：证明若传递集 $U$ 及其良序关系图属于某个对 rudimentary 运算封闭的传递容器 $C$，则微后继载体 $S(U)$ 与新良序图也整体属于 $C$，且微后继的 $\Sigma_1$ 公式在 $C$ 内部局部绝对。 |

### 阶段 2：有序微层级 $(S_\beta, <_\beta)$ 的超限递归与端延拓协调性（$\mathrm{KPi}$）

沿内部序数 $\beta \in \mathrm{Ord}$ 对微后继算子作超限递归（极限步对前驱载体与良序关系图直接取并）：

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [State.lean](State.lean)、[Certificate.lean](Certificate.lean)、[History.lean](History.lean) | 定义微层级状态对 `(载体, 良序图)` 及传递序数初段上的端延拓递归历史证书。 |
| [HistorySuccessor.lean](HistorySuccessor.lean) & [HistoryLimit.lean](HistoryLimit.lean) | 历史证书在后继序数与极限序数处的延拓及端延拓一致性保持。 |
| [Hierarchy.lean](Hierarchy.lean)、[Equations.lean](Equations.lean)、[Coherence.lean](Coherence.lean)、[CoherenceSyntax.lean](CoherenceSyntax.lean) | **`js_coherence_l`** 与 **`js_end_l`**：在 $\mathrm{KPi}$ 下构造全部序数 $\beta$ 处的有序微层 $(S_\beta, <_\beta)$，证明零、后继、极限方程以及任意 $\gamma < \beta$ 时 $(S_\beta, <_\beta)$ 是 $(S_\gamma, <_\gamma)$ 的端延拓。 |
| [Relation.lean](Relation.lean)、[Function.lean](Function.lean)、[Projection.lean](Projection.lean)、[Limit.lean](Limit.lean) | 微层级状态对的左右坐标投影、极限并集良序性以及全局并关系 `Js_lt_d` 的良定义性。 |

### 阶段 3：局部历史可见性、序数截口与宏观层 $J_\alpha$ 识别

为什么在小宏观层 $J_\alpha$（$\alpha > 0$）内部能直接看见微层良序？因为 $J_\alpha$ 是一个传递的 rudimentary 闭包：

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [StateLocal.lean](StateLocal.lean) & [HistoryLocal.lean](HistoryLocal.lean) | **`js_state_in_l`**：若某个微层载体 $S_\beta$ 属于传递 rudimentary 闭包 $C$，则生成 $S_\beta$ 的完整微层级递归历史证书与良序图 $<_\beta$ 也必然属于同一个 $C$。 |
| [Seen.lean](Seen.lean) & [Access.lean](Access.lean) | **`js_cut_l`**：在任意传递 rudimentary 闭包 $C$ 内部，用有界 $\Delta_0$ 查询收集所有“载体与历史证书已在 $C$ 中可见”的微层序数，证明这些可见序数构成一个序数初段（截口），且当 $C$ 由这些微层覆盖时给出精确的局部可见性。 |
| [Macro.lean](Macro.lean) | **`jh_order_rep_l`**：通过内部超限归纳证明，**每一个宏观层 $J_\alpha$ 恰好等于某个序数指标处的微层 $S_{\beta(\alpha)}$**（具体的には $\beta(\alpha) = \omega \cdot \alpha$），因此每个 $J_\alpha$ 都是全局 Jensen 序的严格初段。 |

### 阶段 4：$J_\alpha$ 层内的统一局部 $\Sigma_1 / \Delta_1$ 良序与同层初段定理

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Formula.lean](Formula.lean) & [Local.lean](Local.lean) | 定义单一无参数 $\Sigma_1$ 良序比较公式 `js_less_s`（断言存在某个微层历史证书在该层内判定 $x < y$）及其在传递闭包内的局部解释。 |
| [Uniform.lean](Uniform.lean) | **`jh_local_sigma1_l`**、**`jh_local_wellorder_l`**、**`jh_order_initial_l`**：在任意非空宏观层 $J_\alpha$ 内部，无需任何可容许性假设，对任意 $x, y \in J_\alpha$ 均有 $J_\alpha \models \texttt{js\_less\_s}(x, y) \iff \texttt{Js\_lt\_d}(x, y)$。 |
| [Initial.lean](Initial.lean) & [InitialSigma1.lean](InitialSigma1.lean) | **`jh_initial_in_l`** 与 **`jh_initial_local_l`**：对任意 $x \in J_\alpha$，其全体全局前驱组成的初段集合 $I_x = \{y : \texttt{Js\_lt\_d}(y, x)\}$ 本身属于同一个 $J_\alpha$，且由无参数 $\Sigma_1$ 初段公式 `js_initial_s` 在 $J_\alpha$ 内部唯一确定。 |
| [Global.lean](Global.lean) & [Image.lean](Image.lean) | **`js_min_l`**、**`js_delta1_l`**、**`jh_local_delta1_l`**：全局与每个非空 $J_\alpha$ 层内部的正反 $\Sigma_1$ 比较证书互补性（即局部与全局均为 $\Delta_1$ 良序）。 |
| [InternalState.lean](InternalState.lean) & [Internal.lean](Internal.lean) | **`js_l_absolute_l`** 与 **`js_initial_l_absolute_l`**：微层状态、比较关系 `Js_lt_d` 与前驱初段函数在背景模型与内模型 $L$ 之间绝对，并提供公式相对化接口。 |
| [Statement.lean](Statement.lean) | **`jh_order_model_l`**、**`js_l_model_l`**、**`js_universe_l`**：证明每个非空宏观层 $J_\alpha$、内模型 $L$ 以及 $\mathrm{KPi} + V=L$ 均满足同一条全局良序与初段集合性一阶句子 `js_universe_s`。 |
