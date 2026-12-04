# Jensen $J_\alpha$ 层级与可构造内模型 $L$

[返回内模型总览](../README.md)

本目录定义宏观 Jensen 层级 $J_\alpha$ 与可构造宇宙 $L = \bigcup_{\alpha \in \mathrm{Ord}} J_\alpha$，在 $\mathrm{KPi}$ 背景下证明 $L \models \mathrm{KP} + V=L$（及完整公式隶属归纳），并在 $\mathrm{ZF}$ 背景下结合 Lévy 反射证明 $L \models \mathrm{ZFC} + V=L$。

---

## 1. $\mathrm{KPi}$ 背景下的 $J_\alpha$ 层级与 $L \models \mathrm{KP} + V=L$

宏观层级采用方程：

$$
J_0 = \emptyset, \qquad J_{\alpha+1} = \mathop{\mathrm{rud}}\nolimits(J_\alpha \cup \{J_\alpha\}), \qquad J_\lambda = \bigcup_{\alpha < \lambda} J_\alpha \quad (\lambda \text{ 为极限序数}).
$$

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Operator.lean](Operator.lean) | 定义 $J$-层级的单步后继算子 $\mathop{\mathrm{rud}}\nolimits(U \cup \{U\})$ 及其 $\Sigma_1$ 关系图、传递性保持与单调性。 |
| [Hierarchy.lean](Hierarchy.lean) | 调用 `Recursion` 引擎构造内部层级关系 `J_d α Y`，证明 `jh_value_exists_l`、`jh_value_unique_l` 以及零（`jh_zero_l`）、后继（`jh_successor_l`）、极限（`jh_limit_l`）三条层级方程与累积传递性。 |
| [Definable.lean](Definable.lean) | `jh_definable_l`：任意一阶公式（带 $J_\alpha$ 内参数）在非空 $J_\alpha$ 上定义的子集属于下一层 $J_{\alpha+1}$（通过将量词限制到 $J_\alpha$ 化为 $\Delta_0$ 公式并调用 `rd_separation_l`，无需假设 $J_\alpha$ 可容许）。 |
| [Class.lean](Class.lean) | 定义可构造类谓词 `L_d x`（$\exists \alpha \in \mathrm{Ord},\ x \in J_\alpha$），证明其包含全体内部序数，且 $L$ 中的任意集合子集均有统一的 $J_\alpha$ 层界。 |
| [Separation.lean](Separation.lean) & [Collection.lean](Collection.lean) | 在背景 $\mathrm{KPi}$ 下证明 $L$ 对 $\Delta_0$ 分离与 $\Sigma_1$ 收集封闭。 |
| [Model.lean](Model.lean) | 将 $L$ 组装为一阶隶属结构 `l_model_l`，并由 `l_model_kp_l` 核验其满足基础 $\mathrm{KP}$ 的全部公理。 |
| [Relativization.lean](Relativization.lean) | 建立任意一阶公式向 $L$ 的语法相对化 `l_rel_m` 与语义对应 `l_rel_sat_l`，由此导出 `l_model_kpi_l`（$L$ 自身满足完整公式隶属归纳模式 $\mathrm{KPi}$）。 |
| [Constructibility.lean](Constructibility.lean) | 在 $L$ 自身的 $\mathrm{KPi}$ 实例中运行 $J_\alpha$ 定义，由 $\Sigma_1$ 向上绝对性证明 `l_jh_value_iff_l`（$L$ 内部计算的 $J_\alpha$ 与背景一致），从而由 `l_model_vl_l` 与 **`l_model_kpl_l`** 证明 $L \models \mathrm{KP} + V=L$。 |

---

## 2. $\mathrm{ZF}$ 背景下提升至 $L \models \mathrm{ZFC} + V=L$（`Jensen/ZF/`）

当背景模型满足 $\mathrm{ZF}$ 时，复用同一个结构 `l_model_l`，在不复制层级定义的前提下验证完整 $\mathrm{ZFC}$：

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [ZF/Reflection.lean](ZF/Reflection.lean) | `jl_cut_l` 与 `jl_closed_layer_l`：利用背景 $\mathrm{ZF}$ 的有限公式 Lévy 反射，构造同时对序数后继、$J$-层求值、构造证书与目标公式见证封闭的累积层 $V_\theta$，证明其 $L$-截口 $V_\theta \cap L$ 恰好是一个极限层 $J_\alpha$，且目标公式在 $L$ 与在 $J_\alpha$ 上真值等价。 |
| [ZF/Separation.lean](ZF/Separation.lean) | `l_model_full_separation_l`：对任意带参数的公式先反射到上述闭层 $J_\alpha$，将无界量词化为 $J_\alpha$ 上的有界 $\Delta_0$ 量词，再调用 $L$ 已有的 $\Delta_0$ 分离完成**全分离模式**。 |
| [ZF/Collection.lean](ZF/Collection.lean) | `l_model_full_collection_l`：将任意公式相对化到 $L$ 后调用背景 $\mathrm{ZF}$ 的全收集模式，筛出 $L$-见证并取统一 $J_\alpha$ 层界，完成 $L$ 的**全收集模式**。 |
| [ZF/PowerSet.lean](ZF/PowerSet.lean) | `l_model_power_l`：从背景幂集 $\mathcal{P}(x)$ 中筛出属于 $L$ 的子集，取统一 $J_\alpha$ 层界后在 $L$ 内分离，完成 $L$ 的**幂集公理**。 |
| [ZF/Model.lean](ZF/Model.lean) | **`l_model_zf_l`** 与 **`l_model_zfl_l`**：汇总证明背景 $\mathrm{ZF}$ 下 $L \models \mathrm{ZF} + V=L$。 |
| [ZF/Choice.lean](ZF/Choice.lean) | **`l_model_zfc_l`**：接入 `Order` 目录证明的 $L$ 全局良序，对两两不交非空集族在每个成员中取良序最小元，证明背景 $\mathrm{ZF}$ 下 $L \models \mathrm{ZFC}$。 |
