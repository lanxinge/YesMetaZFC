# Jensen 层级 $J$、集合谓词 $J[A]$ 与可构造内模型

[返回内模型总览](../README.md)

第 1、2 节从空集出发构造普通 $J_\alpha$ 和 $L$。第 3 节起讨论逐层切取谓词的 $J_\alpha[A]$ 和带谓词的细结构。在给定传递集上起步构造 $L(A,\mathbb R)$ 时，请改查 [Relative](../Relative/README.md)。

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
| [Separation.lean](Separation.lean) & [Model.lean](Model.lean) | 在背景 $\mathrm{KPi}$ 下证明 $L$ 对 $\Delta_0$ 分离与 $\Sigma_1$ 收集封闭。 |
| [Model.lean](Model.lean) | 将 $L$ 组装为一阶隶属结构 `l_model_l`，并由 `l_model_kp_l` 核验其满足基础 $\mathrm{KP}$ 的全部公理。 |
| [Constructibility.lean](Constructibility.lean) | 建立任意一阶公式向 $L$ 的语法相对化 `l_rel_m` 与语义对应 `l_rel_sat_l`，由此导出 `l_model_kpi_l`（$L$ 自身满足完整公式隶属归纳模式 $\mathrm{KPi}$）。在 $L$ 自身的 $\mathrm{KPi}$ 实例中运行 $J_\alpha$ 定义，由 $\Sigma_1$ 向上绝对性证明 `l_jh_value_iff_l`（$L$ 内部计算的 $J_\alpha$ 与背景一致），从而由 `l_model_vl_l` 与 **`l_model_kpl_l`** 证明 $L \models \mathrm{KP} + V=L$。 |

---

## 2. $\mathrm{ZF}$ 背景下提升至 $L \models \mathrm{ZFC} + V=L$（`Jensen/ZF/`）

当背景模型满足 $\mathrm{ZF}$ 时，复用同一个结构 `l_model_l`，在不复制层级定义的前提下验证完整 $\mathrm{ZFC}$：

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [ZF/Separation.lean](ZF/Separation.lean) | `jl_cut_l` 与 `jl_closed_layer_l`：利用背景 $\mathrm{ZF}$ 的有限公式 Lévy 反射，构造同时对序数后继、$J$-层求值、构造证书与目标公式见证封闭的累积层 $V_\theta$，证明其 $L$-截口 $V_\theta \cap L$ 恰好是一个极限层 $J_\alpha$，且目标公式在 $L$ 与在 $J_\alpha$ 上真值等价。`l_model_full_separation_l`：对任意带参数的公式先反射到上述闭层 $J_\alpha$，将无界量词化为 $J_\alpha$ 上的有界 $\Delta_0$ 量词，再调用 $L$ 已有的 $\Delta_0$ 分离完成**全分离模式**。 |
| [ZF/Model.lean](ZF/Model.lean) | `l_model_full_collection_l`：将任意公式相对化到 $L$ 后调用背景 $\mathrm{ZF}$ 的全收集模式，筛出 $L$-见证并取统一 $J_\alpha$ 层界，完成 $L$ 的**全收集模式**。`l_model_power_l`：从背景幂集 $\mathcal{P}(x)$ 中筛出属于 $L$ 的子集，取统一 $J_\alpha$ 层界后在 $L$ 内分离，完成 $L$ 的**幂集公理**。**`l_model_zf_l`** 与 **`l_model_zfl_l`**：汇总证明背景 $\mathrm{ZF}$ 下 $L \models \mathrm{ZF} + V=L$。 |
| [ZF/Choice.lean](ZF/Choice.lean) | **`l_model_zfc_l`**：接入 `Order` 目录证明的 $L$ 全局良序，对两两不交非空集族在每个成员中取良序最小元，证明背景 $\mathrm{ZF}$ 下 $L \models \mathrm{ZFC}$。 |

## 3. 集合谓词和类公式谓词

| 想使用的结论 | 入口与前提 |
| --- | --- |
| 逐层切取谓词 | [`ra_cut_iff_l`](PredicateStep.lean) 刻画 $y=x\cap A$。[PredicateClosure](PredicateClosure.lean) 把这项运算加入 rudimentary 闭包，`ra_closure_spec_l` 说明闭性和最小性。 |
| 集合谓词的层方程 | [PredicateHierarchy](PredicateHierarchy.lean) 在 KPi 下给出 `Ja_value_d` 的存在、唯一和层方程。`ja_successor_l` 在 $X\cup\{X\}$ 上取带谓词的闭包，`ja_limit_l` 处理极限并。 |
| 并类的模型性 | [PredicateModel](PredicateModel.lean) 在 ZF 背景下对给定集合谓词 $F$ 构造 `ja_model_l Z F` 的 ZF 与 ZFC 证书。`ja_choice_set_l` 在同一层中构造选择集，`ja_model_zfc_l` 组装公理。 |
| 由原语言公式给定谓词 | [PredicateClass](PredicateClass.lean) 使用 `UnarySchema` 和实际赋值，逐层选取谓词切片。`jp_value_exists_l`、`jp_value_unique_l` 确定层值，`Lp_d` 表示并类，`lp_predicate_trace_l` 给出谓词迹。 |

`Ja_value_d` 的参数是模型中的集合。`Jp_value_d` 的输入包含公式和赋值。把一个构造用于另一个构造时，应先给出适用层上的谓词一致性。

## 4. 细结构的阅读路线

- **有序层和大小。** [PredicateOrderMacro](PredicateOrderMacro.lean) 识别有序微层与宏层，[PredicateChoice](PredicateChoice.lean) 构造层内有界良序，[PredicateLevelSize](PredicateLevelSize.lean) 给出大小界。[PredicateSmallRelation](PredicateSmallRelation.lean) 讨论小关系的截断。
- **初等壳和凝聚。** [PredicateSkolemClosure](PredicateSkolemClosure.lean) 给闭性与大小界。[PredicateHull](PredicateHull.lean) 的 `jp_hull_collapse_l` 与 [PredicateSigmaCondensation](PredicateSigmaCondensation.lean) 的 `ra_sigma1_hull_collapse_l` 处理不同的壳假设。[PredicateLimit](PredicateLimit.lean) 讨论直极限的带谓词初等性。
- **可接受性、投射和参数。** [PredicateAcceptability](PredicateAcceptability.lean) 定义 `Ra_acceptable_d`。[PredicateProjectum](PredicateProjectum.lean) 定义第一投射 `Ra_pr1_d` 并给出唯一性和分离性质。参数公式与固定支撑下的健全性见 [PredicateParameterFormula](PredicateParameterFormula.lean)、[PredicateCoreSoundness](PredicateCoreSoundness.lean)。
- **理论表和凝聚。** [PredicatePureQuery](PredicatePureQuery.lean) 固定查询矩阵，[PredicateAllGrades](PredicateAllGrades.lean) 将内部次数上的缺表归约到第一投射问题。[PredicateDiagramCondensation](PredicateDiagramCondensation.lean) 处理原子图的凝聚。调用时需检查语言、参数和可接受性条件。

基数截面比较的纸面论证见[从旧层编号到后继基数截面](../../../../markdown/MS_ACCEPTABLE_LEVELS.md)。应用见 [Dodd–Jensen 核心模型](../DoddJensen/README.md) 和[正次数超幂](../../LargeCardinal/Extender/Sigma/README.md)。
