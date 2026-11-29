# 遗传序数可定义内模型（$\mathrm{HOD}$、$\mathrm{HOD}[A]$ 与 $\mathrm{HOD}(A)$）

[返回内模型总览](../README.md)

本目录（导出入口 [HOD.lean](../HOD.lean)）在纯 $\mathrm{ZF}$ 背景下构造遗传序数可定义类 $\mathrm{HOD}$ 及其两种参数化内模型 $\mathrm{HOD}[A]$ 与 $\mathrm{HOD}(A)$，证明：
1. **$\mathrm{HOD}$ 的 $\Sigma_2$ 定义与选择公理**（`hod_sigma_sat_l`、`hod_model_choice_l`）；
2. **$\mathrm{HOD}[A]$ 是完整的 $\mathrm{ZFC}$ 内模型**（`hb_model_zfc_l`），**$\mathrm{HOD}(A)$ 是完整的 $\mathrm{ZF}$ 内模型**（`hp_model_zf_l`）；
3. **序数良基关系呈现（Ordinal Presentation）**（`hb_presentation_l`）：将 $\mathrm{HOD}[A]$ 中任意对象的传递闭包回拉为序数定义码上的 $\mathrm{OD}[A]$ 良基关系，直接支撑弱齐性力迫扩张下的 $\mathrm{HOD}$ 比较定理（[`whom_hod_comparison_l`](../../../Model/Forcing/Homogeneous/HOD.lean)）。

---

## 模块职责与阅读顺序

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Definition.lean](Definition.lean) | 定义 `Hod_d x`（存在包含 $x$ 的内部传递集 $T$ 使得 $T \subseteq \mathrm{OD}$）；证明 **`hod_tc_l`**（$x \in \mathrm{HOD} \iff \mathrm{TC}(\{x\}) \subseteq \mathrm{OD}$）、传递性、包含全体内部序数，以及显式的 **$\Sigma_2$ 成员公式** `hod_sigma_complexity_l` / `hod_sigma_sat_l`。 |
| [Choice.lean](Choice.lean) | **`hod_choice_set_l`** 与 **`hod_model_choice_l`**：对 $\mathrm{HOD}$ 中任意两两不交非空集族，在每个成员集合中选取最小 $\mathrm{OD}$ 序数定义码对应的元素；所得选择集既可由原集族唯一定义（故属于 $\mathrm{OD}$），其元素又属于原集族的遗传 $\mathrm{OD}$ 传递容器（故属于 $\mathrm{HOD}$），从而在纯 $\mathrm{ZF}$ 背景下证明 $\mathrm{HOD}$ 满足选择集公理。 |
| [Parameters.lean](Parameters.lean) | **`hb_statement_l`**、**`hp_statement_l`**、**`hb_subset_hp_l`**、**`hp_transitive_parameter_l`**：定义方括号遗传类 $\mathrm{HOD}[A]$（$\mathrm{TC}(\{x\}) \subseteq \mathrm{OD}[A]$）与圆括号遗传类 $\mathrm{HOD}(A)$（$\mathrm{TC}(\{x\}) \subseteq \mathrm{OD}(A)$）；证明 $\mathrm{HOD}[A] \subseteq \mathrm{HOD}(A)$，且当参数集 $A$ 本身传递时 $A \in \mathrm{HOD}(A)$。 |
| [Closure.lean](Closure.lean) | 证明 $\mathrm{HOD}[A]$ 与 $\mathrm{HOD}(A)$ 对空集、无序对、大并、传递闭包及与累积层 $V_\alpha$ 的秩切片 $H \cap V_\alpha$（即 $H \cap V_\alpha \in H$）封闭。 |
| [Relativization.lean](Relativization.lean) | 一阶公式向 $\mathrm{HOD}[A]$ 与 $\mathrm{HOD}(A)$ 相对化后的可定义性封闭：任意带有限个类内参数的相对化公式在类内有界容器上分离出的子集本身属于对应的 $\mathrm{OD}$ 类，进而属于对应的 $\mathrm{HOD}$ 类。 |
| [Schemas.lean](Schemas.lean) | 利用秩切片 $H \cap V_\alpha \in H$ 与背景 $\mathrm{ZF}$ 的收集模式，在不为每个元素单独挑选参数列的前提下，统一证明 $\mathrm{HOD}[A]$ 与 $\mathrm{HOD}(A)$ 满足幂集公理、全分离模式与全收集模式。 |
| [Models.lean](Models.lean) | **`ha_model_zf_l`** 与 **`hp_model_zf_l`**：组装一阶隶属结构，证明在任意 $\mathrm{ZF}$ 背景下 **$\mathrm{HOD}[A] \models \mathrm{ZF}$** 且 **$\mathrm{HOD}(A) \models \mathrm{ZF}$**。 |
| [BracketChoice.lean](BracketChoice.lean) | **`hb_model_zfc_l`**：在 $\mathrm{HOD}[A]$ 中利用固定参数 $A$ 后的单序数定义码最小元良序证明选择集公理，从而在纯 $\mathrm{ZF}$ 背景下证明 **$\mathrm{HOD}[A] \models \mathrm{ZFC}$**。 |
| [Relative.lean](Relative.lean) | **`hb_ordinal_parameter_l`**：证明当参数 $A$ 为内部序数时 $\mathrm{HOD}[A] = \mathrm{HOD}$，并建立两类参数内模型的传递包含性质。 |
| [Coding.lean](Coding.lean) | **`ob_code_bound_l`** 与 **`ob_code_graph_l`**：在纯 $\mathrm{ZF}$ 中为任意给定集合 $X$ 收集其中所有 $\mathrm{OD}[A]$ 元素所需的最小定义码上界 $\gamma$，并在 $\gamma$ 内构造所有有效定义码到 $X \cap \mathrm{OD}[A]$ 的解码满射图。 |
| [Presentation.lean](Presentation.lean) | **`hb_presentation_l`**：对任意 $x \in \mathrm{HOD}[A]$，将上述定义码满射应用于传递容器 $\mathrm{TC}(\{x\})$，把隶属关系 $\in$ 回拉到序数代码集合 $D \subseteq \gamma$ 上，证明代码域 $D$ 与回拉关系 $E \subseteq D \times D$ 均属于 $\mathrm{OD}[A]$，且解码满射恰好是良基关系 $(D, E)$ 的通用 Mostowski 关系坍塌（允许不同代码坍塌到同一对象，因此无需背景选择公理）。 |
