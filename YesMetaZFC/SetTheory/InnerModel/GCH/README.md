# 可构造宇宙 $L$ 中的广义连续统假设（$L \models \mathrm{ZFC} + \mathrm{GCH}$）

[返回内模型总览](../README.md)

本目录（导出入口 [GCH.lean](../GCH.lean)）在**仅假设背景模型满足 $\mathrm{ZF}$**（不假设背景满足选择公理或外部良基性）的前提下，证明其内部可构造宇宙 $L$ 满足完整的 **$\mathrm{ZFC} + \mathrm{GCH}$**（对 $L$ 内部的任意无限基数 $\kappa$，其内部幂集 $\mathcal{P}(\kappa)^L$ 与内部后继基数 $\kappa^+ = \mathop{\mathrm{Hartogs}}\nolimits(\kappa)^L$ 等势）。

---

## 模块职责与证明脉络

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Bounds.lean](Bounds.lean) | 在 $\mathrm{ZF} + V=L$（已由 [Jensen/ZF/Choice.lean](../Jensen/ZF/Choice.lean) 导出 $\mathrm{AC}$）中证明两条核心基数界：<br>1. **`jh_cardinal_bound_l`**：对任意无限基数 $\kappa$ 及序数 $\alpha$，若 $\lvert \alpha\rvert \le \kappa$，则通过实例化 $\Sigma_1$ 层级递归图与有界 Σ₁ 输出大小界（[Collapse/Sigma1Bound.lean](../../Collapse/Sigma1Bound.lean) 的 `s1_value_bound_l`）证得 $\lvert J_\alpha\rvert \le \kappa$。<br>2. **`jh_subset_bound_l`**：对任意子集 $x \subseteq \kappa$，取包含 $\kappa \cup \{x\}$ 的 $\kappa$-小内部初等子模型 $X \prec J_\alpha$（`selem_hull_bound_l`）；由 $\Sigma_1$ 凝聚引理（`jc_bounded_condensation_l`）知 $X$ 坍缩为某个高度 $\beta$ 满足 $\lvert \beta\rvert \le \lvert X\rvert \le \kappa$（即 $\beta < \kappa^+$）的 $J_\beta$，且由于 $\kappa \subseteq X$ 传递，坍塌固定 $x = \pi(x) \in J_\beta \subseteq J_{\kappa^+}$。因此 **$\mathcal{P}(\kappa) \subseteq J_{\kappa^+}$**。 |
| [Model.lean](Model.lean) | 1. **`js_gch_l`** 与 **`js_gch_sentence_l`**：合并 $\mathcal{P}(\kappa) \subseteq J_{\kappa^+}$ 与 $\lvert J_{\kappa^+}\rvert \le \kappa^+$ 得到 $\lvert \mathcal{P}(\kappa)\rvert \le \kappa^+$，再结合纯 $\mathrm{ZF}$ 下的 Hartogs 幂集等势引理 `ZF.hartogs_power_eq_l`（[GeneralizedContinuum.lean](../../GeneralizedContinuum.lean)，由 Cantor 定理排除较小序型）构造出 $\mathcal{P}(\kappa)$ 与 $\kappa^+$ 之间的双射，证明 $\mathrm{ZF} + V=L \models \mathrm{GCH}$。<br>2. **`l_model_gch_l`**：将上述定理实例化到任意 $\mathrm{ZF}$ 背景模型的 Jensen 内模型 `l_model_l` 上，无额外假设地证明 **$L \models \mathrm{ZFC} + \mathrm{GCH}$**。 |
