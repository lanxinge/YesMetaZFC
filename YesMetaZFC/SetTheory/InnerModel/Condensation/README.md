# $\Sigma_1$ 凝聚引理（Condensation Lemma）

[返回内模型总览](../README.md)

本目录（导出入口 [Condensation.lean](../Condensation.lean)）在 $\mathrm{KPi}$ 背景下证明 Jensen 精细结构理论的核心工具——**$\Sigma_1$ 凝聚引理**：任意宏观层 $J_\alpha$ 的外延 $\Sigma_1$ 初等子结构 $X \prec_{\Sigma_1} J_\alpha$，其 Mostowski 传递坍塌必为唯一的宏观层 $J_\beta$，且层高度 $\beta$ 可单射入原集合 $X$（参考 [Jensen 1972, *The Fine Structure of the Constructible Hierarchy*, Lemma 2.6](https://www.math.cmu.edu/~laiken/papers/FineStructure.pdf#page=18)）。

---

## 模块职责与阅读顺序

通用外延隶属子结构的 Mostowski 传递坍塌 $\pi(a) = \{\pi(b) : b \in a \cap X\}$ 位于 [`YesMetaZFC/SetTheory/Collapse/`](../../Collapse.lean)。本目录将坍塌同构与 [Order](../Order/README.md) 目录的有序微层级局部 $\Sigma_1$ 证书结合：

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Queries.lean](Queries.lean) | 定义集合 $X \subseteq U$ 对 $U$ 的 $\Sigma_1$ 初等子结构条件 `S1_sub_d X U`（对带 $X$ 中任意有限参数的“单存在量词 + $\Delta_0$ 矩阵”满足 Tarski–Vaught 见证封闭），证明 $X$ 自动满足外延性、对 13 项 rudimentary 基础运算封闭，并把 $J_\alpha$ 中的局部微层历史证书回拉至 $X$。 |
| [Recognition.lean](Recognition.lean) | **`jc_rud_macro_l`**：在 $\mathrm{KPi}$ 中通过内部归纳证明，任何由其内部可见微层覆盖且对 rudimentary 运算封闭的传递集合，必定恰好等于某个宏观层 $J_\beta$。 |
| [Collapse.lean](Collapse.lean) | **`jc_condensation_l`** 与 **`jc_condensation_unique_l`**：对任意 $X \prec_{\Sigma_1} J_\alpha$，其 Mostowski 传递坍塌值域满足 `jc_rud_macro_l` 的条件，因而必等于唯一的宏观层 $J_\beta$（无需假设 $X$ 可数或背景模型外部良基）。 |
| [Size.lean](Size.lean) | **`jc_bounded_condensation_l`**：利用映射 $\gamma \mapsto J_\gamma$（对于 $\gamma < \beta$，$J_\gamma \in J_\beta$）与坍塌逆映射 $\pi^{-1} : J_\beta \to X$ 的复合，显式构造出**高度单射 $\beta \hookrightarrow X$**；同时证明若传递集 $A \subseteq X$，则 $X$ 中任意 $A$ 的子集 $x \subseteq A$ 在坍塌下不动（$\pi(x) = x \in J_\beta$）。 |
| [Internal.lean](Internal.lean) | **`jc_internal_l`** 与 **`jc_countable_hull_l`**：在背景 $\mathrm{ZF}$ / $\mathrm{ZFC}$ 下对接 [`Model/SetTheory/Internal`](../../../Model/SetTheory/Internal/README.md) 的全内部初等子模型接口 `Selem_d`，从任意可数（或 $\kappa$-小）种子一键生成初等子结构、传递坍塌层 $J_\beta$ 及返回 $J_\alpha$ 的完整内部初等嵌入。 |
