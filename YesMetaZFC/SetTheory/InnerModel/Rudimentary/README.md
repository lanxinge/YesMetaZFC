# Rudimentary 基础运算、一步扩张与闭包

[返回内模型总览](../README.md)

本目录在基础 $\mathrm{KP}$ 集合论中形式化 Jensen 的 9 个 rudimentary 有限基运算与 4 个传递性辅助运算（共 13 个三元集合原语），构造一步扩张算子 $s(U)$ 与 rudimentary 闭包 $\mathop{\mathrm{rud}}\nolimits(U)$，为 $J_\alpha$ 层级、有界 $\Delta_0$ 分离与 `setfn!` 集合计算提供底层构造。

---

## 模块职责与阅读顺序

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Syntax.lean](Syntax.lean) | 13 项基础运算（无序对、差集、笛卡尔积、坐标重排 `mid`/`last`、大并、值域、隶属关系截集、纤维集族、Kuratowski 有序对、右嵌套三元组、邻接添元 `adj`、单点纤维 `fiber`）的关系规格、一阶公式与唯一性 `rd_fun_unique_l`（仅需外延性）。 |
| [Construction.lean](Construction.lean) | `rd_fun_exists_l`：在任意 $\mathrm{KP}$ 模型中显式构造全部 13 项基础运算的输出集合（保留空纤维，且对非有序对输入具备良定义性）。 |
| [Graph.lean](Graph.lean) | 证明全部 13 项基础运算均具有真正的 $\Delta_0$ 函数图（双向成员条件保证输出集合完整，不被外部容器截断）。 |
| [Tuple.lean](Tuple.lean) | 基于 Kuratowski 有序对的有限元组打包、解包与 $\Delta_0$ 保持性质。 |
| [Member.lean](Member.lean) | 13 项运算输出集合的元素级 $\Delta_0$ 特征刻画。 |
| [Bounded.lean](Bounded.lean) | 基础运算在有界容器内的封闭性与 $\Delta_0$ 绝对性，供局部微层级与凝聚引理调用。 |
| [Step.lean](Step.lean) | 一步扩张算子 $s(U) := U \cup \bigcup_{k=1}^{13} F_k[U^3]$ 的 $\Delta_0$ 关系图、$\mathrm{KP}$ 总性以及当 $U$ 传递时 $s(U)$ 保持传递性。 |
| [SetImage.lean](SetImage.lean) | 证明若传递集 $U$ 属于某个对 13 项运算封闭的容器 $C$，则一步扩张 $s(U)$ 整体作为集合也属于 $C$（`rd_step_closed_l`，无需假设 $C \models \mathrm{KP}$）。 |
| [Iteration.lean](Iteration.lean) | 沿模型内部自然数 $\omega$ 对一步扩张算子 $s$ 进行有限步迭代 $s^n(U)$ 的递归证书与单调性。 |
| [Closure.lean](Closure.lean) | 有限步迭代的并集 $\mathop{\mathrm{rud}}\nolimits(U) = \bigcup_{n \in \omega} s^n(U)$ 对全部 13 项基础运算的封闭性与传递性保持。 |
| [Hull.lean](Hull.lean) | `rd_closure_s` 与 `rd_closure_spec_l`：rudimentary 闭包的 $\Sigma_1$ 正规形、最小性、单调性与唯一性。 |
| [FamilyBound.lean](FamilyBound.lean) | 在 $\mathrm{KP}$ 下由 $\Sigma_1$ 收集为集合族的 rudimentary 闭包提供统一步数与容器界。 |
