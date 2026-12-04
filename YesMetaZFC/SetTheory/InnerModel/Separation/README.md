# Rudimentary 闭包的有界 $\Delta_0$ 分离

[返回内模型总览](../README.md)

本目录在基础 $\mathrm{KP}$ 中证明 Jensen 的核心有限基定理：**任何对 13 项 rudimentary 基础运算封闭的传递类/集合，自动对任意带参数的 $\Delta_0$ 公式分离封闭**（参考 Jensen 手稿 Chapter 2, Theorem 2.2.15）。

---

## 模块职责与阅读顺序

证明通过对 $\Delta_0$ 公式语法作结构归纳，将任意 $n$ 元 $\Delta_0$ 公式 $\varphi(x_1, \dots, x_n)$ 在有界域 $U^n$ 上的真值集表示为 13 项基础运算的复合：

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Tuple.lean](Tuple.lean) | 有界域 $U^n$ 上基于右嵌套有序对的有限元组空间及其坐标操作在 rudimentary 闭包中的保持。 |
| [Atomic.lean](Atomic.lean) | 隶属原子 $x_i \in x_j$ 与等号原子 $x_i = x_j$ 在 $U^n$ 上的真值集可由基础运算（笛卡尔积、隶属截集、坐标重排 `mid`/`last` 与差集）直接构造。 |
| [Boolean.lean](Boolean.lean) | 否定与合取/析取联结词在 $U^n$ 上的真值集对应于 rudimentary 闭包中的差集与并集运算。 |
| [Witness.lean](Witness.lean) | 有界存在量词 $\exists y \in x_i\,\psi$ 的真值集可通过值域投影（`range`）与坐标交换从高一维真值集构造。 |
| [Enclosure.lean](Enclosure.lean) | 为 $\Delta_0$ 公式中的所有束缚变量与参数计算统一的传递包络容器。 |
| [Formula.lean](Formula.lean) | 对完整 $\Delta_0$ 公式结构归纳，在 rudimentary 闭包内构造其多变量真值表集合。 |
| [Family.lean](Family.lean) | 利用纤维运算（`fibers` / `fiber`）从多变量真值表中切出固定具体参数后的单变量纤维集合。 |
| [Bounded.lean](Bounded.lean) & [Definable.lean](Definable.lean) | **主接口 `rd_separation_l`**：证明 rudimentary 闭包对任意带参数的 $\Delta_0$ 分离封闭，从而导出 $J_{\alpha+1} = \mathop{\mathrm{rud}}\nolimits(J_\alpha \cup \{J_\alpha\})$ 包含 $J_\alpha$ 的全部一阶可定义子集 $\mathop{\mathrm{Def}}\nolimits(J_\alpha)$。 |
