# 序数可定义类（$\mathrm{OD}$、$\mathrm{OD}[A]$ 与 $\mathrm{OD}(A)$）

[返回内模型总览](../README.md)

本目录（导出入口 [OD.lean](../OD.lean)）在纯 $\mathrm{ZF}$ 背景下（无需背景选择公理、外部良基性或标准 $\omega$）形式化 Gödel–Myhill–Scott 的**序数可定义类 $\mathrm{OD}$** 及其两种带参数推广 **$\mathrm{OD}[A]$**（固定整集参数 $A$）与 **$\mathrm{OD}(A)$**（允许 $A$ 的内部有限序列作参数），为遗传序数可定义内模型 [HOD](../HOD/README.md) 提供定义码、$\Sigma_2$ 复杂度证书与全局良序。

---

## 核心设计：内部 $V_\theta$ 满足关系与单序数定义码

在对象语言内部不能直接对宿主 Lean 的全部公式做量词量化。因此，本目录基于 [`Model/SetTheory/Internal`](../../../Model/SetTheory/Internal/README.md) 的**模型内部满足关系**与**典范序数/自然数编码**来定义 $\mathrm{OD}$：
- 对象 $x$ 属于 $\mathrm{OD}$（`Od_d x`），当且仅当存在内部序数 $\theta$（对应累积层 $V_\theta$）、内部公式自然数码 $f \in \omega$ 以及内部有限序数参数列码 $s \in \mathrm{Ord}$，使得 $x \in V_\theta$ 且 $x$ 是 $V_\theta$ 中**唯一**满足公式码 $f(-, s)$ 的元素。
- 借助典范序数配对 `Oc_pair_d`，三元组 $(\theta, f, s)$ 可无损压缩为**单个内部序数 $c \in \mathrm{Ord}$**（单序数定义码）。按每个 $\mathrm{OD}$ 对象的**最小序数定义码**排序，即在纯 $\mathrm{ZF}$ 中获得 $\mathrm{OD}$ 上的严格全局良序。

---

## 模块职责与阅读顺序

### 1. 无参数 $\mathrm{OD}$、单序数编码、$\Sigma_2$ 复杂度与全局良序

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Syntax.lean](Syntax.lean) | 定义内部定义码求值关系，证明 `od_code_unique_l`（在 $\mathrm{ZF}$ 中同一定义码最多定义唯一的对象，与累积层、公式表及参数列的辅助见证选取无关）。 |
| [Source.lean](Source.lean) | **`od_source_l`** 与 **`od_in_iff_external_l`**：结合有限公式 Lévy 反射与宿主 AST 内部编译器，证明内部谓词 `Od_d x` 恰与“存在标准一阶公式与有限个序数参数在某层 $V_\theta$（或全宇宙）中唯一定义 $x$”等价，且更换有序对编码约定不改变 $\mathrm{OD}$ 类（`od_convention_l`）。 |
| [Code.lean](Code.lean) | **`od_eval_unique_l`** 与 **`od_one_parameter_l`**：通过典范序数配对将定义码打包为单个序数，证明每个 $\mathrm{OD}$ 对象均由同一条固定一阶公式和一个序数参数唯一指定。 |
| [Definition.lean](Definition.lean) | **`od_sat_l`**、**`od_iff_external_l`**、**`od_ordinal_l`**、**`od_rel_sat_l`**：公开一阶公式接口，证明全体序数及无参数唯一可定义对象均属于 $\mathrm{OD}$，并给出在内部传递集合结构中的相对化解释。 |
| [Separation.lean](Separation.lean) | **`od_separation_l`**：在 $\mathrm{ZF}$ 下任意给定集合 $X$ 与 $\mathrm{OD}$ 的交集 $X \cap \mathrm{OD}$ 均作为模型内部集合存在。 |
| [Complexity.lean](Complexity.lean) | **`od_sigma_complexity_l`** 与 **`od_sigma_sat_l`**：利用累积层历史的全称 $\Delta_0$ 证书（`CumulativeCertificate`）将幂集检验有界化，构造出显式的 **$\Sigma_2$ 公式**（形如 $\exists\exists\exists\exists\exists\forall\Delta_0$）并证明其与 `Od_d` 等价。 |
| [Minimum.lean](Minimum.lean) | **`od_min_exists_l`**、**`od_min_unique_l`**、**`od_min_injective_l`**：证明每个 $\mathrm{OD}$ 对象都存在唯一的最小序数定义码，且不同 $\mathrm{OD}$ 对象的最小码互异。 |
| [Order.lean](Order.lean) | 按最小序数定义码的大小诱导 $\mathrm{OD}$ 上的严格线性良序：证明每个非空 $\mathrm{OD}$ 元素集合均有最小元，且每个 $\mathrm{OD}$ 元素的全体严格前驱构成模型内部的集合。 |
| [Choice.lean](Choice.lean) | **`od_unique_parameter_l`** 与 **`od_choices_exists_l`**：证明由 $\mathrm{OD}$ 参数唯一可定义的对象仍属于 $\mathrm{OD}$，从而任意由 $\mathrm{OD}$ 元素组成的两两不交非空集族，按每项最小定义码分离出的规范选择集本身也属于 $\mathrm{OD}$。 |

### 2. 带参数的序数可定义类 $\mathrm{OD}[A]$ 与 $\mathrm{OD}(A)$

遵循 [Jech §13 (pp. 195–196)](https://daiwz.net/course/disc_math/2023/set_theory_jech.pdf#page=195)，区分固定单集合参数 $A$ 的方括号类 $\mathrm{OD}[A]$ 与允许 $A$ 的内部有限序列作参数的圆括号类 $\mathrm{OD}(A)$：

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Graph.lean](Graph.lean) | 将带参数公式的唯一定义关系限制到累积层 $V_\theta$，构造以序数编码的 $\mathrm{OD}$ 偏函数图，通过该偏函数在参数 $A$ 处的取值统一解释带参数可定义性。 |
| [Brackets.lean](Brackets.lean) | **`Ob_d`**、**`ob_iff_external_l`**、**`ob_code_l`**、**`ob_eval_unique_l`**：定义固定整集参数 $A$ 的 $\mathrm{OD}[A]$，证明其与标准一阶公式从 $A$ 及序数参数唯一可定义等价，并建立固定 $A$ 后的**单序数定义码**与最小码良序。 |
| [BinaryParameters.lean](BinaryParameters.lean) | 基于 Kuratowski 有序对合并两个固定参数：$\mathrm{OD}[A][B] = \mathrm{OD}[\langle A, B \rangle]$。 |
| [Parameters.lean](Parameters.lean) | **`ob_ordinal_parameter_l`**：证明当参数 $A$ 本身为序数（或属于 $\mathrm{OD}$）时，$\mathrm{OD}[A] = \mathrm{OD}$。 |
| [Relations.lean](Relations.lean) | **`ob_product_l`** 与 **`ob_relation_l`**：证明 $\mathrm{OD}[A]$ 对有限笛卡尔积以及由任意一阶公式在 $\mathrm{OD}[A]$ 容器上分离出的关系集合封闭。 |
| [Relative.lean](Relative.lean) | **`Op_d`** 与 **`op_statement_l`**：定义允许 $A$ 的内部有限序列 $s \in A^{<\omega}$ 作为参数的圆括号类 $\mathrm{OD}(A)$，证明 $x \in \mathrm{OD}(A) \iff \exists s \in A^{<\omega},\ x \in \mathrm{OD}[\langle A, s \rangle]$。 |
| [RelativeClosure.lean](RelativeClosure.lean) | **`oa_unique_l`** 与 **`op_member_l`**：使用内部有限序列拼接（`FiniteSequenceJoin`）证明 $\mathrm{OD}[A]$ 与 $\mathrm{OD}(A)$ 均对带有限个类内参数的唯一可定义性封闭，且 $A$ 的每个元素 $a \in A$（取单元素序列 $\langle a \rangle$）均属于 $\mathrm{OD}(A)$。 |
