# 内模型理论：Jensen $J$ 层级、$L(\mathbb{R})$、$\mathrm{OD}/\mathrm{HOD}$ 与可容许递归

本目录包含[集合谓词的 Jensen 层级](Jensen/README.md)、[Dodd–Jensen 核心模型](DoddJensen/README.md)、可构造宇宙 $L$（采用 Jensen 的 $J_\alpha$ 层级）、基于 C 风格 DSL 的集合可计算性理论、$J_\alpha$ 层内的统一局部 $\Sigma_1$ 良序、$\Sigma_1$ 凝聚引理与广义连续统假设（$L \models \mathrm{ZFC} + \mathrm{GCH}$）、相对可构造内模型 $L(\mathbb{R})$、序数可定义类 $\mathrm{OD}$ 与遗传序数可定义类 $\mathrm{HOD}$（含参数化版本 $\mathrm{HOD}[A]$ 与 $\mathrm{HOD}(A)$），以及弱齐性力迫扩张下的 $\mathrm{HOD}$ 比较定理。

- **导入入口**：
  - 内模型总入口：`import YesMetaZFC.SetTheory.InnerModel`
  - 弱齐性力迫 $\mathrm{HOD}$ 比较：`import YesMetaZFC.Model.Forcing.Homogeneous.HOD`（或总入口 `YesMetaZFC.Model.Forcing`）
模型内部的序数、良序、有限性和幂集都按所选模型解释。`hZF` 不包含对象理论的选择公理。涉及外部可达性或良基性的结果按各声明中的 `Acc`、`WellFounded` 前提使用。公式码和有限赋值见[模型语义导览](../../Model/README.md)。

---

## 子目录架构与阅读导航

下表按阅读顺序列出各子目录。集合谓词的逐层闭包见 Jensen，固定传递集起层的相对构造见 Relative。

| 阶段 | 子目录 | 核心数学职责 | 理论基底 |
| --- | --- | --- | --- |
| **1. 基础运算与闭包** | [Rudimentary](Rudimentary/README.md) | 9 个 Jensen 基础运算 + 4 个传递性辅助运算、$\Delta_0$ 关系图、一步扩张 $s(U)$ 与 rudimentary 闭包 $\mathop{\mathrm{rud}}\nolimits(U)$ | $\mathrm{KP}$ |
| **2. 内部超限递归** | [Recursion](Recursion/README.md) | 传递域上的 $\Delta_0$ 递归历史证书与任意 $\Sigma_1$ 全函数的内部隶属递归存在唯一性 | $\mathrm{KPi}$ |
| **3. 有界分离封闭性** | [Separation](Separation/README.md) | 基于有限基真值表与参数纤维的 $\Delta_0$ 有界分离，证明 rudimentary 闭包对 $\Delta_0$ 分离封闭 | $\mathrm{KP}$ |
| **4. $J_\alpha$ 层级与 $L$ 模型** | [Jensen](Jensen/README.md) | $J_\alpha$ 层级方程、并类 $L \models \mathrm{KP} + V=L$（$\mathrm{KPi}$ 背景），以及结合 Lévy 反射证明 $L \models \mathrm{ZFC} + V=L$（$\mathrm{ZF}$ 背景） | $\mathrm{KPi}$ / $\mathrm{ZF}$ |
| **5. 集合可计算性与 DSL** | [Computation](Computation/README.md) | 集合程序 `Cp_code`、`setfn!` C 风格宏、$\Delta_0$ 判定与 $\Sigma_1$ 见证验证编译、$J$-搜索程序 `Cs_code` 及 $\Delta_1$ 可定义性等价定理 | $\mathrm{KP}$ / $\mathrm{KPi}+V=L$ |
| **6. 构造推导码与全局良序** | [ProofCode](ProofCode/README.md) | 模型内部编码的 $J$-构造推导树、覆盖性定理（$x \in L \iff \text{有推导码}$）及按最小推导码名 $(\alpha,n,c)$ 排序的 $L$ 全局 $\Delta_1$ 良序 `lo_*` | $\mathrm{KPi}$ |
| **7. 统一局部 $\Sigma_1$ 良序** | [Order](Order/README.md) | 有序微层级 $S(U) = s(U \cup \{U\})$ 的端延拓递归、宏观层 $J_\alpha$ 截口识别，以及无需单层可容许性的 $J_\alpha$ 层内统一局部 $\Sigma_1/\Delta_1$ 良序与同层初段定理 `jh_*` | $\mathrm{KPi}$ |
| **8. $\Sigma_1$ 凝聚引理** | [Condensation](Condensation/README.md) | 外延 $\Sigma_1$ 初等子结构 $X \prec_{\Sigma_1} J_\alpha$ 向唯一宏观层 $J_\beta$ 的 Mostowski 传递坍塌凝聚引理与高度单射界 $\beta \hookrightarrow X$ | $\mathrm{KPi}$ / $\mathrm{ZF}$ |
| **9. $L$ 中的 $\mathrm{GCH}$** | [GCH](GCH/README.md) | 结合 $\kappa$-小初等壳、$\Sigma_1$ 凝聚、$\lvert J_{\kappa^+}\rvert \le \kappa^+$ 与 Hartogs 上界，在纯 $\mathrm{ZF}$ 背景下证明 $L \models \mathrm{ZFC} + \mathrm{GCH}$ | $\mathrm{ZF}$ |
| **10. 相对构造与 $L(A,\mathbb R)$** | [Relative](Relative/README.md) | 传递集上的相对 Jensen 层级、规范内模型 $L(A,\mathbb R)\models\mathrm{ZF}$、博弈收益集呈示与最小坏码提取 | $\mathrm{KPi}$ / $\mathrm{ZF}$ |
| **11. 序数可定义类 $\mathrm{OD}$** | [OD](OD/README.md) | 基于内部 $V_\theta$ 满足关系的 $\mathrm{OD}$ 定义、单序数定义码、$\Sigma_2$ 复杂度、最小码良序及带参数版本 $\mathrm{OD}[A]$ 与 $\mathrm{OD}(A)$ | $\mathrm{ZF}$ |
| **12. 遗传序数可定义类 $\mathrm{HOD}$** | [HOD](HOD/README.md) | $\mathrm{HOD}$ 的 $\Sigma_2$ 定义与选择公理、$\mathrm{HOD}[A] \models \mathrm{ZFC}$、$\mathrm{HOD}(A) \models \mathrm{ZF}$ 及用于弱齐性力迫比较的序数良基关系呈现 | $\mathrm{ZF}$ |
| **13. Dodd–Jensen 核心模型** | [DoddJensen](DoddJensen/README.md) | 单测度迭代、鼠模型比较、`dj_core_zfc_l`、覆盖与奇异基数后继计算 | ZFC。GCH、覆盖和后继计算另用 `¬ Im_measurable_d Z` |

---

## 核心成果总览

| 研究方向 | 核心可调用入口 | 所需背景理论与结论范围 |
| --- | --- | --- |
| **$J$ 闭包、层级与可构造公理** | [Jensen/Constructibility](Jensen/Constructibility.lean)：`l_model_kpl_l`、`l_model_kpi_l` | 在 $\mathrm{KPi}$（$\mathrm{KP}$ + 完整公式成员归纳）下构造 $J_\alpha$ 并类模型 $L$，证明其满足 $\mathrm{KP} + V=L$ 及完整公式成员归纳 |
| **集合谓词 $J[A]$** | [PredicateHierarchy](Jensen/PredicateHierarchy.lean)、[PredicateModel](Jensen/PredicateModel.lean) | KPi 下给出集合谓词的层方程，ZF 下并类满足 ZFC。 |
| **Dodd–Jensen 核心模型** | [CoreUniverse](DoddJensen/CoreUniverse.lean)、[CoveringTheorem](DoddJensen/CoveringTheorem.lean) | ZFC 下 `dj_core_zfc_l` 给出核心模型的 ZFC 证书。覆盖另需排除含可测基数的内模型。 |
| **基本集合计算与 `setfn!` DSL** | [Totality](Computation/Totality.lean)、[Delta0](Computation/Delta0.lean)、[Search](Computation/Search.lean)、[DSL](../../Tactic/DSL/SetFn.lean) | 在 $\mathrm{KP}$ 下实现 rudimentary 基础运算、$\Delta_0$ 公式判定与 $\Sigma_1$ 见证验证的双向编译，并提供 C 风格 `setfn!` 宏前端 |
| **$\Delta_1$ 可定义性与可计算性等价** | [Readback](Computation/Readback.lean)：`cd_equiv_l` | 在 $\mathrm{KPi} + V=L$ 下证明：由互补 $\Sigma_1$ 正规形定义的 $\Delta_1$ 关系与总 $J$-搜索布尔程序双向等价 |
| **全局及逐层局部 Jensen 良序** | [Order/Statement](Order/Statement.lean)：`jh_order_model_l`；[Uniform](Order/Uniform.lean)：`jh_local_sigma1_l` | 在 $\mathrm{KPi}$ 下构造单一无参数 $\Sigma_1$ 公式，在每个非空 $J_\alpha$ 层内定义 $\Delta_1$ 良序（无需假设单层可容许），且每个元素的完整前驱初段均留在同层 |
| **Mostowski 坍塌与 $\Sigma_1$ 凝聚** | [`jc_bounded_condensation_l`](Condensation/Size.lean) | 在 $\mathrm{KPi}$ 下证明：任意内部基数大小的 $\Sigma_1$ 初等子结构 $X \prec_{\Sigma_1} J_\alpha$ 坍缩为唯一的 $J_\beta$ 层，并给出高度单射 $\beta \to X$ |
| **$L$ 满足 $\mathrm{ZFC} + \mathrm{GCH}$** | [GCH/Model](GCH/Model.lean)：`l_model_gch_l` | 仅需背景满足 $\mathrm{ZF}$，证明同一内模型 $L$ 满足完整的 **$\mathrm{ZFC} + \mathrm{GCH}$**（后继基数与幂集均在 $L$ 内部解释） |
| **相对 Jensen 构造与 $L(A,\mathbb R)$** | [Relative](Relative/README.md) 中的 `la_model_zf_l`、`lar_model_zf_l`、`lr_model_zf_l` | 在 $\mathrm{ZF}$ 下以 $\mathrm{TC}(\{A,\mathbb R\})$ 构造规范相对内模型。空谓词时与原 $L(\mathbb R)$ 相同 |
| **实数依赖选择与完整 DC** | [LarDC](Relative/LarDC.lean)、[LarDCExact](Relative/LarDCExact.lean) | 在 ZF 中，背景的 $\mathrm{DC}_{\mathbb R}$ 等价于每个实数集参数 $A$ 都给出 $L(A,\mathbb R)\models\mathrm{DC}$。`lar_dc_d` 是 ZFC 中的推论 |
| **泛 Baire 集与决定性** | [闭句语义](../LargeCardinal/Determinacy/LarPlus.lean)、[大基数主定理](../LargeCardinal/Determinacy/LRealPlus.lean) | `wd_ub_lar_ad_plus_dc_d` 在 ZFC 加 $\omega$ 个 Woodin 与上方一个可测基数下推导 $A\in\Gamma^\infty\Rightarrow L(A,\mathbb R)\models\mathrm{AD}^+ + \mathrm{DC}$ |
| **$\mathrm{OD}/\mathrm{HOD}$、最小码与选择集** | [`od_iff_external_l`](OD/Definition.lean)、[`hod_sigma_sat_l`](HOD/Definition.lean)、[`hod_model_choice_l`](HOD/Choice.lean) | 在 $\mathrm{ZF}$ 下完成内部定义、$\Sigma_2$ 成员刻画、$\mathrm{OD}$ 最小序数代表与全局良序，以及 $\mathrm{HOD}$ 内部选择集构造 |
| **带参数内模型 $\mathrm{HOD}[A]$ 与 $\mathrm{HOD}(A)$** | [BracketChoice](HOD/BracketChoice.lean)：`hb_model_zfc_l`；[Models](HOD/Models.lean)：`hp_model_zf_l` | 在 $\mathrm{ZF}$ 下证明：固定整集参数 $A$ 的 $\mathrm{HOD}[A]$ 满足 $\mathrm{ZFC}$；允许 $A$ 的内部有限序列作参数的 $\mathrm{HOD}(A)$ 满足 $\mathrm{ZF}$ |
| **弱齐性力迫下的 $\mathrm{HOD}$ 比较** | [Homogeneous/HOD](../../Model/Forcing/Homogeneous/HOD.lean)：`whom_hod_comparison_l`、`whom_hb_comparison_l` | 在 $\mathrm{ZF}$ 下证明：若弱齐性力迫偏序具有 $\mathrm{OD}$（或 $\mathrm{OD}[A]$）呈现，则泛型扩张的 $\mathrm{HOD}$ 包含于地模型 $\mathrm{HOD}$ 的嵌入像（含 Cohen 力迫实例） |

> **说明**：上表中的模型性结论是对一阶集合论公理与公理模式的模型语义证明。可构造公理 $V=L$ 已接入一阶推导核 `Derives`，但模型语义定理本身不等同于纯句法 `Derives` 推导。理论强度的精确区分见下文 [理论与模型的分层](#2-理论与模型的分层)，待扩展方向见 [尚未完成](#尚未完成)。

---

## 1. $J$ 层级、可构造公理与集合计算接口

| 模块入口 | 已形式化的结论与前提 |
| --- | --- |
| [KP/Sigma1](../KP/Sigma1.lean) | `KP.s1_collection_l`（收集 $\Sigma_1$ 输出与见证）、`KP.d1_separation_l`（互补 $\Sigma_1$ 定义的 $\Delta_1$ 分离）、`KP.s1_image_l`（单值 $\Sigma_1$ 关系的像集）；仅需基础 $\mathrm{KP}$。 |
| [KP/Kuratowski](../KP/Kuratowski.lean) | Kuratowski 有序对编码的 $\Delta_0$ 关系图及 $\mathrm{KP}$ 中的笛卡尔积构造。 |
| [Rudimentary/Construction](Rudimentary/Construction.lean) | 9 个 Jensen 基础运算与 4 个传递性辅助运算的关系规格、一阶公式与语义对应；`rd_fun_unique_l` 仅需外延性，`rd_fun_exists_l` 在任意 $\mathrm{KP}$ 模型中构造全部 13 项运算的输出。 |
| [Rudimentary/Step](Rudimentary/Step.lean) | 13 项基础运算与一步扩张算子 $s(U)$ 的显式 $\Delta_0$ 关系图、$\mathrm{KP}$ 总性及传递性保持。 |
| [Axioms/KPInduction](../Axioms/KPInduction.lean) & [模型接口](../../Model/SetTheory/KPInduction.lean) | 显式理论扩张 $\mathrm{KPi}$（基础 $\mathrm{KP}$ + 全体一阶公式的隶属归纳模式）；`KPi.models_iff_l` 给出模型语义，`KPi.induction_d` 接入 Hilbert 推导核，`ZF.models_kpi_l` 证明任意 $\mathrm{ZF}$ 模型满足 $\mathrm{KPi}$。 |
| [Recursion/Existence](Recursion/Existence.lean) & [KP/Natural](../KP/Natural.lean) | 在 $\mathrm{KPi}$ 中证明任意 $\Sigma_1$ 全函数的内部隶属递归存在唯一性，并构造最小无穷序数 $\omega$。 |
| [Rudimentary/Hull](Rudimentary/Hull.lean) | Rudimentary 闭包 `rd_closure_s` 的 $\Sigma_1$ 正规形、封闭性、最小性、单调性与传递性保持（`rd_closure_spec_l`）。 |
| [Jensen/Hierarchy](Jensen/Hierarchy.lean) & [Bounded](Separation/Bounded.lean) | $J_\alpha$ 层级（`J_d`）的存在唯一性及零、后继、极限三条层级方程；`rd_separation_l` 由有限基真值表与参数纤维证明 $\Delta_0$ 分离封闭性。 |
| [Jensen/Class](Jensen/Class.lean) & [Model](Jensen/Model.lean) | $J$ 并类（可构造宇宙 $L$）的 $\Sigma_1$ 定义、统一层界、类内分离与序数包含性；`l_model_kp_l` 核验 $L$ 满足基础 $\mathrm{KP}$ 公理。 |
| [Jensen/Constructibility](Jensen/Constructibility.lean) | 公式相对化 `l_rel_m` 与 `l_model_kpi_l`（$L$ 满足 $\mathrm{KPi}$）；`l_jh_value_iff_l` 证明 $J_\alpha$ 层级在 $L$ 内外绝对，从而 `l_model_vl_l` 与 `l_model_kpl_l` 证明 $L \models \mathrm{KP} + V=L$。 |
| [Jensen/ZF/Model](Jensen/ZF/Model.lean) | 在背景 $\mathrm{ZF}$ 下，结合 Lévy 反射将对构造查询封闭的传递集之 $L$-截口识别为极限层 $J_\alpha$（`jl_cut_l`），依次证明 $L$ 的全分离（`l_model_full_separation_l`）、全收集（`l_model_full_collection_l`）与幂集公理（`l_model_power_l`），得到 `l_model_zfl_l`（$L \models \mathrm{ZF} + V=L$）。 |
| [Computation/Formula](Computation/Formula.lean)、[Totality](Computation/Totality.lean) | 集合计算程序码 `Cp_code`、关系求值 `Cp_eval_d` 与有界计算证书；在基础 $\mathrm{KP}$ 中证明求值唯一性与总性（`cp_eval_total_l`）。 |
| [Computation/Formula](Computation/Formula.lean)、[Delta0](Computation/Delta0.lean)、[Search](Computation/Search.lean) | 生成计算图及其补集的互补 $\Sigma_1$ 公式（即 $\Delta_1$ 图）；实现无自由变量 $\Delta_0$ 公式与判定程序的双向编译（`cp_delta_l`），以及 $\Sigma_1$ 矩阵与见证验证程序的双向编译（`cp_verifier_l`）。 |
| [DSL](../../Tactic/DSL/SetFn.lean) · [Library](Computation/Library.lean) | C 风格集合宏 `setfn!`（支持局部变量、集合布尔表达式与 `union_for` 循环）及交集、笛卡尔积等标准程序实例。 |
| [Computation/Search](Computation/Search.lean)、[Delta1](Computation/Delta1.lean) | 沿内部 $J_\alpha$ 层级扫描的搜索程序 `Cs_code`；在 $\mathrm{KP}$ 中将执行关系内部化为 $\Sigma_1$ 公式，在 $\mathrm{KPi}$ 中由内部隶属归纳证明一旦命中即存在最早停机层（`cs_scan_exists_l`）。 |
| [Computation/Delta1](Computation/Delta1.lean)、[Readback](Computation/Readback.lean) | 在 $\mathrm{KPi} + V=L$ 下实现互补 $\Sigma_1$ 正规形与总 $J$-搜索布尔程序的双向编译，`cd_equiv_l` 证明 **$\Delta_1$ 可定义性等价于 $J$-搜索可计算性**（`D1_defined_d R ↔ Cs_computable_d R`）。 |
| [ProofCode/Coverage](ProofCode/Coverage.lean) | 模型内部编码的 $J$-构造推导树（叶码引用 $J_\alpha$ 层，运算码引用 13 项基础运算）；证明语法证书与求值证书的往返、求值唯一性，以及 **`Pc_coded_d x ↔ L_d x`**（$L$ 中元素恰为有推导码的对象，`pc_coded_iff_l`）。 |

---

### 1.1 集合谓词与传递集起层

给定集合谓词 $A$，[`ra_cut_iff_l`](Jensen/PredicateStep.lean) 在基本运算中加入 $x\mapsto x\cap A$。[`ja_successor_l` 与 `ja_limit_l`](Jensen/PredicateHierarchy.lean) 分别描述 $J[A]$ 的后继和极限。背景满足 ZF 时，并类 [`ja_model_zfc_l`](Jensen/PredicateModel.lean) 满足 ZFC。类公式谓词的切片和相容性另见 [PredicateClass](Jensen/PredicateClass.lean)。

[Relative](Relative/README.md) 从给定传递集出发，应用于 $L(A)$ 和 $L(A,\mathbb R)$。引用时应说明选取的起层和后继运算。不同定义之间的逐层对应需要单独的比较定理。

## 2. 理论与模型的分层

- **$\mathrm{KP}$ 与 $\mathrm{KPi}$ 的区分**：仓库中的基础 `KP` 采用**集合**基础公理（正则公理）。而 Jensen 的可容许超限递归需要针对任意一阶公式的**公式隶属归纳模式**。在外部非良基或 $\omega$ 非标准的一般模型上，集合正则公理不能自动推出任意公式的隶属归纳；因此本库显式定义了包含完整公式隶属归纳的扩张理论 `KPi`（任意 $\mathrm{ZF}$ 模型均自动满足 `KPi`）。
- **可构造公理 $V=L$ 的表达**：`Axioms.vl_axiom` 是一条纯一阶闭句，断言“每个集合都属于某个内部序数 $\alpha$ 处的 $J_\alpha$ 层”，其中 $J_\alpha$ 由 rudimentary 有限基、内部 $\omega$ 与 $\Sigma_1$ 递归证书直接定义，不引入额外的未解释谓词符号，也不把全局良序作为外加公理。
- **$L$ 的公理验证路线**：
  1. 在背景 $\mathrm{KPi}$ 下，由有限基真值表导出 $\Delta_0$ 分离，由背景 $\Sigma_1$ 收集给出统一 $J$-层界，进而证明并类 $L$ 满足 $\mathrm{KP}$ 与完整公式隶属归纳（即 $L \models \mathrm{KPi}$）。
  2. 在 $L$ 自身的 $\mathrm{KPi}$ 实例中运行相同的 $J$-层级递归定义，利用 $\Sigma_1$ 向上绝对性与递归唯一性证明 $L$ 内部计算的 $J_\alpha$ 与背景计算的 $J_\alpha$ 完全一致，从而证得 $L \models V=L$（`l_model_kpl_l`）。
  3. 当背景满足 $\mathrm{ZF}$ 时，复用同一个结构 $L$，结合背景 Lévy 反射证明反射截口 $U \cap L$ 恰为某个极限层 $J_\alpha$，将全分离与幂集公理化归为单层内的有界相对化与 $\mathrm{KP}$ 分离，从而得到 $L \models \mathrm{ZF} + V=L$（`l_model_zfl_l`）。
- **可容许计算模型**：
  - 有限集合程序 `Cp_code` 由 13 个 rudimentary 基础运算、复合、局部绑定与集合有界并 `union_for` 组成，真值以 $\emptyset$（假）和 $\{\emptyset\}$（真）表示；其求值总性仅需基础 $\mathrm{KP}$。
  - 无界搜索程序 `Cs_code` 沿内部 $J_\alpha$ 层级逐层运行（返回 $\emptyset$ 表示继续扫描，返回 $\{y\}$ 表示以输出 $y$ 停机）。对于由两条互补 $\Sigma_1$ 正规形定义的 $\Delta_1$ 关系，编译器构造在每层 $J_\alpha$ 同时搜索正、反见证的程序：$V=L$ 保证见证必在某层出现，$\mathrm{KPi}$ 的公式隶属归纳保证存在最早停机层，从而确立 $\Delta_1$ 可定义性与总 $J$-搜索程序之间的精确等价（`cd_equiv_l`）。

---

## 3. C 风格集合计算 DSL（`setfn!`）

本模块提供 `setfn!` 宏，支持用直观的 C 风格语法编写可编译为 `Cp_code` 并自动内部化为一阶集合论公式的集合运算程序：

```lean
def cp_product_l : Cp_code 2 := setfn! (x, y) {
  return union_for (a : x) {
    return union_for (b : y) {
      set p = opair(a, b);
      return pair(p, p);
    };
  };
}
```

- **绑定与循环**：形参依次对应寄存器 `0, 1, ...`；`set` 引入局部变量绑定；`union_for (a : x) { ... }` 遍历模型内部集合 `x` 的所有元素并将各次返回值取并（不依赖外部枚举顺序，支持模型内部的无限集）。
- **内置运算符与原语**：
  - 集合运算符：空集 `{}`、差集 `-`、交集 `&`、二元并 `|`（优先级依次为 `-` > `&` > `|`）；
  - 13 个集合原语：`pair`、`diff`、`prod`、`mid`、`last`、`union`、`range`、`memrel`、`fibers`、`opair`、`triple`、`adj`、`fiber`；
  - 布尔判断：`has(x, y)`（即 $x \in y$）、`subset`、`equal`、`not`、`and`、`or`。

---

## 4. $L$ 的全局良序与 $J_\alpha$ 层内的统一局部 $\Sigma_1$ 良序

本模块提供两套完整形式化的可构造良序接口：

### 4.1 基于最小构造推导码的全局良序（[ProofCode](ProofCode/README.md) & `lo_*`）
每个可构造对象 $x \in L$ 可由内部三元组码名 $(\alpha, n, c)$ 生成（其中 $\alpha \in \mathrm{Ord}$，$n \in \omega$，$c \in \mathrm{rud}(\alpha)$ 且语法树高度 $\le n$）。按“层序数 $\alpha$ $\to$ 语法高度 $n$ $\to$ 语法树字典序 $c$”排列所有合法码名，再令每个对象 $x \in L$ 取其**唯一最小合法码名**，即诱导 $L$ 上的全局 $\Delta_1$ 良序：

| 核心声明 | 数学结论（背景仅需 $\mathrm{KPi}$） |
| --- | --- |
| `lo_lt_s` / `lo_lt_sat_l` / `lo_delta1_l` | 按最小 $J$-推导码名定义的无参数 $\Sigma_1$ 严格良序公式及其正反互补 $\Delta_1$ 判定 |
| `lo_compare_l` / `lo_trans_l` / `lo_min_l` | 严格全序性质，以及模型内任意非空 $L$-子集均存在最小元 |
| `lo_initial_s` / `lo_initial_in_l_l` | 每个 $x \in L$ 的全体严格前驱构成集合且属于 $L$，初段函数图为无参数 $\Sigma_1$ |
| `lo_universe_l` / `lo_l_model_l` | $\mathrm{KPi} + V=L$ 以及具体 Jensen 内模型 $L$ 满足全局良序一阶句子 `lo_universe_s` |

### 4.2 逐层端延拓的统一局部 $\Sigma_1$ Jensen 良序（[Order](Order/README.md) & `js_*` / `jh_*`）
为了在不假设单层 $J_\alpha$ 可容许（即不要求 $J_\alpha \models \mathrm{KP}$）的前提下获得**每一层 $J_\alpha$ 内部局部可定义**的良序，[Order](Order/README.md) 子目录沿有序微层级 $S(U) = s(U \cup \{U\})$ 按固定运算菜单与输入三元组最小原像进行端延拓（end-extension）：

| 核心声明 | 数学结论（背景仅需 $\mathrm{KPi}$，单层 $J_\alpha$ 无需满足 $\mathrm{KP}$） |
| --- | --- |
| [Order/Formula](Order/Formula.lean)：`rw_successor_correct_l` | 微后继载体的集合编码良序与端延拓性质（仅需 $\mathrm{KP}$） |
| [Order/Macro](Order/Macro.lean)：`jh_order_rep_l` | 每个宏观层 $J_\alpha$ 均精确识别为有序微层级中的特定一层，且各层均为全局序的初段 |
| [Order/Uniform](Order/Uniform.lean)：`jh_local_sigma1_l` | **统一局部 $\Sigma_1$ 可定义性**：同一条无参数 $\Sigma_1$ 公式 `js_less_s` 在每个非空 $J_\alpha$ 内部直接定义全局 Jensen 序 `Js_lt_d` 在 $J_\alpha$ 上的限制（$J_\alpha \models \texttt{js\_less\_s}(x,y) \iff \texttt{Js\_lt\_d}(x,y)$） |
| [Order/InitialSigma1](Order/InitialSigma1.lean)：`jh_initial_in_l`、`jh_initial_local_l` | 对任意 $x \in J_\alpha$，其完整全局前驱初段 $I_x = \{y : y <_J x\}$ 留在同一个 $J_\alpha$ 内，且由初段公式 `js_initial_s` 在 $J_\alpha$ 内部精确计算 |
| [Order/Statement](Order/Statement.lean)：`jh_local_delta1_l` | 正反两条 $\Sigma_1$ 比较证书在每个非空 $J_\alpha$ 层内部互补（局部 $\Delta_1$） |
| [Order/Statement](Order/Statement.lean)：`jh_order_model_l`、`js_l_model_l` | 每个非空 $J_\alpha$ 层、整个内模型 $L$ 以及 $\mathrm{KPi} + V=L$ 均满足同一条全局良序与初段集合性句子 `js_universe_s` |

---

## 5. Mostowski 坍塌、$\Sigma_1$ 凝聚与 $L \models \mathrm{ZFC} + \mathrm{GCH}$

### 5.1 Mostowski 坍塌与 $\Sigma_1$ 凝聚引理（[Condensation](Condensation/README.md)）
- **通用内部坍塌**（[SetTheory/Collapse](../Collapse.lean)）：在 $\mathrm{KPi}$ 中通过内部递归 $\pi(a) = \{\pi(b) : b \in a \cap X\}$ 构造任意外延隶属子结构 $X$ 的唯一传递坍塌值域与同构映射（`mc_collapse_l`）；在 $\mathrm{ZF}$ 中进一步证明坍塌正逆映射保持全部模型内部公式码（`mc_smaps_l`）。
- **$\Sigma_1$ 凝聚引理**（`jc_condensation_l`、`jc_bounded_condensation_l`）：在 $\mathrm{KPi}$ 下，若 $X \prec_{\Sigma_1} J_\alpha$（对带任意有限参数的“$\exists$ 见证 + $\Delta_0$ 矩阵”封闭），则 $X$ 的 Mostowski 传递坍塌必为唯一的宏观层 $J_\beta$，同时返回高度单射 $\beta \hookrightarrow X$；若传递集 $A \subseteq X$，则 $X$ 中所有 $A$ 的子集 $x \subseteq A$ 均满足 $\pi(x) = x \in J_\beta$。

### 5.2 $\mathrm{ZF}$ 背景下 $L$ 满足 $\mathrm{ZFC} + \mathrm{GCH}$（[GCH](GCH/README.md)）
`l_model_gch_l hZF` 在**仅假设背景满足 $\mathrm{ZF}$** 的条件下，证明内模型 $L$ 满足完整的 $\mathrm{ZFC} + \mathrm{GCH}$：
1. **选择公理（`l_model_zfc_l`）**：由 $L$ 的全局良序在每个非空集合中分离最小元，导出 $L$ 内部的选择集公理。
2. **基数界与子集高度界（`jh_cardinal_bound_l`、`jh_subset_bound_l`）**：在 $L \models \mathrm{ZFC} + V=L$ 内部，对任意无限基数 $\kappa$ 及子集 $x \subseteq \kappa$，构造包含 $\kappa \cup \{x\}$ 的 $\kappa$-小内部初等子模型（`selem_hull_bound_l`）。由 $\Sigma_1$ 凝聚引理知其坍塌为某个高度 $\beta < \kappa^+$ 的 $J_\beta$ 且固定 $x$，故 $\mathcal{P}(\kappa)^L \subseteq J_{\kappa^+}$。
3. **幂集等势（`js_gch_l`）**：结合 $|J_{\kappa^+}| \le \kappa^+$、Hartogs 数上界 `ZF.hartogs_power_eq_l` 与 Cantor 定理，在 $L$ 内部构造出 $\mathcal{P}(\kappa)$ 与 $\kappa^+ = \mathop{\mathrm{Hartogs}}\nolimits(\kappa)$ 之间的双射，证得 $2^\kappa = \kappa^+$。

---

## 6. 序数可定义类 $\mathrm{OD}$、$\mathrm{HOD}$ 与弱齐性力迫比较

详见 [OD 子目录导览](OD/README.md) 与 [HOD 子目录导览](HOD/README.md)。

### 6.1 无参数 $\mathrm{OD}$ 与 $\mathrm{HOD}$（[OD.lean](OD.lean)、[HOD.lean](HOD.lean)）
- **内部定义与规范单序数码**：在背景 $\mathrm{ZF}$ 中，对象 $x$ 属于 $\mathrm{OD}$（`Od_d x`）定义为存在内部累积层 $V_\theta$、内部公式自然数码与内部有限序数参数列码，使 $x$ 在 $V_\theta$ 内唯一满足该公式。`od_iff_external_l` 证明该内部谓词恰与“由标准一阶公式加序数参数在某层 $V_\theta$ 内唯一可定义”等价；`od_one_parameter_l` 通过典范序数配对将全部定义数据压缩为**单个序数定义码**。
- **$\Sigma_2$ 复杂度与全局良序**：[OD/Complexity](OD/Complexity.lean) 与 [HOD/Definition](HOD/Definition.lean) 利用累积层历史的全称 $\Delta_0$ 证书，给出 $\mathrm{OD}$ 与 $\mathrm{HOD}$（即 $\mathrm{TC}(\{x\}) \subseteq \mathrm{OD}$）的显式 $\Sigma_2$ 定义公式；按每个 $\mathrm{OD}$ 对象的最小序数定义码排序即得 $\mathrm{OD}$ 上的严格良序，并由此在 $\mathrm{ZF}$ 下证明 $\mathrm{HOD}$ 满足选择公理（`hod_model_choice_l`）。

### 6.2 参数化内模型 $\mathrm{HOD}[A]$ 与 $\mathrm{HOD}(A)$（[HOD/Models.lean](HOD/Models.lean)）
遵循 [Jech §13 (pp. 195–196)](https://daiwz.net/course/disc_math/2023/set_theory_jech.pdf#page=195) 的标准区分（其中 $A$ 为背景模型内部的任意集合）：
- **方括号版本 $\mathrm{OD}[A]$ / $\mathrm{HOD}[A]$**：仅允许将整集 $A$ 作为单个固定参数。由于固定 $A$ 后每个对象仍由单个序数码定义，最小序数码良序依然有效；**`hb_model_zfc_l`** 在背景 $\mathrm{ZF}$ 下证明 **$\mathrm{HOD}[A]$ 是完整的 $\mathrm{ZFC}$ 模型**（当 $A$ 为序数时，`hb_ordinal_parameter_l` 给出 $\mathrm{HOD}[A] = \mathrm{HOD}$）。
- **圆括号版本 $\mathrm{OD}(A)$ / $\mathrm{HOD}(A)$**：除 $A$ 外还允许使用 $A$ 中元素组成的任意内部有限序列作为参数（满足 $\mathrm{HOD}[A] \subseteq \mathrm{HOD}(A)$，且当 $A$ 传递时 $A \in \mathrm{HOD}(A)$）。**`hp_model_zf_l`** 在背景 $\mathrm{ZF}$ 下证明 **$\mathrm{HOD}(A)$ 是完整的 $\mathrm{ZF}$ 模型**。

### 6.3 弱齐性力迫下的 $\mathrm{HOD}$ 比较定理
通过将 $\mathrm{HOD}[A]$ 中元素的传递闭包 $\mathrm{TC}(\{x\})$ 回拉为序数定义码上的 $\mathrm{OD}[A]$ 良基关系（`hb_presentation_l`）并结合地模型内部的关系坍塌（`wc_collapse_l`），[Homogeneous/HOD.lean](../../Model/Forcing/Homogeneous/HOD.lean) 证明了弱齐性力迫下的 $\mathrm{HOD}$ 恢复定理：

| 核心定理 | 精确前提与结论（背景仅需 $\mathrm{ZF}$） |
| --- | --- |
| `whom_hod_comparison_l` | 设 $\mathcal{M} \models \mathrm{ZF}$，$U$ 为泛型滤子，力迫偏序呈现 $(B, R, z)$ 满足弱齐性且均属于 $\mathrm{OD}$，则扩张的 $\mathrm{HOD}$ 包含于地模型 $\mathrm{HOD}$ 的规范嵌入像：$\mathrm{HOD}^{\mathcal{M}[U]} \subseteq e[\mathrm{HOD}^{\mathcal{M}}]$（且两边序数相同）。 |
| `whom_hb_comparison_l` | 将偏序呈现的条件放宽为属于 $\mathrm{OD}[A]$，证得固定参数版本：$\mathrm{HOD}^{\mathcal{M}[U]}[e(A)] \subseteq e[\mathrm{HOD}^{\mathcal{M}}[A]]$。 |
| `cohen_hod_comparison_l` | [Cohen/HOD.lean](../../Model/Forcing/Applications/Cohen/HOD.lean)：对任意序数添加量的 Cohen 力迫自动验证弱齐性与 $\mathrm{OD}$ 呈现，直接给出 $\mathrm{HOD}^{\mathcal{M}[U]} \subseteq e[\mathrm{HOD}^{\mathcal{M}}]$。 |

---

## 尚未完成

以下为当前已实现接口之外的后续扩展课题（不作为上述已完成定理的隐含前提）：

| 待扩展课题 | 当前已具备的基础与待完成的结论 |
| --- | --- |
| **一般可容许递归语法归一化** | 已完成单存在量词 `S1_binary` 正规形及互补 $\Delta_1$ 关系与 $J$-搜索程序的等价；一般 Lévy $\Sigma_1$ 公式向该正规形的自动语法归约，以及模型内部非标准 DSL 程序码的统一解释器尚未展开。 |
| **归纳强度的进一步下探** | 当前总 $J$-搜索、$J_\alpha$ 层递归与全局良序构建在 $\mathrm{KPi}$ 上；将相关端点进一步下探至基础 $\mathrm{KP} + V=L$ 仍需独立证明。 |
| **不同 $L$/$J$ 层级定义的等价性** | 本库固定使用 13 项 rudimentary 有限基与宏观层方程 $J_0 = \emptyset$、$J_{\alpha+1} = \mathop{\mathrm{Rud}}\nolimits(J_\alpha \cup \{J_\alpha\})$、$J_\lambda = \bigcup_{\alpha < \lambda} J_\alpha$；它与一般 rudimentary 项定义或基于 $\mathop{\mathrm{Def}}\nolimits(L_\alpha)$ 的传统 Gödel $L_\alpha$ 层级之间的逐层对应尚未单独形式化。 |
| **$\mathrm{OD}$ 解码与良序图的 $\Delta_2$ 复杂度** | $\mathrm{OD}$ 与 $\mathrm{HOD}$ 成员谓词的 $\Sigma_2$ 定义已完成；解码图、最小代表图与良序图的 $\Delta_2$ 证书，以及背景 $\mathrm{OD}$ 良序在 $\mathrm{HOD}$ 内部重算的绝对性尚未认证。 |
| **无参数 `hod_model_l` 接口归并** | 已证得 $\mathrm{HOD}[A] \models \mathrm{ZFC}$（`hb_model_zfc_l`）且在序数参数 $A$ 下 $\mathrm{HOD}[A] = \mathrm{HOD}$（`hb_ordinal_parameter_l`）；将完整 $\mathrm{ZFC}$ 模型证书直接归并回无参数 `hod_model_l` 入口尚待收尾。 |
| **更广范围的力迫 $\mathrm{HOD}$ 比较** | 已完成 $\mathrm{HOD}$ 与 $\mathrm{HOD}[A]$ 的单步弱齐性比较；圆括号 $\mathrm{HOD}(A)$ 的比较及超限支撑迭代后的 $\mathrm{HOD}$ 比较尚未提供。 |

---

## 数学定义与文献来源

- **可容许性与 rudimentary 有限基**：参考 Jensen 手稿 [*Chapter 1: Transfinite Recursion Theory (§1.1)*](https://www.math.uni-bonn.de/~raesch/jensen/jensen/pdf/Jensen_Manuscript_Chapter_1_Transfinite_Recursion_Theory%29.pdf) 与 [*Chapter 2: Basic Fine Structure Theory (Theorem 2.2.15, Lemma 2.3.2)*](https://www.math.uni-bonn.de/~raesch/jensen/jensen/pdf/Jensen_Manuscript_Chapter_2_Basic_Fine_Structure_Theory.pdf)。
- **$\Sigma_1$ 凝聚引理**：参考 Jensen 经典论文 [*The Fine Structure of the Constructible Hierarchy (Lemma 2.6)*](https://www.math.cmu.edu/~laiken/papers/FineStructure.pdf#page=18)。
- **$\mathrm{OD}/\mathrm{HOD}$ 与参数化内模型**：参考 Jech, [*Set Theory (3rd Millennium Edition, §13, pp. 195–196)*](https://daiwz.net/course/disc_math/2023/set_theory_jech.pdf#page=195)。
