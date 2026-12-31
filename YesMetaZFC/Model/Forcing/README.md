# 力迫法（Forcing）、布尔完备化与泛型扩张指南

[功能目录与阅读顺序（INDEX.md）](INDEX.md) · [超限支撑迭代专题说明（ITERATION.md）](ITERATION.md)

本模块（入口 `import YesMetaZFC.Model.Forcing`，已由 `YesMetaZFC.Model` 导出）在 Lean 4 中提供从底层条件预序、正则开完备布尔代数到地模型内部名称泛型扩张、连续统假设（CH）独立性及超限支撑迭代的完整形式化框架。

---

## 1. 架构概览

本项目中的力迫法包含两套互补的层次，并共享底层偏序与布尔代数设施：

1. **宿主预序与外部布尔名称层**（`YesMetaZFC.Model.Forcing`）：
   - 对任意宿主预序构造分离商（separative quotient）与正则开集完备布尔代数（`ro_algebra_l`），建立规范稠密嵌入。
   - 复用 `Model.Boolean.BV_graph` 中的小图名称，通过滤子删除未接受边并取双模拟商，得到宿主集合结构 `SG_set` 上的解释；支持相对名称域的一阶真值对应与可数稠密族上的 Rasiowa–Sikorski 泛型滤子构造。
2. **地模型内部名称与泛型商扩张层**（`YesMetaZFC.Model.Forcing.Internal`）：
   - 在**任意**满足 $\mathrm{ZF}$ / $\mathrm{ZFC}$ 的一阶地模型 $\mathcal{M}$（不要求外部良基，不假定内部 $\omega$ 标准，无需外部小图呈现）内部，用集合编码条件偏序、内部名称（`Name_d`）、规范名称递归（`Check_d`）与带条件双模拟（`Eq_force_d`、`Mem_force_d`）。
   - 对地模型全部内部名称按泛型等价关系取商，构造与 $\mathcal{M}$ 处于 **同一类型宇宙（Type universe）** 的泛型扩张模型 `extension_l`，证明完整的一阶力迫真值定理（`forcing_truth_l`）与 $\mathrm{ZF}$ / $\mathrm{ZFC}$ 全公理模式保持定理（`preserves_zf_l`、`preserves_zfc_l`）。
   - 在此基础上实现：
     - **CH 独立性**：通过可数部分函数坍缩构造 $\mathrm{ZFC} + \mathrm{CH}$ 模型（`ch_model_l`），通过参数化 Cohen 力迫 $\mathrm{Add}(\omega,\kappa)$ 构造 $\mathrm{ZFC} + \neg\mathrm{CH}$ 模型（`not_ch_model_l`），并在一阶推导核 `Derives` 中证明 **$\mathrm{CH}$ 在 ZFC 中双侧不可证**（`ch_independent_l`）。
     - **弱齐性力迫的 $\mathrm{OD}/\mathrm{HOD}$ 比较**：在 $\mathrm{ZF}$ 背景下证明，若力迫偏序呈现属于 $\mathrm{OD}$（或 $\mathrm{OD}[A]$）且满足弱齐性，则泛型扩张的 $\mathrm{HOD}$ 包含于地模型 $\mathrm{HOD}$ 的规范嵌入像（$\mathrm{HOD}^{M[U]} \subseteq e[\mathrm{HOD}^M]$，`whom_hod_comparison_l`），并提供 Cohen 力迫实例（[Cohen/HOD.lean](Applications/Cohen/HOD.lean)）。
     - **两步力迫与超限支撑迭代**：在 $\mathrm{ZF}$ 内按任意内部序数长度构造有限支撑与可数支撑迭代（`row_iteration_l`），并在 $\mathrm{ZFC}$ 下完成**有限支撑 CCC 保持**、**可数支撑 Properness 保持**与**可数支撑可数闭保持**。

---

## 2. 文献对照与设计选择

下表说明本模块在预序、布尔完备化与模型内部力迫上的文献参考与工程取舍：

| 参考资料 | 文献内容 | 本模块的设计取舍 |
| --- | --- | --- |
| Holliday, [*Possibility Frames and Forcing for Modal Logic*](https://arxiv.org/abs/2501.11768v2) (2025) | 第 2 节以偏序上的正则开集解释部分信息，联系向下封闭集、双重伪补与正则化算子。 | 采用条件预序及显式谓词运算构造正则开完备布尔代数；模态额外关系不加入基础力迫偏序。 |
| Pierobon–Viale, [*Boolean valued models, presheaves, and étalé spaces*](https://arxiv.org/abs/2006.14852v6) | 区分保序、不相容保持、稠密映射与布尔完备化，以及 fullness 和 mixing 条件。 | 将预序映射能力分层（`PO_hom`、`PO_compat`、`PO_dense`）；分离商映射无需单射，语义定理按实际所需的 mixing 或见证条件陈述。 |
| Bezhanishvili–Holliday, [*Choice-free Stone duality*](https://arxiv.org/abs/2112.06859) | 以真滤子与正则开集表示布尔代数，避免素理想选择原则。 | 优先使用显式谓词构造正则开集与上确界，不在类型层通过超滤子选择构造模型载体数据。 |
| Gunther et al., [*The formal verification of the ctm approach to forcing*](https://arxiv.org/abs/2210.15609) (Isabelle/ZF) | 在可数传递模型（ctm）上形式化泛型扩张与 CH 独立性。 | 本库将地模型公理按需拆分，且**不要求地模型传递或外部良基**；可数性仅在自动生成泛型滤子的入口处使用。 |
| Fritz–Roberts (2026) / Lau (2024) | 二阶逻辑力迫与语言片段力迫。 | 作为未来高阶/受限片段语义的扩展参考；核心 ZFC 保持定理仍直接针对完整内部名称模型。 |

---

## 3. 核心模块与接口索引

约定：`R.le p q`（记作 $p \le q$）表示条件 $p$ 比 $q$ **更强**。`PO_pre` 仅要求自反与传递，`PO_ord` 额外包含反对称性；非空性、最大元、分离性与无原子性均按需作为独立谓词传入。

### 3.1 通用预序、正则开完备化与外部名称

| 模块位置 | 核心接口与已证明性质 |
| --- | --- |
| [Order/Tree](Order/Tree.lean) | 相容性 `Cmp_l`（存在公共加强）、不相容 `Inc_l`、向下集 `Lower_l`、反链、无原子性、稠密集与预稠密集；保序映射 `PO_hom`、保相容映射 `PO_compat` 与稠密映射 `PO_dense` 的复合及稠密开集回拉。分离序 $p \le^* q \iff \forall r\,(r \parallel p \Rightarrow r \parallel q)$ 及等价关系商 `Sep_l`；构造分离商偏序 `sep_order_l` 与保持/反射相容性的规范稠密映射 `sep_map_l`。有限序列 `List A` 按前缀延拓排序的树偏序；相容当且仅当前缀可比，任意有限长度层稠密，二元树 `List Bool` 无原子。 |
| [Boolean/Conditions](Boolean/Conditions.lean) | 任意布尔代数 `BA_alg B` 的非零元偏序 `positive_order_l`；相容等价于交非零，$p \land \neg q$ 给出分离见证。 |
| [Boolean/Completion](Boolean/Completion.lean) | 正则开集谓词 `RO_l`（向下封闭且双重伪补稳定 $j(U) = \neg_R \neg_R U = U$）；`ro_algebra_l` 显式装配交、伪补、蕴含与任意上确界，构成完备布尔代数 `CB_alg`。主向下集的正则化 `ro_principal_l p` 与规范稠密嵌入 `ro_dense_l`；布尔序恢复分离序 `Sep_le_l`，非零交恢复相容性 `Cmp_l`。 |
| [Boolean/Generic](Boolean/Generic.lean) & [External/Generic](External/Generic.lean) | 条件滤子与布尔真滤子转换、上确界见证稠密集 `sup_dense_l`；`generic_countable_l` 由 Rasiowa–Sikorski 引理构造命中指定可数稠密族的泛型滤子。 |
| [External/Truth](External/Truth.lean) | 宿主小图名称滤子求值 `val_l`、规范名称 `check_graph_l`、原子真值对应（`val_eq_iff_l`、`val_mem_iff_l`）及可数名称族泛型滤子 `name_family_generic_l`。 |
| [External/FormulaGeneric](External/FormulaGeneric.lean) | 相对名称域结构 `ext_model_l`、公式量词稠密族 `fm_dense_l`、一阶公式真值对应 `val_formula_iff_l` 及外延性/空集/基础/无穷四条基础公理核验 `ZFCBase`。 |
| [Applications/Cohen/Theory](Applications/Cohen/Theory.lean) | 二元树正则开代数 `cohen_algebra_l`；`cohen_full_extension_l` 一次生成满足相对名称域公式真值且避开给定可数旧实数族的 Cohen 滤子。 |

### 3.2 地模型内部名称、泛型商与 CH 独立性

| 模块位置 | 核心接口与已证明性质 |
| --- | --- |
| [SetTheory/Kuratowski](../../SetTheory/Kuratowski.lean) | 内部名称与内模型共用的 Kuratowski 有序对编码、单射性及三步隶属下降路径 $\rho \in \{\rho\} \in \langle \rho, b \rangle \in \sigma$。 |
| [Names/Realization](Names/Realization.lean) | 模型内部名称谓词 `Internal.Name_d` 及其对象公式 `name_m`；传递支撑分离与收集展开 `name_unfold_l`；小呈现解码与小图模型中的内部名称往返编码。 |
| [Boolean/Internal](Boolean/Internal.lean) & [Cohen/Internal](Applications/Cohen/Internal.lean) | 模型内部集合编码的布尔代数与上确界构造；Cohen 正则开条件的单射集合编码 `cohen_boolean_l` 与内部 Cohen 实数名称。 |
| [Check/SupportBound](Check/SupportBound.lean) | 内部规范名称递归 `Check_d M b x τ`（$\check{x}_b = \{\langle \check{y}_b, b \rangle : y \in^M x\}$）的存在性、唯一性、单射性及求值还原。 |
| [Atomic/Equivalence](Atomic/Equivalence.lean) | 模型内部带条件双模拟与最大双模拟关系；等号力迫 `Eq_force_d` 与隶属力迫 `Mem_force_d` 的支撑无关性、等价关系性质、隶属替换及一阶可定义性。 |
| [Extension/Isomorphism](Extension/Isomorphism.lean) | 同 universe 层级的内部名称泛型商模型 `extension_l`；原子真值定理、外延性，以及通过名称条目归纳证明的**商模型基础公理** `internal_foundation_l`（无需地模型外部良基）。 |
| [Truth/Truth](Truth/Truth.lean) | 对象语言公式的内部力迫翻译 `force_code_m`、力迫单调性/正则性，以及遍历全部内部名称的**完整一阶力迫真值定理** `forcing_truth_l`。 |
| [Extension/Choice](Extension/Choice.lean) | 有界加权名称构造、全分离模式、全收集模式、幂集名称与序数枚举选择；**`preserves_zf_l`** 与 **`preserves_zfc_l`** 证明泛型商扩张完整保持 $\mathrm{ZF}$ 与 $\mathrm{ZFC}$。 |
| [Closed/Basic](Closed/Basic.lean) & [Distributive](Distributive/README.md) | 内部可数闭偏序、$\mathrm{ZF} + \mathrm{DC}$ 下可数闭推出可数分配性；可数分配扩张不增加新实数、旧集合上的 $\omega$-序列或可数子集，反射可数性并保持 $\omega_1$。 |
| [Collapse/Iteration](Collapse/Iteration.lean) & [Continuum/CH](Applications/Continuum/CH.lean) | 可数部分函数坍缩偏序的可数闭性与泛型满射名称；构造满足 $\mathrm{ZFC} + \mathrm{CH}$ 的扩张 `ch_extension_l` 与无前提模型存在定理 `ch_model_l`。 |
| [CCC/Bounds](CCC/Bounds.lean) | 有限部分函数偏序的内部可数链条件（CCC）、可定义碰撞控制、可能原像基数上界反射与所有旧无限基数保持。 |
| [Cohen/Add](Applications/Cohen/Add.lean) & [Continuum/NotCH](Applications/Continuum/NotCH.lean) | 参数化 Cohen 力迫 $\mathrm{Add}(\omega,\kappa)$ 添加 $\kappa$ 个互异新实数并保持无限基数；默认取 $\kappa = \omega_2$ 构造 $\mathrm{ZFC} + \neg\mathrm{CH}$ 模型 `not_ch_model_l`。 |
| [Continuum/Independence](Applications/Continuum/Independence.lean) | 将 $\mathrm{ZFC} + \mathrm{CH}$ 与 $\mathrm{ZFC} + \neg\mathrm{CH}$ 两侧模型接入一阶推导核 `Derives`，证明 **`ch_independent_l`**（CH 双侧不可证）与 **`ch_consistency_l`**。 |
| [Laver/Internal](Applications/Laver/Internal/README.md) | 任意 ZFC 地模型中，理想 Laver 力迫满足可数近似，新鲜函数谱恰为 $\{\omega\}$。`Internal.Laver.general_l` 给出偏序和泛型商结论，`fresh_d` 与 `question_7_18_d` 给出[一般定理和密度零特例的原 ZFC 推导](../../../markdown/FRESH_FUNCTIONS.md)。 |

---

## 4. 关键机制与调用示例

### 4.1 预序完备化与外部相对名称域

固定任意预序 `R : PO_pre P`，可直接调用分离商 `R.sep_order_l` 与正则开完备布尔代数 `R.ro_algebra_l : Boolean.CB_alg R.RO_l`。伪补与正则化算子定义为：

$$
\neg_R D(p) \iff \forall q \le p\;\neg D(q), \qquad j(D) = \neg_R \neg_R D.
$$

对于外部名称，求值沿名称图递归删除未被滤子 $U$ 接受的边并取双模拟商：

$$
\tau^U = \{\sigma^U \mid (\sigma, b) \in \tau,\ b \in U\}.
$$

例如，在宿主可数相对名称域 `cohen_names_l r`（由空名称、Cohen 实数名称、$\omega$ 及给定的可数旧实数族 $r$ 生成）上构造新实数：

```lean
obtain ⟨U, hU, hp, hd, hn, ht⟩ := cohen_full_extension_l r D hD p
let ℳ := ext_model_l (cohen_names_l r) U.mem
-- cohen_ext_old_l r U n : 第 n 个旧实数属于 ℳ
-- cohen_ext_new_l r U   : Cohen 名称的求值属于 ℳ，且由 hn n 知它不同于第 n 个旧实数
-- ht φ ρ                : 相对名称域上的一阶公式真值对应
have hbase := cohen_zfc_base_l r U -- 核验外延性、空集、基础与无穷四条基础公理
```

> **注意**：`cohen_names_l r` 是有限生成的相对名称子域，仅用于展示外部名称求值与单实数对角化；**完整的 ZFC 公理模式保持**均在下面介绍的**地模型全部内部名称域**上证明。

### 4.2 地模型内部名称与规范名称递归

在任意满足 $\mathrm{ZF}$ 的地模型 $\mathcal{M}$ 中，给定内部条件集 $B$，对象 $\tau$ 是内部 $B$-名称（`Internal.Name_d M B τ`）定义为存在传递支撑集 $S \in \mathcal{M}$ 满足：

$$
\mathop{\mathrm{Name}}\nolimits_{\mathcal{M}}(B, \tau) \iff
\exists S \in \mathcal{M}\;\bigl[\tau \in^{\mathcal{M}} S \ \land\
\forall \sigma \in^{\mathcal{M}} S\;\forall p \in^{\mathcal{M}} \sigma\;
\exists \rho, b \in \mathcal{M}\;(p = \langle \rho, b \rangle \land \rho \in^{\mathcal{M}} S \land b \in^{\mathcal{M}} B)\bigr].
$$

`name_unfold_l` 证明该定义等价于标准递归刻画（$\tau$ 的每个元素均为子名称与 $B$ 中条件的 Kuratowski 有序对）。地模型对象 $x$ 在顶条件 $b \in B$ 下的规范名称 $\check{x}_b$（`Internal.Check_d M b x τ`）满足：

$$
\check{x}_b = \{\langle \check{y}_b, b \rangle : y \in^{\mathcal{M}} x\}.
$$

通过沿模型自身 $\omega$ 构造传递包络并应用内部公式成员归纳，规范名称的存在唯一性（`Internal.zf_check_l`）仅需地模型满足 $\mathrm{ZF}$，无需外部良基性：

```lean
obtain ⟨τ, hτ, hname, hunique⟩ := Internal.zf_check_l M hZF hb x
-- hb : M.mem b B
-- hτ : Internal.Check_d M b x τ，hname : Internal.Name_d M B τ
```

### 4.3 内部泛型商、力迫真值定理与 ZFC 保持

在内部名称域上，等号力迫 `Eq_force_d` 由闭支撑上的最大带条件双模拟定义，隶属力迫 `Mem_force_d` 为匹配隶属见证的稠密闭包。给定地模型泛型滤子 $U$（`Internal.Generic_d M B R z U`，即命中 $\mathcal{M}$ 内所有稠密集的滤子），对全部内部名称按

$$
s \sim_U t \iff \exists p \in U,\ p \Vdash s = t
$$

取商，即得与地模型同处于 `Type u` 的泛型商结构 `extension_l M hZF B R z U`。

- **力迫真值定理（`forcing_truth_l`）**：对任意一阶集合论公式 $\varphi$ 及名称赋值 $\rho$（解释为商模型赋值 $\eta$），有

  $$
  \mathcal{M}[U] \models \varphi[\eta] \iff \exists p \in U,\ p \Vdash_{\mathcal{M}} \varphi[\rho].
  $$

- **完整公理保持（`preserves_zf_l` / `preserves_zfc_l`）**：若 $\mathcal{M} \models \mathrm{ZF}$（或 $\mathrm{ZFC}$），则泛型商 $\mathcal{M}[U]$ 同样满足完整的 $\mathrm{ZF}$（或 $\mathrm{ZFC}$，含任意有限参数的分离与收集模式、幂集、基础公理与选择公理）：

```lean
have hExt := Internal.preserves_zfc_l O hZFC hU
-- O  : Internal.Cond_order_d M B R z（模型内部的非平凡条件预序）
-- hU : Internal.Generic_d M B R z U（地模型泛型滤子）
-- 结论：extension_l M (ZFC.models_zf_l hZFC) B R z U 满足完整 ZFC
```

### 4.4 $\mathrm{ZFC}+\mathrm{CH}$、$\mathrm{ZFC}+\neg\mathrm{CH}$ 与 CH 独立性

1. **可数闭坍缩与 $\mathrm{ZFC}+\mathrm{CH}$**：以 $\omega_1^{\mathcal{M}} \to \mathcal{P}(\omega)^{\mathcal{M}}$ 的内部可数部分函数（按反向包含排序）作力迫。由内部依赖选择（$\mathrm{DC}$）与可数闭性证明扩张不增加新实数（`no_new_reals_l`），同时泛型并给出 $\omega_1$ 到实数集的满射，从而在扩张中成立 $\mathrm{CH}$。
2. **参数化 Cohen 添加与 $\mathrm{ZFC}+\neg\mathrm{CH}$**：对任意内部指标集 $\kappa$，以 $\kappa \times \omega \to 2$ 的内部有限部分函数构造 $\mathrm{Add}(\omega,\kappa)$。通过内部有限大小归纳证明可数链条件（CCC），保持地模型所有无限基数，并生成 $\kappa$ 个互异新实数。取 $\kappa = \omega_2^{\mathcal{M}}$ 即在扩张中破坏 $\mathrm{CH}$。
3. **双侧不可证性**：对原生小图 ZFC 模型取可数初等子模型（`SetTheory.countable_ground_l`）作为公共可数地模型，自动构造上述两侧泛型滤子，结合一阶推导可靠性得到：

```lean
-- 1. 从任意外部可数的 ZFC 地模型 M 构造 ZFC + CH 与 ZFC + ¬CH 泛型扩张：
obtain ⟨B₁, R₁, U₁, hO₁, hU₁, hCH⟩ := Internal.ch_extension_l M hZFC e he
obtain ⟨B₂, R₂, U₂, hO₂, hU₂, hnCH⟩ := Internal.not_ch_extension_l M hZFC e he

-- 2. 无前提的具体模型存在性与一阶推导核中的 CH 独立性定理：
obtain ⟨N₁, hN₁⟩ := Internal.ch_model_l        -- 存在满足 ZFC + CH 的模型
obtain ⟨N₂, hN₂⟩ := Internal.not_ch_model_l    -- 存在满足 ZFC + ¬CH 的模型
have hIndep := Internal.ch_independent_l       -- ZFC ⊬ CH 且 ZFC ⊬ ¬CH
have hCons  := Internal.ch_consistency_l       -- Con(ZFC + CH) ∧ Con(ZFC + ¬CH)
```

---

## 5. 两步力迫与超限支撑迭代总览

超限支撑迭代的完整接口、证明细节与调用示例详见 **[超限支撑迭代专题说明（ITERATION.md）](ITERATION.md)**。下表概括已实现的六大核心层：

| 迭代层次 | 核心入口 | 已实现的数学构造与保持性质 |
| --- | --- | --- |
| **1. 规范名称固定点与唯一见证** | `norm_name_exists_l`、`unique_maximum_l`、`maximum_l` | 利用 $\mathrm{ZF}$ 内部累积层级从全局力迫等号类中选取最早层的**唯一规范名称**；证明 ZFC 最大值原理与 ZF 存在唯一公式的全局见证混合，使 Cohen 名称三元组（`Cohen_names_d`）与后继偏序在 $\mathrm{ZF}$ 下字面唯一确定。 |
| **2. 阶段完全嵌入与两步迭代** | `stage_extension_l`、`two_step_compose_l`、`two_step_iso_l` | 建立偏序完全嵌入下的名称搬运（`stage_nmap_l`）、原子力迫保持与泛型回拉；完成两步迭代 $P * \dot{Q}$ 的泛型滤子双向分解、名称转换、双重求值与三层条目摊平，证明**单次二步扩张与分步双重扩张同构**（`two_step_iso_l`）。 |
| **3. 坐标条件与超限支撑迭代** | `row_successor_l`、`row_limit_l`、`row_iteration_l` | 以部分函数统一表示零阶段、名称后继与有限/可数支撑极限，自动生成单调限制投影与保留尾部的条件拼接（`Row_link_d`）；给定可读取全部历史的一阶后继规则，在 $\mathrm{ZF}$ 中按超限递归构造**任意内部序数长度**的唯一迭代系统（含参数化 Cohen 实例 `cohen_iteration_l`）。 |
| **4. 有限支撑迭代与 CCC 保持** | `row_limit_union_l`、`row_iteration_ccc_exists_l`、`cohen_iteration_ccc_l` | 在 $\mathrm{ZF}$ 中将非空系统的有限支撑极限刻画为阶段直接并；在 $\mathrm{ZFC}$ 中证明两步 CCC 保持与有限尾支撑归纳下的极限 CCC 保持，由内部超限归纳导出**全阶段 CCC 保持**。 |
| **5. 内部初等提升与 Proper 迭代保持** | `ng_elementary_hull_l`、`two_step_master_decompose_l`、`row_iteration_pr_l`、`row_iteration_proper_l` | 构造可数初等子模型的泛型提升 $N[G] \prec H(\chi)[G]$ 与二步主条件双向分解；通过可定义类依赖选择（`class_indexed_choice_l`）与可数共尾前缀融合（`row_fusion_l`），由超限归纳证明任意内部区间的 **Proper 迭代引理**及交集 club 下的**全阶段 Properness 保持**，自动装配各阶段的 $\omega_1$ 保持、可数性反射、旧集合可数覆盖（`proper_set_cover_l`）与 $\omega$-共尾性保持（`proper_cf_omega_l`）。 |
| **6. 可数支撑可数闭迭代与塌缩保持** | `row_iteration_closed_l`、`closed_proper_l`、`collapse_iteration_preserves_l` | 证明两步及任意内部长度可数支撑迭代的**可数闭保持**，证明可数闭预序满足 Properness（`closed_proper_l`）；提供参数化可数闭坍缩迭代的一键构造，保证各阶段扩张不增加新实数、旧目标上的 $\omega$-序列及旧集合的新可数子集。 |

---

## 6. 构建检查与理论边界

- **全源验证**：运行 `python scripts/lean_cache.py build --native` 自动枚举并检查本目录下全部模块。
- **公理与非计算边界**：各定理所需的对象理论前提（$\mathrm{ZF}$、$\mathrm{ZF}+\mathrm{DC}$ 或 $\mathrm{ZFC}$）均由显式参数给出。元层 `Prop` 内的经典推理（如泛型滤子或见证的存在性）与 `Type` 层的模型载体构造严格分离，不引入全局 `noncomputable` 模型选择函数。关于 Lean 元层公理依赖（仅 `propext`、`Quot.sound`、`Classical.choice`）的审计结果见 [UNIFIED_VERIFICATION.md](../../../markdown/UNIFIED_VERIFICATION.md#当前-lean-公理边界)。
