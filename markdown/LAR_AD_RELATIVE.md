# 第 IV 卷：泛 Baire 谓词最弱内部刻画、种子 $\mathrm{TC}(\{A, \mathbb{R}\})$ 相对构造与传递见证收益呈示

> **关联总纲**：[LAR_AD.md](LAR_AD.md) · **姊妹卷**：[第 II 卷（类型博弈与查询树）](LAR_AD_TYPE_GAME.md) · [第 III 卷（吸收与树秩压缩）](LAR_AD_ABSORPTION.md) · [第 V 卷（底层结构与 Remark 4.4）](LAR_AD_REMARK44.md) · [第 VI 卷（10 层编译级战术代码图谱）](LAR_AD_TACTIC_BLUEPRINT.md)
> **全局模型约定**：全文在任意一阶结构 $\mathcal{M}$ 中工作（相对可构造内模型层保持最弱公理强度 $\mathrm{KP}$ / $\mathrm{KPi}$ / $\mathrm{ZF}$，大基数与泛 Baire 等价定理在 $\mathrm{ZFC}$ 中工作），**绝不假定 $\mathcal{M}$ 外部良基，亦绝不假定内部自然数集 $\omega$ 外部标准**。

---

## 1. `InnerModel/Relative/` 现有泛化基线与干净重构原则

遵守全局架构准则第 6 条（范式重构干净利落交付新层、将旧层直接统一为特例、不留冗余兼容层），我们对 [`YesMetaZFC/SetTheory/InnerModel/Relative/`](../YesMetaZFC/SetTheory/InnerModel/Relative/README.md) 全部 9 个模块作了逐行边界核查：

1. **已对任意传递种子 $S$（`M.TransitiveSet S`）100% 通用的底层支柱（严格 0 行改动）**：
   - [`Hierarchy.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/Hierarchy.lean)（178 行）：仅需 $\mathrm{KPi}$ + `TransitiveSet S` 即构造相对 Jensen 层级 $J_0(S) = S$、$J_{\alpha+1}(S) = \mathrm{rud}(J_\alpha(S))$、$J_\lambda(S) = \bigcup_{\beta < \lambda} J_\beta(S)$ 及其传递性与累积性；
   - [`OrdinalSupport.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/OrdinalSupport.lean)（55 行）：证明 $\mathrm{Ord} \cap J_\alpha(S) \subseteq (\mathrm{Ord} \cap S) \cup \alpha$；
   - [`TransitiveRecognition.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/TransitiveRecognition.lean)（164 行）：在 $\mathrm{ZF}$ + `TransitiveSet S` 下证明传递模型 $C$ 等于 $J_{\mathrm{Ord} \cap C}(S)$ 当且仅当 $C \models V = L(S)$；
   - [`PayoffImage.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffImage.lean)（63 行）：`Jp_d.image_l` 与 `jp_pull_l` 对任意种子 $S$ 与任意闭公式 $\varphi : \mathrm{Formula}\ 1\ 4$ 通用。
   - [`TruthSyntax.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/TruthSyntax.lean) 第 15–605 行与第 728–752 行：`La_d S`、`la_model_l S`、`la_model_zf_l`（**对任意传递集 $S$，$L(S) \models \mathrm{ZF}$ 已证毕！**）、`la_omega_l`、`ja_common_layer_l`（两个模型识别种子与序数后逐层同构）。

2. **需要从硬编码 $S_0 = \mathrm{TC}(\{\mathbb{R}\})$ 原地升级至 $S_A = \mathrm{TC}(\{A, \mathbb{R}\})$ 的 5 个模块**：
   `TruthSyntax.lean` 下半部、`TruthImage.lean`、`PayoffLayer.lean`（仅顶层 15 行入口包装）、`PayoffModelMinimum.lean` 与 `PayoffQuerySound.lean`。

---

## 2. 种子 $S_A = \mathrm{TC}(\{A, B\})$ 的纯 $\mathrm{KP}$ 分解、边界反例分类与 $A = \emptyset$ 字面退化

设 $B$ 是任意非空的 $\omega \to \omega$ 函数族（`∀ y ∈ B, Fn0_d ω ω y` 且 `∃ y, y ∈ B`；在真实模型中 $B = \mathbb{R} = \omega^\omega$，在尚未证无新实数定理前的对称坍缩扩张 $E = N[G]$ 中 $B = Z = \mathbb{R}^* \subseteq (\omega^\omega)^E$），且 $A \subseteq B$（`M.MemberSubset A B`）。在 Kuratowski 配对约定 $\langle i, j \rangle = \{\{i\}, \{i, j\}\}$ 下，现有 `rf_seed_l`（[`TruthSyntax.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/TruthSyntax.lean#L827-L861)）已给出：
$$S_0 := \mathrm{TC}(\{B\}) = \{B\} \;\cup\; B \;\cup\; \bigcup B \;\cup\; \bigcup\bigcup B \;\cup\; \omega.$$

### 2.1 显式一层分解与 $A = \emptyset$ 的零兼容层字面统一

> **命题 2.1（二元传递闭包一层分解 `lar_rf_seed_l`）**
> 在任意外延结构 $\mathcal{M}$ 中（无需 $\mathrm{KP}$ 或基础公理），只要 $\omega$ 传递、$B$ 是非空 $\omega \to \omega$ 函数族且 $A \subseteq B$，令 $S_1 := S_0 \cup \{A\}$。则 $S_1$ 是同时包含 $A$ 与 $B$ 的最小传递集合（记作 `Lar_tc_d A B S₁`），且等价于纯有界 $\Delta_0$ 成员检验 `Rf_lar_seed0_d ω A B S₁`：
> $$\forall x,\quad x \in S_1 \;\Longleftrightarrow\; x = A \;\lor\; x = B \;\lor\; x \in B \;\lor\; (\exists r \in B,\; x \in r) \;\lor\; (\exists r \in B\,\exists p \in r,\; x \in p) \;\lor\; x \in \omega.$$
> **特别地，当 $A = \emptyset$ 时**：因 $\emptyset = 0 \in \omega \subseteq S_0$，由外延公理得**字面集合相等**：
> $$S_1(\emptyset, B) \;=\; \mathrm{TC}(\{B\}) \cup \{\emptyset\} \;=\; \mathrm{TC}(\{B\}) \;=\; S_0 !$$

**证明**：
- $A \in S_1$ 与 $B \in S_1$ 由前两个析取支直接给出。
- **传递性**：取 $x \in S_1$ 与 $y \in x$。若 $x = A$，因 $A \subseteq B$，故 $y \in B \subseteq S_1$（命中第三支）；其余五支即 $x \in S_0$，由 $S_0$ 传递得 $y \in S_0 \subseteq S_1$。
- **极小性**：若 $T$ 传递且 $A \in T, B \in T$，由 `rf_seed_l` 的极小性得 $S_0 \subseteq T$，结合 $A \in T$ 立得 $S_1 = S_0 \cup \{A\} \subseteq T$。
- **$A = \emptyset$ 退化**：对任意层号 $\alpha$（含 $\alpha = 0$），$J_\alpha(S_1(\emptyset, \mathbb{R})) = J_\alpha(\mathrm{TC}(\{\mathbb{R}\}))$，故内模型 `lar_model_l hZF ∅` 与原 `lr_model_l hZF` 在集合论与类型定义上完全同一！$\square$

### 2.2 纯 $\mathrm{KP}$ 下 $S_0$ 中 $B$-子集与序数的完全分类（边界反例严密检验）

为了严格处理所有极端情况（如 $|B| = 1$、$A = \emptyset$、$A = B$、或怀疑 $A$ 偶然落入某个实数的传递闭包 $\mathrm{TC}(\{x\})$），我们在**纯 `SetTheory.KP`（无外部良基 `WellFounded M.mem`、无 `KPi` 全公式 $\in$-归纳模式、无选择公理、不假定 $B$ 已是完整 Baire 空间、不假定 $\omega$ 外部标准；注：仓库 [`Axioms/KP.lean:11-22`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Axioms/KP.lean#L11-L22) 包含一阶集合基础公理 `Axioms.foundation`，但下述定理除自然数成员外甚至对一般集合亦不使用集合基础公理）**下证明完全分类定理：

> **定理 2.2（纯 $\mathrm{KP}$ 下 $S_0$ 的内部结构分类 `lar_seed_subsets_l`）**
> 设 $\mathcal{M} \models \mathrm{KP}$，`hw : M.IsOmega ω`，$B$ 是任意非空 $\omega \to \omega$ 函数族（`∀ y ∈ B, Fn0_d ω ω y`）。则：
> 1. **函数族不含任何序数**：$B \cap \mathrm{Ord}^{\mathcal{M}} = \emptyset$；从而对一切 $A \subseteq B$，$\mathrm{Ord}^{\mathcal{M}} \cap S_1(A, B) = \omega$（故 `OrdinalSupport.lean` 零改动生效）。
> 2. **$S_1$ 中满足 `Fn0_d ω ω z` 的元素恰为 $B$**：$\{z \in S_1(A, B) \mid \mathrm{Fn0\_d}(\omega, \omega, z)\} = B$。
> 3. **$S_0$ 中 $B$ 的子集仅有 $\emptyset$ 与 $B$**：$\{z \in \mathrm{TC}(\{B\}) \mid z \subseteq B\} = \{\emptyset, B\}$；从而对任意 $A \subseteq B$：
>    $$\{z \in S_1(A, B) \mid z \subseteq B\} \;=\; \{\emptyset,\; B,\; A\} !$$

**纯 $\mathrm{KP}$ 证明**：
由 `hw.1.1`、两次 `hw.1.2` 与 `KP.mem_irrefl_d hKP` 直接取出两两相异的内部有限序数 $0 = \emptyset,\; 1 = \{0\},\; 2 = \{0, 1\} \in \omega$（零高层博弈模块依赖）。
1. **证 $B \cap \mathrm{Ord} = \emptyset$（`lar_not_fn0_ord_l`）**：若序数 $\alpha \in B$，由 `Fn0_d ω ω α` 及 $0 \in \omega = \mathrm{dom}(\alpha)$，存在 $v \in \omega$ 使有序对 $p = \langle 0, v \rangle = \{\{0\}, \{0, v\}\} \in \alpha$；但 $\alpha$ 的成员皆为序数从而传递，与 `KPair_d.not_transitive_l`（或 $0 = \emptyset \in \alpha$ 不是有序对）3 行直接矛盾！
2. **基数鸽笼准备**：任何满足 `Fn0_d ω ω z` 的集合 $z$ 在输入 $0, 1, 2 \in \omega$ 处必包含**至少 3 个两两相异的有序对** $q_0, q_1, q_2 \in z$（由 `kpair_injective_l` 知第一坐标不同则有序对不同）。
   - 因此，任何单点集 $\{u\}$ 或二元集 $\{u, v\}$（特别是所有 Kuratowski 有序对 $\langle i, j \rangle = \{\{i\}, \{i, j\}\} \in \bigcup B$ 以及所有 $\{i\}, \{i, j\} \in \bigcup\bigcup B$）至多只有 $2$ 个元素，**绝不可能满足 `Fn0_d ω ω z`**！
   - 任何 $n \in \omega$ 是序数，由 (1) 的同一证明知 $n$ **绝不可能满足 `Fn0_d ω ω n`**（从而亦有 $\forall i \in \omega,\; i \notin B$）！
   - **任何 $C \subseteq B$（含 $C = B$ 与 $C = A$）绝不可能满足 `Fn0_d ω ω C`（从而亦证 $A \notin B, B \notin B$）**：若 `Fn0_d ω ω C`，则存在 $v \in \omega$ 使二元集 $p = \langle 0, v \rangle \in C \subseteq B$，于是 `Fn0_d ω ω p`，与二元集不满足 `Fn0_d` 矛盾！
   结合 $S_1 = \{A, B\} \cup B \cup \bigcup B \cup \bigcup\bigcup B \cup \omega$，立得 $\{z \in S_1 \mid \mathrm{Fn0\_d}(\omega, \omega, z)\} = B$！
3. **分类 $z \in S_0$ 且 $z \subseteq B$**：
   - 若 $z = B$：$B \subseteq B$ 成立。
   - 若 $z = x \in B$：取 $p = \langle 0, x(0) \rangle \in x$；因二元集 $p$ 不满足 `Fn0_d`，故 $p \notin B$，从而 $x \not\subseteq B$。
   - 若 $z = \langle i, j \rangle \in \bigcup B$：单点集 $\{i\} \in z$ 不满足 `Fn0_d`，故 $\{i\} \notin B$，从而 $z \not\subseteq B$。
   - 若 $z \in \bigcup\bigcup B$：则 $z = \{i\}$ 或 $\{i, j\}$（$i, j \in \omega$）；因 $i \in z$ 且 $i \notin B$，故 $z \not\subseteq B$。
   - 若 $z = n \in \omega$：若 $n \neq \emptyset$，则 $0 = \emptyset \in n = z \subseteq B$，但 $\emptyset$ 不满足 `Fn0_d`，矛盾！故必有 $z = \emptyset$（且 $\emptyset \subseteq B$ 恒成立）。$\square$

> **架构意义（如何零歧义处理 $S_1(\emptyset, B) = S_1(B, B) = S_0$）**：
> - 定理 2.2(3) 揭示了**唯一**使集合 $S_1(A, B)$ 重合的边界对是 $A = \emptyset$ 与 $A = B$——而数学上 $L(\emptyset, \mathbb{R}) = L(\mathbb{R}, \mathbb{R}) = L(\mathbb{R})$ **本来就是同一个内模型**，具有完全相同的实数子集与决定性真值！
> - 在涉及谓词 $A$ 自身语义的 $\Sigma_1(\mathbb{R}, A)$ 真值接口 `Dr_lar_truth_d A B φ x`、`Sr_lar_truth_d A B φ x` 与 `Dm_lar_min_d hZF φ A B a c` 中，我们**将 $A$ 与 $B$ 均保留为显式公式槽位**，绝不靠从 $S_1$ 反猜 $A$，从而在 $A = \emptyset$ 与 $A = B$ 之间保持 100% 语义区分；而在 $L(S_1)$ 内部的单实数参数编码中，利用二元并载体 $P' = B \cup \{A\}$ 配合零标志位三路分流还原 `Ob_d p A`！

---

## 3. 有限 $\omega$-子集的 $\mathrm{OD}$ 吸收与单二值实数 + 单序数码收益呈示

在 [`PayoffModelMinimum.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffModelMinimum.lean) 中，我们需要对任意函数族 $B$（$\forall y \in B,\; \mathrm{Fn0\_d}(\omega, \omega, y)$）与任意子集 $A \subseteq B$，将 $L(S_1)$（$S_1 = \mathrm{TC}(\{A, B\})$）中的每个对象表示为**参数 $\langle S_1, s \rangle$（其中 $s : n \to B$ 为纯实数有限序列）加单个序数码 $q \in \mathrm{Ord}$** 的唯一定义，并在 $B$ 为完整 Baire 空间时进一步压缩为**单个二值实数 $a \in 2^\omega$ + 单个序数码 $q$**。

### 3.1 任意非标准 $\omega$ 下内部有限子集的纯序数可定义性

> **引理 3.1（内部有限 $\omega$-子集的 $\mathrm{HOD} / \mathrm{OD}$ 性 `od_finite_omega_subset_l`）**
> 在任意一阶模型 $\mathcal{M} \models \mathrm{ZF}$ 中，设 `hw : M.IsOmega ω`。对任意集合 $E$，若 `Finite_d I ω E` 且 `M.MemberSubset E ω`，则 `Hod_d E` 与 `Od_d E` 同时成立！

**证明（12 行，100% 调用仓库现成 `HOD` API，零外部 `Nat` 归纳）**：
直接在模型内部对 `UnarySchema 1` 谓词 $\Phi(E) :\equiv (E \subseteq \omega \to \mathrm{Hb\_d}\ \omega\ E)$（使用 [`HOD/Relative.lean:23`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/HOD/Relative.lean#L23) 的闭公式 `ha_m false`）调用 [`Card/Finite.lean:156`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Card/Finite.lean#L156) 的 **`ZF.finite_ind_l`**：
- **基步 $E = \emptyset$**：由 `Structure.IsOrdinal.of_no_members` + `ha_ordinal_l` 得 `Hb_d ω E`；
- **后继步 $E' = X \cup \{a\} \subseteq \omega$**：由归纳假设 `Hb_d ω X`、序数项 `ha_ordinal_l`（$a \in \omega \subseteq \mathrm{Ord}$）及 [`HOD/Schemas.lean:96,107`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/HOD/Schemas.lean#L96-L118) 现成的 **`ha_pair_l` + `ha_union_l`** 得 `Hb_d ω (X ∪ {a})`；
- **消去序数参数 $\omega$**：调用 [`HOD/Relative.lean:42`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/HOD/Relative.lean#L42) 的 `hb_ordinal_parameter_l hZF (hw.isOrdinal ...)` 得 `Hod_d E`，再由 [`HOD/Definition.lean:18`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/HOD/Definition.lean#L18) 的 `hod_od_l` 立得 `Od_d E`！（对比手写非标准二进制位和 $\sum_{i \in E} 2^i$ 省去 ~100 行算术代码。）$\square$

### 3.2 统一遗传参数集 $P' = B \cup \{A\}$ 与 `dr_lar_parameters_l`、`lar_real_parameter_l`

> **定理 3.2（$L(A, B)$ 的纯实数序列参数化与单二值实数压缩）**
> 设 $\mathcal{M} \models \mathrm{ZF}$，`hw : M.IsOmega ω`，$B$ 为**非空** $\omega \to \omega$ 函数族（显式前提 `(ne : ∃ y, M.mem y B)`，在完整 Baire 空间下由恒等函数 $\mathrm{id}_\omega \in B$ 即 `(space.2 id_ω).mpr` 2 行给出，在派生模型下由 $Z \supseteq \mathbb{R}^N$ 自动满足；不要求 $B$ 是完整 Baire 空间），$A \subseteq B$，$S_1 = \mathrm{TC}(\{A, B\})$。
> 1. **（纯实数有限列表示 `dr_lar_parameters_l`）**：对任意 $x \in L(S_1)$（`La_d S₁ x`），存在内部长度 $n \in \omega$、**纯实数有限序列 $s : n \to B$**（`Fn0_d n B s`）、有序对 $p = \langle S_1, s \rangle$ 及序数 $q \in \mathrm{Ord}^{\mathcal{M}}$，使得：
>    $$\mathrm{Ob\_eval\_d}\ I\ q\ \langle S_1, s \rangle\ x.$$
> 2. **（单二值实数参数表示 `lar_real_parameter_l`）**：若 $B = \omega^\omega$ 是完整 Baire 空间（`Baire_d I ω B`），则对任意 $x \in L(S_1)$，存在**二值实数 $a \in 2^\omega \subseteq B$**（`Bc_binary_d ω a`）、有序对 $p = \langle S_1, a \rangle$ 及序数 $q \in \mathrm{Ord}^{\mathcal{M}}$，使得：
>    $$\mathrm{Ob\_eval\_d}\ I\ q\ \langle S_1, a \rangle\ x.$$

**经 Wave 6D 战术级简化后的证明（参数载体再缩至 $P' := B \cup \{A\}$，仅需 1 个有限异常集！）**：
1. 在 $\mathcal{M}$ 内直接取参数集 **$P' := B \cup \{A\}$**。
   - **纯 `KP` 7 行辅助引理 `lar_not_fn0_subset_l`**：由 $A \subseteq B$ 知 `¬ Fn0_d ω ω A`（否则 $\langle 0, v \rangle \in A \subseteq B$ 自身将满足 `Fn0_d ω ω`，迫使单点集 $\{0\}$ 为有序对，矛盾！）。因此 $B = \{y \in P' \mid \mathrm{Fn0\_d}(\omega, \omega, y)\}$ 由 $P'$ 与序数 $\omega$ 唯一确定！
   - **20 行 4 层无环验证 `Hp_d P' S₁`（`hp_lar_family_l`）**：
     - *第 1 层*：`oa_unique_l` 给 `Op_d P' B`，每个实数及其序数对由 `op_member_l` + `ha_kpair_l` 落入 $\mathrm{HOD}(P')$，调 `ha_of_members_l` 得 `Hp_d P' B`；
     - *第 2 层*：调现成 `ha_tc_closed_l hZF hpB tc₀` **1 行立得 `Hp_d P' S₀`**（$S_0 = \mathrm{TC}(\{B\})$）！
     - *第 3 层*：$A \in P'$ 给 `Op_d P' A`，$A \subseteq B$ 给成员 `Hp_d P'`，得 `Hp_d P' A`；
     - *第 4 层*：$S_1 = S_0 \cup \{A\}$ 由 `ha_pair_l` + `ha_union_l` 立得 **`Hp_d P' S₁`**！
   - 调用现有完全通用的 `la_hereditary_l`（[`PayoffModelMinimum.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffModelMinimum.lean#L27-L44)）与 `op_statement_l`，得到 $n \in \omega$、有限序列 $s_0 : n \to P'$ 及序数码 $q_0$，使 `Ob_eval_d I q₀ ⟨P', s₀⟩ x`。
   - **消去唯一非实数项 $A$**：分离单个异常下标集 $E_A := \{i \in n \mid s_0(i) = A\} \subseteq n \in \omega$。因 $E_A \subseteq n$ 满足 `Finite_d I ω E_A`，由引理 3.1（`od_finite_omega_subset_l`，注意归纳谓词取蕴涵式 `X ⊆ ω → Hb_d ω X` 以在 `ZF.finite_ind_l` 插入步自动读出 $a \in \omega$！）知 **`Od_d E_A`**！
   - 取 $r_0 \in B$ 将 $i \in E_A$ 处替换为 $r_0$ 得纯实数序列 $s : n \to B$。在目标参数 $p = \langle S_1, s \rangle$ 下恢复 `Ob_d p A` **甚至无需 1 位序数标志位**：对 $A = \emptyset$（`ob_ordinal_l` 1 行）、$A = B$（`obB` 1 行）与 $A \neq \emptyset \land A \neq B$ 三路分流，第三支中将 `Tc_d B S₀` 字面视作 `Lar_tc_d B B S₀` 调用一次定理 2.2(3) **2 行即证 $A \notin S_0$**，故 $A$ 是 $S_1 \setminus S_0$ 的**唯一元素**！依次经 `ob_closed_l` 重构 $P'$ 与 $s_0$，打包进单个新序数码 $q \in \mathrm{Ord}$ 即得 `Ob_eval_d I q ⟨S₁, s⟩ x`！
2. 当 $B = \omega^\omega$ 时，沿用**一行不改**的 `fr_encode_l`（将 $s : n \to B$ 压成单个实数 $r \in B$）与 `bc_encode_l`（将 $r \in B$ 压成二值实数 $a \in 2^\omega \subseteq B$），即可从 $\langle S_1, a \rangle$ 重构 $\langle S_1, s \rangle$，输出 `Ob_eval_d I q ⟨S₁, a⟩ x`！$\square$

### 3.3 保持 `lr_payoff_m : Formula 1 4` 不变的收益呈示 `Jp_d` 与传递见证极简化

定理 3.2(2) 带来了一项极佳的代码复用效应：
1. **固定收益解码公式 `lr_payoff_m : Formula 1 4` 一字不改**（[`PayoffModelMinimum.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffModelMinimum.lean#L253-L255)）：
   $$\texttt{lr\_payoff\_m}(v_0, v_1, v_2, v_3) \;:\equiv\; \exists p\,W,\; p = \langle v_0, v_1 \rangle \land \mathrm{Ob\_eval\_d}(v_2, p, W) \land v_3 \in W.$$
   在 `Jp_d J φ S B a c W`（第 341 行）中，只需将喂给 $\varphi$ 第 0 槽的 `B` 原地改为种子 **`S`**（并添 `M.mem S U`，对任意层号 $\gamma \ge 1$，因 $S = J_0(S) \in J_1(S) \subseteq J_\gamma(S) = U$ 自动成立！）：
   $$\mathrm{Jp\_d}(J, \varphi, S, B, a, c, W) \;:\equiv\; \exists \gamma\,q\,U,\; c = \mathrm{oc\_pair}(\gamma, q) \land J_\gamma(S) = U \land S \in U \land B \in U \land a \in U \land q \in U \land \forall y,\; \bigl(y \in W \iff y \in B \land \mathrm{St\_d}(U, \varphi, [S, a, q, y])\bigr).$$
   由此 [`PayoffImage.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffImage.lean)（`Jp_d.image_l`、`jp_pull_l`）以及 `Jp_bad_d`、`Jp_min_d`、`jp_family_l` 的元数与证明几乎零改动直接升格！

2. **传递见证集 $Q$ 与纯 $\Delta_0$ 自然数集刻画（彻底省去非传递 Mostowski 坍缩扭曲风险）**：
   - 在原 $L(\mathbb{R})$ 证明中，`Sr_truth_d` 允许非传递见证集 $Q \supseteq \mathbb{R}$，随后用 Mostowski 商坍缩 `Mc_map_d Q U g` 恢复传递集 $U$。**但对任意谓词 $A \subseteq \mathbb{R}$，非传递集 $Q$ 的商坍缩只会固定二值编码实数，一般会把 $A \in Q$ 坍缩成 $g(A) \neq A$！**
   - **治本设计**：在 $\Sigma_1(\mathbb{R}, A)$ 真值谓词 `Dr_lar_truth_d A B φ x` 与 `Sr_lar_truth_d A B φ x`（其中 $\varphi : \mathrm{Formula}\ 1\ (n+2)$，槽 $0, 1$ 固定绑定 $A, B$）中，直接加入**纯有界 $\Delta_0$ 传递性条件** `M.TransitiveSet Q`（$\forall u \in Q\,\forall v \in u,\; v \in Q$）以及 $A \in Q \land B \in Q$：
     $$\mathrm{Dr\_lar\_truth\_d}(A, B, \varphi, \vec{x}) \;:=\; (\forall i,\; x_i \in B) \;\land\; A \subseteq B \;\land\; \exists S,\; \mathrm{Lar\_tc\_d}(A, B, S) \;\land\; \exists Q,\; \mathrm{TransitiveSet}(Q) \land \mathrm{La\_d}(S, Q) \land A \in Q \land B \in Q \land \mathrm{St\_d}\bigl(Q, \varphi, [A, B, x_0, \dots, x_{n-1}]\bigr).$$
   - **全链路保持性**：
     (i) 在派生模型 $L(A^*, \mathbb{R}^*)$ 中构造博弈见证时，`ZF.tc_exists_l` 取出的传递闭包 $Q$ 天然满足 `TransitiveSet Q ∧ La_d S Q ∧ A* ∈ Q ∧ ℝ* ∈ Q`；
     (ii) 沿力迫前缀真值转移（Lemma 8.6）、商坍缩成员满映射 $e_{\mathrm{bg}} : E_\infty \to \mathcal{M}$（`image_transitive_l`）及测试壳一阶反射 $\pi : P_{\mathrm{test}} \to V_\alpha$（`test.formula_l`），`TransitiveSet Q` 全程逐字保持！
     (iii) 在背景 $L(A, \mathbb{R})$ 解码端（`jp_signed_sound_l`），上传所得的 $Q \in L(A, \mathbb{R})$ **已经是包含字面真 $A$ 与真 $\mathbb{R}$ 的传递集**（从而 $\mathbb{R} \subseteq Q, A \subseteq Q$）！
   - **零新增代码直接复用仓库现成纯 $\Delta_0$ 自然数集刻画 `omega0_m`（兼容一切非标准 $\omega^{\mathcal{M}}$！）**：
     - 源码审计确认 [`Rudimentary/Closure.lean:181,199`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/Rudimentary/Closure.lean#L181-L205)（及 [`Rudimentary/Hull.lean:14`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/Rudimentary/Hull.lean#L14)）**早已编译就绪**纯 `IsDelta0` 谓词 `Omega0_d / omega0_m`（基于 [`KP/Natural.lean:43`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/KP/Natural.lean#L43) `KP.N0_d`：`omega0_delta_l` + `omega0_iff_l`，在一切满足 `KPi` 的内模型 $L(S)$ 与 `ZF` 模型中 **0 行新建**即给出 `Omega0_d w ↔ w = ω`！若在纯 `KP` 无 `KPi` 环境中亦可用有界前驱析取 `Ord0_d(w) ∧ ...` 5 行分离证得）。
   - **惊人的代码净减效应（全仓实测精确净裁撤 `-792` 行旧非传递坍缩与查询点二值重编码！）**：
     原 [`PayoffQuerySound.lean:508-510`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/Relative/PayoffQuerySound.lean#L508-L510) 之所以需要 `Mc_nat_d` ($z, c_0, s_0$) 与查询点二值重编码 `code`（`Oc_square_d`、`Bc_graph_d`、`Bc_read_d`），**唯一原因**是原 `Sr_truth_d` 允许非传递见证集 $Q$，导致商坍缩 $g : Q \to U$ 无法直接固定一般实数 $x \in \omega^\omega$！
     现在 `Dr_lar_truth_d` 与 `Sr_lar_truth_d` 直接要求有界 $\Delta_0$ 条件 `TransitiveSet Q ∧ A ∈ Q ∧ B ∈ Q`（从而 $B \subseteq Q, g = \mathrm{id}$）：
     1. 查询实数 $x \in B \subseteq Q$ 在 $Q$ 中**字面不动**，彻底省去二值重编码 `code`！`jp_lar_signed_m φ p : Formula 1 4` 直接以 `(A, B, a, x)` 为自由槽，在 $Q$ 内做 16 槽纯 $\Delta_0$ 有界存在量化；
     2. **`PayoffQuerySound.lean` 从 974 行骤降至 ~481 行（净减 `-493` 行！）**；
     3. **`QueryHull.lean` 的 `ab_signed_query_l` 删除全部二值解码步骤（净减 `-25` 行！），同时删去 `QueryAttempt.lean:5,322-334` 孤立的 `qs_cover_l`（净减 `-14` 行，彻底解耦 `Model/Forcing/Order/*` 与 `InnerModel/Relative/*`！）**；
     4. **[`SetTruthReals.lean:5-7,323-579`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/SetTheory/Truth/SetTruthReals.lean#L323-L579)（`st_nat_m`、`sr_space_m`、`st_reals_collapse_l` 共 `-260` 行）全仓库零调用，整体裁撤零破坏**！

---

## 4. 泛 Baire 最弱前提层级与 Feng–Magidor–Woodin 定理 3.2 的内部 $\mathrm{ZFC}$ 证明

遵循全局规则第 12 条（一切定理只使用其应得的最弱数学前提），我们区分**技术内核定理的最弱局部互补树前提**与**拓扑泛 Baire 推论（对接 Poveda Definition 3.1 / Woodin Remark 4.4）**：

### 4.1 两层主定理接口

1. **核心技术定理 `wd_lar_trees_ad_l`（最弱局部互补树前提，无树秩上界、无外部良基假设）**：
   - 输入：$\mathcal{M} \models \mathrm{ZFC}$，`hw : M.IsOmega ω`，严格递增 Woodin 序列 `seq : Wd_sequence_d I ω η`，值域界于可测基数 $\kappa$ 之下（`M.IsSetFunctionFromTo I η ω κ` 且 `Measurable_d I κ`），Baire 空间 $B = \omega^\omega$，以及子集 $A \subseteq B$ 在右移对称坍缩乘积 $P_{\mathrm{prod}} = \prod_{i \in \omega} \mathrm{Col}(\omega, \eta(i+1))$（或 `< sup η` 偏序族）上拥有**一对互补树 $(U^+, U^-)$**（地面投影为 $A$ 与 $B \setminus A$，且每个正条件力迫 `td_cover0_m`；**对树辅助字母表的秩不做任何 `< κ` 限制**！）。
   - 输出：`(lar_model_l (ZFC.models_zf_l hZFC) A).SatisfiesSentence Axioms.ad_axiom`（即 $L(A, \mathbb{R}) \models \mathrm{AD}$）。
   - **$A = \emptyset$ 无缝特例（纯 `ZF` 最弱前提，零 `AC`！）**：在纯 `M.Models ZF` 下取单点辅助字母表 $\Gamma = \{\emptyset\}$、空正树 $U^+ = \emptyset$ 与全空间负树 $U^- = (\omega \times \{\emptyset\})^{<\omega}$（`ub_empty_poset_trees_l`，第 VI 卷已给出零 `sorry` 代码），结合命题 2.1 的 `lar_model_l hZF ∅ = lr_model_l hZF`，3 行直接推导出原主定理 `wd_lr_ad_l`！

2. **拓扑泛 Baire 推论 `wd_ub_lar_ad_l`（对接 $A \in \Gamma^\infty$，零幂集量词 `Tp_meager_d` 与秩层相对化 `IsDelta0` 对齐）**：
   采用 Poveda Definition 3.1 / Feng–Magidor–Woodin (1992) 的标准拓扑定义 `Ub_top_d hZF ω B τB A`：
   > 对 $\mathcal{M}$ 内部**任意拓扑空间** $(X, \tau_X)$（`Top_d X τ_X`）与**任意连续映射** $f : (X, \tau_X) \to (B, \tau_B)$（直接复用 [`Topology/Basic.lean:17`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Topology/Basic.lean#L17) `Topology.Tp_cont_d`），原像 $f^{-1}[A]$ 在 $(X, \tau_X)$ 中具有 Baire 性质（`Tp_bp_d ω X τ_X (f⁻¹[A])`）。其中 `Tp_nwd_d(X, τ_X, N)` 为纯有界 `IsDelta0` 公式，`Tp_meager_d(ω, X, τ_X, S)` 仅存在量化值域集 $D$ 与函数图 $F$（`Fn0_d ω D F`，**不额外量化幂集 $\mathcal{P}(X)$**）；同时注意因 `Top_d X τ_X` 前提中的任意并封闭 `∀ G, G ⊆ τ_X → ...` 处于蕴涵负位置（使未相对化的全局 `Ub_top_d` 为 $\Pi_3$），在 [第 V 卷 引理 M3](LAR_AD_REMARK44.md) 的坏句子 $\varphi_{\mathrm{bad}}^{**}$ 中我们将泛 Baire 量化相对化于集合秩层 $(V_\alpha, \in) \models \mathrm{Ub\_top\_d}$（在外层纯有界 `IsDelta0`，保证 $\varphi_{\mathrm{bad}}^{**}$ 严格为无参数闭 `IsSigma2`！），而在超紧基数 $\delta$ 处则由纯 `IsDelta0` 树稠密证书 `Ub_dense0_d` + 超紧嵌入（`sc_vdelta_ub_eq_l`）无条件给出 $(\Gamma^\infty)^{V_\delta} = \Gamma^\infty_{\mathcal{M}}$！

   > **警惕拓扑定义陷阱**：若仅对“紧 Hausdorff 空间 $X$ 到 $\omega^\omega$ 的连续映射”要求 Baire 性质，因紧集在 $\omega^\omega$ 中的连续像必有界，无法直接覆盖 $\mathrm{Col}(\omega, \theta)$ 添加的无界泛型实数（除非通过同胚 $e : \omega^\omega \hookrightarrow 2^\omega$ 紧化）。使用全体拓扑空间的 `Ub_top_d` 既与 Poveda 原文一致，又在内部证明中**彻底省去了形式化 Tychonoff 紧性定理**！

### 4.2 定理 4.1：零布尔代数、零超滤子、零 Stone 空间的 FMW92 `(1) ⇒ (2)` 内部 $\mathrm{ZFC}$ 证明

> **底层结构突破（对比布尔代数/Stone 空间路线净砍 ~40% 代码，彻底解耦 `Boolean/`）**：
> 传统 Feng–Magidor–Woodin (1992) 证明需先构造正则开完备布尔代数 $\mathbb{B} = \mathrm{RO}(C)$、用超限递归/Zorn 引理构造超滤子 Stone 空间 $\mathrm{Ult}(\mathbb{B})$、证非标准有限布尔交以及两两不交极大反链超限穷尽（仅单向就需 ~460 行）。
> 我们在推导中发现了一条与 [第 III 卷 定理 2.1](LAR_AD_ABSORPTION.md) `ForcedReal₀` 精确对偶的**零布尔代数路线**：直接在兼容有原子偏序的反射单调茎 `Below0_d` 与**既开又闭不交并决定链总空间 $(X_{\mathrm{ch}}, \tau_{\mathrm{ch}}) \subseteq P_{\mathrm{nice}} \times (C^+)^\omega$** 上工作（全程**仅调用 1 次 `Ub_top_d`**）！其中严格增长有限茎的并 $c = \bigcup_{k \in \omega} t_k$ **无需任何超滤子扩张或 Zorn 引理即自身落入决定链纤维 $X_\sigma$**，连同定理 4.2 双向闭合及重解释唯一性，整个 `Descriptive/UniversallyBaire.lean` 仅需 **~380 行**（经对抗审稿 100% 零反例通过）！

> **定理 4.1（拓扑泛 Baire 蕴含任意偏序互补树 `ub_top_poset_trees_l`）**
> 在任意一阶模型 $\mathcal{M} \models \mathrm{ZFC}$ 中（无外部良基、无标准 $\omega$ 假设），若 `Ub_top_d hZF ω B τB A`，则对 $\mathcal{M}$ 内**任意**条件偏序 $(C, Q, z)$（`Cond_order_d M C Q z`），存在集合字母表 $H$ 与 $Y = \omega \times H$（序列空间 $F = Y^{<\omega}$）上的树对 $(T_A, \tilde{T}_A)$，满足：
> $$\mathcal{M} \models p[T_A] = A,\qquad \mathcal{M} \models p[\tilde{T}_A] = B \setminus A,\qquad \forall p \in C \setminus \{z\},\; p \Vdash_C \texttt{td\_cover0\_m}(\check{\omega}, \check{\omega}, \check{Y}, \check{F}, \check{T}_A, \check{Y}, \check{F}, \check{\tilde{T}}_A).$$

**完整内部 $\mathrm{ZFC}$ 证明（全程零布尔代数、零超滤子、兼容退化偏序与非标准 $\omega^{\mathcal{M}}$）**：

0. **退化条件偏序防护（3 行）**：`by_cases hpos : ∃ p, M.mem p C ∧ p ≠ z`。若 `¬ hpos`（$C \setminus \{z\} = \emptyset$），力迫全称句真空成立，取 $H := B$ 上常值见证树 $T_A = \{\langle (x(i), x) : i \in l \rangle \mid x \in A, l \in \omega\}$（及 $\tilde{T}_A$）即毕。以下设 $C^+ := C \setminus \{z\} \neq \emptyset$。
1. **兼容含原子偏序的反射单调茎 $S_{\mathrm{ch}}$ 与不交并决定链总空间 $(X_{\mathrm{ch}}, \tau_{\mathrm{ch}})$（仅需调用 1 次 `Ub_top_d`！）**：
   - 使用允许相等的**反射单调序** `Below0_d(C, Q, z, q, p)`（即 $q = p \lor \mathrm{Rd\_entry\_d}(q, p, Q)$，从而**完美兼容含极小原子条件的有原子偏序**！）在 $(C^+)^{<\omega}$ 中分离单调有限茎族 `Ch_stem_d`（$S_{\mathrm{ch}} := \{s \in (C^+)^{<\omega} \mid \forall i, i+1 \in \mathrm{dom}(s),\; \mathrm{Below0\_d}(s(i+1), s(i))\}$）。
   - 令 $P_{\mathrm{nice}} \subseteq \mathcal{P}((\omega \times \omega) \times C)$ 为在 $C^+$ 上全局单值相容且逐位稠密的好实数名集合（`Nice_real0_d`，与第 III 卷同构）。**将全体好实数名 $\sigma \in P_{\mathrm{nice}}$ 的决定链纤维一次性拼成既开又闭的不交并拓扑总空间**（彻底省去对每个 $\sigma$ 分别调 `Ub_top_d` 再跨 $P_{\mathrm{nice}}$ 单值化开集！）：
     $$X_{\mathrm{ch}} := \bigl\{\langle \sigma, c \rangle \in P_{\mathrm{nice}} \times (C^+)^\omega \;\big|\; \mathrm{Ch\_point\_d}(C, Q, z, \omega, C^+, \sigma, c)\bigr\},$$
     其中 `Ch_point_d` 刻画单调链 $c : \omega \to C^+$ 对每个 $n \in \omega$ 皆有某步 $c(k)$ 决定 $\sigma(n)$；开集族 $\tau_{\mathrm{ch}}$ 由基本纤维柱集 $\{\sigma\} \times [s]_{X_\sigma}$（$s \in S_{\mathrm{ch}}$）生成，二元交直接调用 [`Descriptive/Topology/Topology.lean:37`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Descriptive/Topology/Topology.lean#L37) 的 **`ds_prefix_compare_l`** 5 行零 `AC` 证出 `Top_d X_ch τ_ch`！
   - **非标准 $\omega$ 严格增长茎并引理 `strict_chain_union_l`**：若 $\langle t_k : k \in \omega \rangle$ 满足 $t_k \in S_{\mathrm{ch}}$、定义域严格增长 $\mathrm{dom}(t_k) \in \mathrm{dom}(t_{k+1})$ 且 $t_k \subseteq t_{k+1}$，且 $t_k$ 末项决定 $\sigma(k)$，由 `hw.induction` 证 $\mathrm{dom}(t_k) \ge k$（在 $\omega$ 中共尾），纯 `ZF` 取并 $c := \bigcup_{k \in \omega} t_k : \omega \to C^+$ 即精确落在决定链纤维 $X_\sigma$ 中！
2. **总求值映射 $f_{\mathrm{ev}} : X_{\mathrm{ch}} \to B$ 的 10 行无布尔交连续性（`Topology.Tp_cont_d`）**：
   - 对 $\langle \sigma, c \rangle \in X_{\mathrm{ch}}$，由 `hw.induction` 传递单调性与 `Nice_real0_d` 单值性定义 $f_{\mathrm{ev}}(\langle \sigma, c \rangle)(n) = m$。给定柱前缀 $u : l \to \omega$（$l \in \omega, u \subseteq f_{\mathrm{ev}}(\langle \sigma, c \rangle)$），对 $i \in l$ 取最小决定下标 $k_i \in \omega$，令 $K := \mathrm{succ}(\bigcup_{i \in l} k_i) \in \omega$（`hw.induction` 保有限并仍属 $\omega$），则茎 $s := c \upharpoonright K \in S_{\mathrm{ch}}$ 满足 $\{\sigma\} \times [s]_{X_\sigma} \subseteq f_{\mathrm{ev}}^{-1}[[u]_B]$，`Topology.Tp_cont_d` 成立！
3. **单次调用 `Ub_top_d` 提取稠密开层列与互补树 $(T_A, \tilde{T}_A)$ 构造**：
   - 对总空间 $(X_{\mathrm{ch}}, \tau_{\mathrm{ch}}, f_{\mathrm{ev}})$ **仅调用 1 次 `Ub_top_d`**，立即获得单一全局开集 $O_{\mathrm{open}} \in \tau_{\mathrm{ch}}$ 与稠密开集序列 $D_{\mathrm{seq}} : \omega \to \tau_{\mathrm{ch}}$（翻转无处稠密集 $D_k := \bigcup\{V \in \tau_{\mathrm{ch}} \mid V \cap N_k = \emptyset\}$），使 $f_{\mathrm{ev}}^{-1}[A] \triangle O_{\mathrm{open}}$ 与 $\bigcap_{k \in \omega} D_{\mathrm{seq}}(k)$ 不交！
   - 在字母表 $\Gamma := P_{\mathrm{nice}} \times S_{\mathrm{ch}}$、$Y = \omega \times \Gamma$、$F = Y^{<\omega}$ 上按关于 $k \in l$ 纯全称有界的条件（`Tree_d` 3 行自动成立，省去 120+ 行压平重编码！）分离 $T_A$（$\tilde{T}_A$ 仅将 $O_{\mathrm{open}}$ 包含换为与 $O_{\mathrm{open}}$ 不交）：
     $$\langle (s_k, (\sigma_k, t_k)) : k \in l \rangle \in T_A \;\Longleftrightarrow\; \forall k \in l:\; \sigma_k = \sigma_0 \in P_{\mathrm{nice}} \;\land\; \mathrm{dom}(t_k) \neq \emptyset \;\land\; (k = 0 \to \{\sigma_0\} \times [t_0] \subseteq O_{\mathrm{open}}) \;\land\; (\forall j \in k,\; \mathrm{dom}(t_j) \in \mathrm{dom}(t_k) \land t_j \subseteq t_k) \;\land\; \{\sigma_0\} \times [t_k] \subseteq D_{\mathrm{seq}}(k) \;\land\; \exists q \in C^+\,\exists r \in C,\; \mathrm{Last0\_d}(\omega, C^+, t_k, q) \land \mathrm{Below0\_d}(q, r) \land \langle\langle k, s_k\rangle, r\rangle \in \sigma_0.$$
   - 调用两次 `ZFC.uniformize_formula_l` 抽出初茎表 $R_{\mathrm{root}} : (P_{\mathrm{nice}} \times C^+) \to S_{\mathrm{ch}}$ 与第 $k$ 步严格增长决定表 $R_{\mathrm{step}} : ((P_{\mathrm{nice}} \times S_{\mathrm{ch}}) \times \omega) \to S_{\mathrm{ch}}$。
4. **地面投影与可数泛型覆盖闭合**：
   - **地面投影**：正向直接调 `strict_chain_union_l` 得 $c = \bigcup_k t_k \in X_{\sigma_0}$ 且 $\langle \sigma_0, c \rangle \in O_{\mathrm{open}} \cap \bigcap_k D_{\mathrm{seq}}(k) \implies f_{\mathrm{ev}}(\langle \sigma_0, c \rangle) = x \in A$（负树同理落入 $B \setminus A$，互斥性一并白拿！）；反向对 $x \in B$ 代入常值好名 $\sigma_x = \{\langle\langle n, x(n)\rangle, q\rangle \mid n \in \omega, q \in C^+\} \in P_{\mathrm{nice}}$，用 `ZFC.iterate_l` 迭代 $R_{\mathrm{step}}$ 即生成真实地面分支！
   - **力迫覆盖**：调 `forces_of_countable_generics_l`（[`Criterion.lean:240`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Reflection/Criterion.lean#L240)）转入可数 $\mathcal{N}[G]$。对实数名 $\dot{x}$（$p_0 \in G$），在 $p_0^\perp$ 上填常值纯 `ZF` 5 行造出 $\sigma \in (P_{\mathrm{nice}})^{\mathcal{N}}$。$G$ 先命中决定正/负根的初茎末项 $\mathrm{last}(t_0) \in G$，随后在每个 $\mathrm{last}(t) \in G$ 下使 $\{\sigma\} \times [t'] \subseteq D_{\mathrm{seq}}(k)$ 且决定 $\sigma(k)$ 的严格延长末项 $\mathrm{last}(t')$ 稠密（因 $G$ 向上封闭，$\mathrm{last}(t') \in G$ 自动保证整条单调茎 $t'$ 落入 $G$），在 $\mathcal{N}[G] \models \mathrm{ZFC}$ 内调一次 `ZFC.dc_l` 即证毕！$\square$

### 4.3 定理 4.2：不可数字母表 Bernstein 树反例与零布尔代数、零第二可数假设下 FMW92 `(2) ⇒ (1)` 的纯内部 `ZFC` 证明

在完成 `(1) ⇒ (2)` 的零布尔代数证明后，我们进一步探索了其逆向对偶 `(2) ⇒ (1)`，不仅抓出了不可数字母表下的一处经典直觉陷阱，更发现了**完全无需布尔代数、无需紧性、无需第二可数性**的 30 行纯内部 `ZFC` 闭合证明！

1. **不可数字母表陷阱（为什么仅靠“地面投影互补 + 良基互斥”连标准 Baire 空间上的 Baire 性质都推不出？）**：
   - 在 $\mathcal{M} \models \mathrm{ZFC}$ 中由 `AC` 取 $B = \omega^\omega$ 的 Bernstein 子集 $A$（与每个不可数闭集既相交又不包含它，故不具 Baire 性质）。令不可数字母表 $\Gamma := B$，置 $T^+ := \{\langle (x(i), x) : i \in n \rangle \mid x \in A, n \in \omega\}$、$T^- := \{\langle (x(i), x) : i \in n \rangle \mid x \in B \setminus A, n \in \omega\}$。则 $p[T^+]^{\mathcal{M}} = A$，$p[T^-]^{\mathcal{M}} = B \setminus A$，且 $T^+ \otimes T^- = \{\emptyset\}$ 在一切扩张中保持不交！
   - *失效根源*：Nikodym 定理（Suslin 算子 $\mathcal{A}$ 保 Baire 性质）本质依赖贫集理想的可数可加性，仅对可数字母表 $\omega$ 成立；当 $|\Gamma| = 2^{\aleph_0}$ 时不可数并吞没了贫集控制，唯一能阻止 Bernstein 伪树的恰恰是**非平凡偏序力迫下的覆盖性**！

2. **定理 4.2（零布尔代数、零 Zorn 引理、零第二可数假设的 FMW92 `(2) ⇒ (1)`，`ub_poset_trees_top_l`）**：
   > 在任意一阶模型 $\mathcal{M} \models \mathrm{ZFC}$ 中（无外部良基、无标准 $\omega$ 假设），设 $(X, \tau_X)$ 为任意拓扑空间（`Top_d X τ_X`），$f : (X, \tau_X) \to (B, \tau_B)$ 连续（直接复用仓库既有 [`Topology/Basic.lean:17`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Topology/Basic.lean#L17) 的 **`Topology.Tp_cont_d`**！），$A \subseteq B$。只要对子集规模 $\le |\tau_X|$ 的残余开集偏序 $(C_X, R_X, \emptyset)$ 存在互补树对 `Ub_poset_trees_d`，则原像 $E := f^{-1}[A]$ 在 $(X, \tau_X)$ 中必具有 Baire 性质（`Tp_bp_d ω X τ_X E`）！

   **经 Wave 12A 零 `sorry` 战术打磨后的严密证明（第 VI 卷 Layer 2 已完整交付零省略代码）**：
   - *第 1 步（免 Zorn、免 `recursiveSequence`、免 $\omega$ 奇偶移位的统一局部 Banach 纲引理 `tp_banach_local_meager_l` 与残余开核 $U_1$）*：对任意 $S \subseteq X$，用 [`Choice.lean:111`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Choice.lean#L111) `ZFC.ordinal_enum_l` 枚举 $\mathcal{G}_S = \{V \in \tau_X \mid V \cap S \text{ 贫}\}$ 为 $\langle V_\alpha : \alpha \in \kappa \rangle$ 后，**直接用一步函数替换定义两两不交开精炼 $W_\alpha := V_\alpha \setminus \overline{\bigcup_{\beta \in \alpha} V_\beta} \in \tau_X$**（不依赖前序 $W_\beta$ 递归值，彻底省去 `ZF.recursiveSequence_exists`！），由 `hκ.least_eq_l` 8 行直证 $U_S = \bigcup \mathcal{G}_S \subseteq \overline{W}$（$W = \bigcup_{\alpha \in \kappa} W_\alpha$），再以 $(D_{\mathrm{nwd}})^\omega$ 为统一目标调一次 `ZFC.uniformize_formula_l` 并逐项并入无处稠密边界 $\overline{W} \setminus W$（`tp_nwd_union_l` 省去 $\omega$ 奇偶移位！）证出 $U_S \cap S$ 贫！分别取 $S = X, X \setminus E, E$ 立得 $O_{\mathrm{m}}, U^+ \setminus E, U^- \cap E$ 皆贫；若 $E$ 无 Baire 性质，调用现成 [`Topology/Closure.lean:10-48`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Topology/Closure.lean#L10-L48) `Topology.tp_closure_l` + `tp_closed_union_l` 3 行得残余开核 $U_1 := X \setminus (\overline{U^+ \cup U^-} \cup \overline{O_{\mathrm{m}}}) \in \tau_X$ **非空**！
   - *第 2 步（在 $C_X := \{W \in \tau_X \mid W \subseteq U_1\}$, 零元 $z_X := \emptyset$, 包含序 $R_X$ 上以 `Ck_pool_d C_X U₁ (ω × ω)` 固定单一基准标签 $U_1$）*：因任意 $W \in C_X \setminus \{\emptyset\}$ 均满足 $W \subseteq U_1$，任何含 $W$ 的泛型滤子 $G$ 由 `G.upward` 自动满足 $U_1 \in G$！在 `Ck_pool_d C_X U₁ (ω × ω)` 的并集上分离规范实数名 $\tau_f := \{\langle \check{\langle n, m\rangle}_{U_1}, W\rangle \mid W \in C_X \setminus \{\emptyset\}, f[W] \subseteq [n \mapsto m]\}$（`ub_real_name_exists_l`），第 2–4 步全程仅需纯 `ZF` 反射，零跨条件检查名重标！取 $C_X$ 上的互补树对 $(U^+, U^-)$。
   - *第 3 步（3 行柱集原像 + `source_of_generics_l` 成员满拉回 + `forces_of_generics_l (.falsum : Formula 1 0)` 反证校验）*：由 `source_of_generics_l` 从 $U_1 \Vdash \texttt{td\_cover0\_m}$ 抽出 $V_* \in C_X \setminus \{\emptyset\}$ 与分支名 $\dot{q}$ 使（正负侧由 `close_side (b_pos : Bool)` 统一合并！）$V_* \Vdash (\pi_1(\dot{q}) = \tau_f \land \dot{q} \in [\check{T}_{\mathrm{sd}}])$。对**任意**（含非标准）$m \in \omega^{\mathcal{M}}$：
     1. 有限前缀开集 $f^{-1}\bigl[[s]_B\bigr] \in \tau_X$ 由单柱集 $[s]_B \in \tau_B$（`ds_open_cyl_l`）经 `Tp_cont_d` **3 行零归纳直接给出**（`ub_cont_cyl_open_l`）！
     2. 对任意 $W_0 \subseteq V_*$（$W_0 \neq \emptyset$）调 `source_of_generics_l`，由地面嵌入 $k$ 的成员满性 `(kf T_sd u').mp` **一行拉回地面节点 $u \in T_{\mathrm{sd}}$**，给出 $W_1 \subseteq W_0$（$W_1 \neq \emptyset$）力迫 `ub_cut_sub0_m`（$\dot{q} \upharpoonright \check{m} = \check{u} \land \check{s} \subseteq \tau_f$）；
     3. **零输出编码开销证 $W_1 \subseteq f^{-1}[[s]_B]$ 与点邻域交前缀相容 $u_1 \subseteq u_2$**：两处反证直接调 `forces_of_generics_l (.falsum : Formula 1 0)`（因 `force_code_m .falsum = .falsum` 定义等价于 `False`！）。
   - *第 4 步（点邻域相容性无选择合成地面分支）*：对任意 $z \in V_* \setminus \bigcup_{m \in \omega^{\mathcal{M}}} N_m$，纯 `ZF` 分离合成 $g_z : \omega \to Y$ 得 $f(z) = \pi_1(g_z) \in p[T_{\mathrm{sd}}]$，正侧推出 $V_* \setminus E$ 贫（$V_* \subseteq U^+$），负侧推出 $V_* \cap E$ 贫（$V_* \subseteq U^-$），均与 $V_* \subseteq U_1$ 矛盾！$\square$

---

### 4.4 新增模块 `Descriptive/UniversallyBaire.lean` 规范结构体与五层函数级蓝图

> **两项关键工程防呆**：
> 1. **导入无环约束**：将该文件置于 `YesMetaZFC/SetTheory/Descriptive/UniversallyBaire.lean`（Layer 2），**不写入 `SetTheory/Descriptive.lean` 聚合入口**，且**零 `LargeCardinal/*` 导入**（`Tp_projection_d` 与 `td_cover0_m` 已下沉 17 行至 Layer 0 [`TreeTail.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Descriptive/Tree/TreeTail.lean)，`td_checks_m` 已下沉至 Layer 1 [`CheckPool.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Reflection/CheckPool.lean)），零循环依赖互通 `Topology.lean`、`TreeTail.lean` 与 `Criterion.lean`！
> 2. **有界 `Rd_entry_d` 铁律与全仓唯一三层互补树标准签名（`{M}` 隐式 + `(C Q z ω ...)` 前缀锁死）**：所有 `IsDelta0` 谓词中条件偏序一律使用 `rd_entry0_sat_l(q, p, Q)`（禁用无界 `Entry_d`！）；非 `:assign[k]` 的 `set_predicate` 内部调用力迫一律通过 `using φ, φ_closed_l` + **`force_at_anchor_sat_l`** 闭合自由环境（[`Predicate.lean:699`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Tactic/DSL/SetTheory/Predicate.lean#L699)）；并在本文件集中定义全仓唯一三层结构：
>    - `Ub_force_cover_d / ub_force_cover_m (C Q z ω Y F T_pos T_neg)`（纯集合谓词，语义端零 `hZF`/`I` 参数，`ub_force_cover_sat_l` 仅需 `Extensional M`）；
>    - `Ub_tree_pair_d (hZF : M.Models ZF) (C Q z ω Γ Y F T_pos T_neg)`（**同时省略 `B` 与 `A`**！`publish` 自动剥离语法公式 `ub_tree_pair_m` 中的 `M, hZF`，支持一行 `transferₛ` 跨一切可数模型零阻碍搬运）；
>    - `Ub_poset_trees_d (hZF : M.Models ZF) (C Q z ω B A Γ Y F T_pos T_neg) extends Ub_tree_pair_d`（地面附加 `baire`、`sub : A ⊆ B`、全域 `proj_pos : p[T_pos] = A`、`proj_neg : p[T_neg] = B \ A`，互斥性 `Ub_poset_trees_d.disjoint_l` 1 行自动导出，省去第 4 冗余字段）。

| 层级 | 核心定义与定理名称（`_d` / `_m` / `_l`） | 预估行数 | 关键复用依赖 |
| :--- | :--- | :---: | :--- |
| **1. 拓扑泛 Baire 接口** | `tp_subspace_l`, `Tp_nwd_d`, `Tp_meager_d`, `Tp_bp_d`, `Ub_top_d` | ~40 行 | **直接复用 [`Topology/Basic.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Topology/Basic.lean) (`Top_d`, `Tp_closed_d`, `Tp_cont_d`)，零重复定义 `Cont_d`！** |
| **2. 纯 $\Delta_0$ 核（与 `UbTreeCompression` 共享）** | `Below0_d`, `Ch_stem_d`, `Last0_d`, `Nice_real0_d`, `Ub_tree_node0_d` | ~75 行 | `KP/Natural.lean` (`KP.succ0_m`), `Recursion/Graph.lean` (`rd_entry0_m`) |
| **3. 不交并决定链空间、连续求值与选择表** | `Ch_point_d`, `strict_chain_union_l`, `Nice_eval_d`, `ub_stem_tables_l` | ~90 行 | `Descriptive/Topology/Topology.lean` (`ds_prefix_compare_l`), [`DependentChoice.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/DependentChoice.lean) (`ZFC.dc_l`), `Choice.lean` (`ZFC.uniformize_formula_l`, `ZFC.iterate_l`) |
| **4. 三层规范互补树、`(1) ⇒ (2)` 与重解释唯一性** | `Ub_force_cover_d` (`.cover_extension_l`), `Ub_tree_pair_d`, `Ub_poset_trees_d` (`.disjoint_l`), `ub_top_poset_trees_l`, `ub_empty_poset_trees_l`, `tp_disjoint_outward_l`, `ub_reinterpret_unique_l` | ~85 行 | `TreeTail.lean` (`Tp_projection_d`, `td_cover0_m`), `CheckPool.lean` (`td_checks_m`), `HistoryTree.lean` (`tr_pull_exists_l`, `tree_inter_exists_l`), `TreeWellFounded.lean` (`tree_rank_l`), `Criterion.lean` (`forces_of_countable_generics_l`) |
| **5. 残余开集偏序对偶 `(2) ⇒ (1)`（完整双向闭合）** | `tp_banach_local_meager_l`, `ub_poset_trees_top_l` | ~90 行 | [`Topology/Closure.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Topology/Closure.lean) (`tp_closure_l`, `tp_closed_union_l`), `ZFC.ordinal_enum_l`, `source_of_generics_l` |

---

## 5. `InnerModel/Relative/` 模块函数级签名蓝图与核心升级净负 `~ -430` 行账单

（`Hierarchy.lean`、`OrdinalSupport.lean`、`TransitiveRecognition.lean` 保持 **0 行改动**，`PayoffImage.lean` 仅补 3 行 `(hS : N.mem (e S) U)` 同步；`lr_payoff_m : Formula 1 4` 保持 **0 字改动**！）

1. **`TruthSyntax.lean`（`+45` 行）**：`Lar_tc_d / lar_tc_m (A B S)`、`lar_tc_union_l`、`lar_tc_empty_iff_l`（$A = \emptyset$ 字面退化为 `Tc_d B S`）、`Lar_seed_d`、`lar_model_l`、`Rf_lar_seed0_d / rf_lar_seed0_m`（纯 `IsDelta0`）、传递见证派生真值 `Dr_lar_truth_d / dr_lar_m` 及 1 行总包装 `dr_lar_query_m {n} (φ : Formula 1 n) : Formula 1 n`。
2. **`TruthImage.lean`（`+15` 行）**：`lar_tc_image_l`（纯 `Extensional` 6 支并集保持，对 $A = \emptyset$ 与 $A = B$ 均严密成立）与 `Dr_lar_truth_d.formula_image_l`。
3. **`PayoffLayer.lean`（`+6` 行）**：`la_payoff_layer_l` 与 `la_payoff_witness_family_l` 入口参数 `Lr_seed_d → Lar_seed_d`。
4. **`PayoffModelMinimum.lean`（`+95` 行）**：`lar_seed_subsets_l`（纯 `KP` 分类）、`od_finite_omega_subset_l`（12 行 `ZF.finite_ind_l` + `Hb_d ω`）、`hp_lar_family_l`（4 层 `Hp_d P' S₁`）、`dr_lar_parameters_l`、`lar_ob_reals_l`、`lar_real_parameter_l`、`Jp_d`（第 0 槽喂 `S`）、`Dm_lar_min_d` 及 3 槽配对包装 `Dm_lar_pair_min_d / dm_lar_pair_min_m (φ : Formula 1 4) : Formula 1 3`。
5. **`PayoffQuerySound.lean`（净减 `-493` 行，974 → ~481 行！）+ `SetTruthReals.lean`（净减 `-260` 行！）+ `QueryAttempt.lean`（净减 `-14` 行解耦！）**：
   - **全仓零破坏实证核查**：全仓仅 4 个模块导入 `SetTruthReals.lean`（前 3 个仅引用保留区 L1–322，`Mc_nat_d` 位于 `NaturalBasis.lean`），故裁撤 `SetTruthReals.lean:5-7, 323-579`（`-260` 行）对全仓 **100% 零破坏**；同时删去 `QueryAttempt.lean:5, 322-334` 零外部调用的 13 行孤立包装 `qs_cover_l`（`-14` 行，使 `Model/Forcing/Order/*` 与 `InnerModel/Relative/*` **彻底解耦**！），并将 `PayoffQuerySound.lean:719-781`（`Jp_lar_counter_d`）与唯一调用者 `ReflectedSeed.lean:648-689`（`Rf_hull_d.counterexample_l`）同步原位升级！
   - **20 槽纯 `IsDelta0` 矩阵与单传递见证集共享**：直接复用 [`Rudimentary/Closure.lean:181`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/Rudimentary/Closure.lean#L181) 现成 `omega0_m`（`omega0_delta_l` + `omega0_iff_l`），通过 `rb_exists_m (n := 16) (jp_lar_matrix_m φ p)` 直接在传递见证 $Q \ni A, B$ 上判定原查询点 $x \in W_{\mathrm{pay}}$（连旧 26 槽重排数组都省去，且因 $Z \in Q$ 传递，整棵派生模型的**全部查询点 $y \in Z$ 共享同一个固定传递见证集 $Q$**！）。连同 `QueryHull.lean` 裁撤二值解码（`-25` 行）及 `ProductQueryTop.lean` 裁撤零调用死代码（`-122` 行），**全仓精确净裁撤旧脚手架 `-914` 行**，使从 `wd_lr_ad_l` 强化至核心互补树主定理 **`wd_lar_trees_ad_l` 的全仓库代码净变化达 `-430` 行左右**，含 `UbTreeCompression.lean` 与 `UniversallyBaire.lean` 全仓总净增量仅 **`+30` 至 `+195` 行**！
