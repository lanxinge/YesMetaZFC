# 第 II 卷：类型博弈、双树外部反射与 `Nkpair_d` 零槽位平移查询树强化

> **关联总纲**：[LAR_AD.md](LAR_AD.md) · **姊妹卷**：[第 III 卷（吸收与树秩压缩）](LAR_AD_ABSORPTION.md) · [第 IV 卷（泛 Baire 与相对内模型）](LAR_AD_RELATIVE.md) · [第 V 卷（底层结构与 Remark 4.4）](LAR_AD_REMARK44.md) · [第 VI 卷（10 层编译级战术代码图谱）](LAR_AD_TACTIC_BLUEPRINT.md)
> **全局模型约定**：全文在满足一阶 $\mathrm{ZFC}$ 的任意隶属结构 $\mathcal{M}$（`hZFC : M.Models ZFC`）中工作，$\omega$ 为 $\mathcal{M}$ 内部自然数集（`hw : M.IsOmega ω`），**绝不假定 $\mathcal{M}$ 外部良基，亦绝不假定 $\omega$ 外部标准**。

---

## 1. 核心架构裁决：改进型耦合类型游戏 vs. 零改动复用 `Types/` + `Game/`

课题核心设问之一是：**为了将 `wd_lr_ad_l`（$L(\mathbb{R}) \models \mathrm{AD}$）以最小代码成本强化为带泛 Baire 谓词的 $L(A, \mathbb{R}) \models \mathrm{AD}$，是否需要构造一个将互补树 $(U^+, U^-)$ 耦合进类型系统的全新 Type Game？**

对 [`YesMetaZFC/Model/SetTheory/Types/`](../YesMetaZFC/Model/SetTheory/Types/README.md)（15 个模块）、[`YesMetaZFC/SetTheory/LargeCardinal/Game/`](../YesMetaZFC/SetTheory/LargeCardinal/Game/README.md)（约 120 个模块）与 [`TwinTreeOutward.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean) 的全量契约审计给出了一条比预期更强的结构性定理：

> **定理 1.1（类型博弈、双树决定性核心与全部五层 14 个查询树模块的完全解耦性）**
> 现有仓库的 `Types/`（15 个模块）、`Game/`（约 120 个模块，含 [`Corollary610.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Game/Corollary610.lean) 的 `tg_corollary610_l`）、[`TwinTreeRank.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeRank.lean)（`tp_certificate_l`）、[`TwinTreeSyntax.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeSyntax.lean) 的双树对决与二分核心（`td_battle_l` / `td_generic_dichotomy_l`；`td_cover0_m` 与 `td_checks_m` 下沉至底层基础模块，仅 L155–201 的 `qs_collapse_cover_l` 原位参数化 ~6 行 `Rp_lar_pair_d`）、**全部五层 14 个查询树模块**（`SkolemWitnessTree`、`GenericTreeGround`、`JointParameters`、`NameLetters`、`JointCollapse`、`NameTree`、`NameContext`、`NameComplete`、`NameValue`、`QueryAttempt`、`QueryTree`、`TreeCertificateSyntax`、`Ground/QueryTree`、`QueryContext` 共 1,488+ 行，仅顺手删去 `QueryAttempt.lean` 14 行未用孤立包装以切断反向导入）以及 [`TwinTreeOutward.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean) 下半部的 **`td_ground_l` / `td_winner_l` / `td_determinacy_l` / `Td_winner_d.outward_l`（L485–738, L1061–1119）与内模型 $L(\mathbb{R})$ 100% 解耦**，在通过规范配对对称名 $\sigma_{AB} = \mathrm{Nkpair}(P, \dot{A}^*, \dot{\mathbb{R}}^*)$ 升级至 $L(A, \mathbb{R}) \models \mathrm{AD}$ 时：**五层查询树核心逻辑 0 行改动，且 `qs_source_cov_m / qs_source_min_m : Formula 1 12`、`qs_input_cov_m : Formula 1 80`、`nm_payoff_safe_m : Formula 1 9` 实现严格 0 槽位平移**！

### 1.1 为什么“顶层树纤维积”或“直接改 `Game/`”在数学与工程上均不可取？

1. **数学本质障碍（跨层全称/存在实数量词不可在顶层做纤维积）**：
   - 设 $A = p[U^+]$，$\mathbb{R} \setminus A = p[U^-]$。若仅需证明形如 $P \cap A$（其中 $P \in L(\mathbb{R})$）的布尔组合集决定，把 $P$ 的双树 $(T^+, T^-)$ 与 $(U^+, U^-)$ 在顶层作纤维积即可。
   - 然而 $L(A, \mathbb{R}) = \bigcup_{\gamma \in \mathrm{Ord}} J_\gamma(\mathrm{TC}(\{A, \mathbb{R}\}))$ 中的一般收益集 $D \subseteq \mathbb{R}$ 由超限层 $J_\gamma(\mathrm{TC}(\{A, \mathbb{R}\}))$ 上的任意一阶公式定义——其定义内部嵌套了对**所有中间实数 $y \in \mathbb{R}$** 的量词 $\forall y \in \mathbb{R}\,(y \in A \to \dots)$，而绝非仅在最终对局实数 $x \in \omega^\omega$ 处查询一次 $x \in A$！
   - 因此，$A$ 的互补树 $(U^+, U^-)$ 必须进入**派生模型重解释层**（在对称坍缩扩张 $N[G]$ 内把整个实数集 $\mathbb{R}^*$ 上的谓词重解释为 $A^* = p[U^+] \cap \mathbb{R}^*$），而不能仅停留在对局实数 $x$ 的顶层树乘积上。

2. **类型游戏已具备的最大一般性（无辅助树秩上界）**：
   审视 [`TwinTreeOutward.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean#L516-L526) 中双树地面定理 `td_ground_l` 的精确前提：
   ```lean
   theoremₛ td_ground_l {ω δ A X a Γ Y F T Λ Z G S C Q p}
       (hw : M.IsOmega ω) (hd : Woodin_d I δ) (rank : V_d I δ X) (hA : M.mem A X) (ha : M.mem a A)
       (pair : M.IsCartesianProduct I Y A Γ) (space : Fseq_space_d I ω Y F) (tree : Tree_d F T)
       (pair' : M.IsCartesianProduct I Z A Λ) (space' : Fseq_space_d I ω Z G) (tree' : Tree_d G S)
       (collapse : Fseq_space_d I ω δ C)
       (order : ∀ r s, Entry_d M r s Q ↔ M.mem r C ∧ M.mem s C ∧ M.MemberSubset s r)
       (hp : M.mem p C) (hn : p ≠ C) (η : Env M 8)
       (checks : ∀ i, Check_d M p ([ω, A, Y, F, T, Z, G, S].get i) (η.bound i))
       (force : Forces_d M C Q C td_cover0_m η p) :
       Td_cover_d I ω A Y F T Z G S ∧
         (Tp_win_d hM true true ω A Y F T ∨ Tp_win_d hM false false ω A Z G S)
   ```
   - **唯一秩约束**是**着法字母表** $A_{\mathrm{move}} = \omega \in V_{\delta_0}$（`hA : M.mem A X`，其中 `X = V_{δ₀}`）且非空（`ha : M.mem a A`）。
   - 对辅助见证字母表 $(\Gamma, \Lambda)$、乘积字母表 $(Y, Z)$ 及正负树 $(T, S)$ **没有任何 `< δ₀` 或 `< κ` 的秩上界要求**！
   - 原因在于 [`RoundNativeScope.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Game/RoundNativeScope.lean#L135-L188) 的 `tg_low_l` 内部动态取 $\theta := \delta_0 \cup \mathrm{rank}(S)$（`tg_scope_l`），并利用 $\delta_0$ 的 Woodin 性在 $\theta$ **上方**动态选取最小局部不可辨对 $(\nu, \mu)$ 来运行弹性类型博弈。
   - 同时，空树边界（$T = \emptyset$ 或 $S = \emptyset$）已在 [`OneStep.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Game/OneStep.lean#L468-L484) 与 [`Corollary610.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Game/Corollary610.lean#L36-L81) 中无条件分类闭合；Neeman Claim 5.10 的排列自由度漏洞已在 [`RecoverySyntax.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Game/RecoverySyntax.lean#L24-L47)（`tg_one_graph_recovery_l`）中通过实际函数图、空根与最大序数角色恢复彻底修复（参见 [TYPE_GAME.md](TYPE_GAME.md)）。
   - 若强行在 `Game/` 内部新增谓词槽位，将波及 80 余个硬编码定长公式环境的模块（`Env 22`、`Env 38`、`Env 46`、`Env 54`、`Env 59`、`66/75` 槽迭代记录），却不增加一分一毫的决定性强度。

3. **三条查询树强化方案的逐级降维对比（锁定 A3 为全仓唯一主架构）**：
   在“零改动 `Types/` + `Game/`”的路线内部，我们依次推演了三代方案，最终通过规范配对名 `Nkpair_d` 与 `qs_context_l` 既有序列槽实现了理论绝对下界 **A3**：

   | 维度 | 备选 A1（`Nr_tree_d` 新增树同态列） | 过渡 A2（`Qs_force_d` 增 `+1` 槽 $\dot{A}^*$） | **锁定主选 A3（`Nkpair_d` 打包 $\sigma_{AB} = \langle\dot{A}^*, \dot{\mathbb{R}}^*\rangle$ + `base` 序列登记）** |
   | --- | --- | --- | --- |
   | **伪谓词防伪机制** | 节点内逐层维护候选树到 $(U^+, U^-)$ 的序映射列 | `Jt_params_d` 登记 9 项参数，$g : B_{\mathrm{cand}} \prec V_\kappa$ 自动对齐 | 同 A2：利用 `TwinTreeOutward.lean:903` 原本被 `_` 丢弃的 `base` 序列向 `C` 压入 7 项 `[ȧ*, r, Γ̄, Ỹ, F̃, Ũ⁺, Ũ⁻]`（连同原 `[A₀, σ_AB, a₀]` 共 10 项），$g : B_{\mathrm{cand}} \prec V_\kappa$ 自动初等对齐！ |
   | **五层 14 个查询树文件改动** | 需改第 4–5 层 9 个文件 | 前四层 9 文件 0 改动，第 5 层 5 文件升 +1 参 | **全部五层 14 个查询树文件（1,488+ 行）严格 0 行改动！** |
   | **`qs_source_m` / `qs_input_m` / `nm_payoff_safe_m` 槽位** | 增加 5–9 个公式槽位 | `+1` 槽（`12→13`, `80→81`, `9→10`） | **严格 0 槽位平移（保持 `Formula 1 12`、`Formula 1 80`、`Formula 1 9`）！** |
   | **小坍缩完备性侧依赖** | 需在 `qs_input_m` 编码树互补证书 | 仅需 `Name_d X P ȧ_star` | **仅需 `Rp_lar_pair_d`（`Name_d ȧ* ∧ Rp_name_d r ∧ Nkpair_d`），完备性侧与互补树 100% 零耦合！** |

---

## 2. 五层查询树零改动架构与 `Nkpair_d` + `base` 序列 10 参登记机制

在 [`YesMetaZFC/Model/Forcing/Order/`](../YesMetaZFC/Model/Forcing/Order/) 中，正负查询树 `positive` ($T^+$) 与 `negative` ($T^-$) 建立在固定源秩层 $X = V_\kappa$（代码 `c`，隶属关系 `R`）及其对称坍缩乘积 $(P, V)$ 上，共分五层，在 `Nkpair_d` 主架构下**全部五层核心定义保持 0 行改动**：

1. **第 1 层 `Sh_tree_d`**（`SkolemTree.lean`，**0 行改动**）：在内部有限窗口 $n \in \omega$ 内逼近 $(X, \in)$ 的有限司寇伦闭包，无穷分支生成可数初等子模型 $N_{\mathrm{hull}} \prec (X, \in)$。
2. **第 2 层 `Gn_tree_d`**（`GenericTree.lean`，**0 行改动**）：逼近命中 $N_{\mathrm{hull}}$ 内一切 $(P, V)$-稠密集的递降条件链 $f : \omega \to P$，生成 $N_{\mathrm{hull}}$-泛型滤子 $H \subseteq P \cap N_{\mathrm{hull}}$。
3. **第 3 层 `Jt_tree_d` 与参数登记表 `Jt_params_d`**（`JointTree.lean` / `JointParameters.lean`，**0 行改动**）：
   - 将司寇伦枚举与泛型枚举同步对齐，并强制有限参数表 $C : \omega \to X$ 中的每一项在分支枚举中出现（`Rg_at_d`）。
   - [`QueryContext.lean:342`](../YesMetaZFC/Model/Forcing/Order/QueryContext.lean#L342) 的 `qs_context_l` 原本同时接收三个显式参数 `[A₀, σ, a₀]` 以及一条任意基础序列 `(fb : Fn0_d ω X B)`（并在第 6 返回项输出 `coverB : ∀ i x, Rd_entry_d i x B → ∃ k, Rd_entry_d k x C`）。
   - **零改动扩容绝技**：在 [`TwinTreeOutward.lean:903`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean#L903) 调用 `qs_context_l` 前，先用 `jt_params_finite_l` 将 7 项辅助参数 `extra := [ȧ*, r, Γ̄, Ỹ, F̃, Ũ⁺, Ũ⁻]` 压入 `base` 序列，再将 `reg_base.function` 喂给 `qs_context_l`！于是同一个集合登记表 `C`（在 `TwinTreeOutward.lean` 中仍位于原槽 **`a[42]`**，零平移！）一次性锁定全部 **10 个地面参数**：
     $$[A_0,\; \sigma_{AB},\; a_0,\; \dot{A}^*,\; r,\; \bar{\Gamma},\; \tilde{Y},\; \tilde{F},\; \tilde{U}^+,\; \tilde{U}^-] \in X = V_\kappa.$$
4. **第 4 层 `Nr_tree_d` / `Nr_link_d`**（`NameTree.lean` / `NameContext.lean`，**0 行改动**）：在第一坐标摆出对局实数 $x : \omega \to \omega$，同时在常数位置列 $v, w$ 选定基准条件 $b_0 \in H$ 与实数名字 $\tau \in N_{\mathrm{hull}}$，逐位核验 $f(u(i)) \Vdash_X \check{i}_{b_0} \mapsto \check{x(i)}_{b_0} \in \tau$，保证坍缩后 $\mathrm{val}_G(\tau') = x$。
5. **第 5 层 `Qs_force_d` / `Qs_check_d` / `Qs_at_d` / `Qs_tree_d`**（[`QueryAttempt.lean`](../YesMetaZFC/Model/Forcing/Order/QueryAttempt.lean) & [`QueryTree.lean`](../YesMetaZFC/Model/Forcing/Order/QueryTree.lean)，**核心定义 0 行改动**）：
   - 因 [`PairConstruction.lean:171`](../YesMetaZFC/Model/Forcing/Names/PairConstruction.lean#L171) 的规范有序对名 `Nkpair_d N P ȧ_star r σ_AB` 将对称谓词名 $\dot{A}^*$ 与对称实数并名 $r = \dot{\mathbb{R}}^*$ 合并为**单个 $P$-名字 $\sigma_{AB}$**，而单侧有序对解包查询公式 $\psi_s := \texttt{dq\_lar\_pair\_m}(\theta\ s) : \mathrm{Formula}\ 1\ 4$ 保持与原 `dq_signed_m` **完全相同的 4 槽签名** $[K, \omega, a, x]$（在公式内部将 $K = \mathrm{val}_G(\sigma_{AB})$ 拆回 $\langle A^*, Z \rangle$！），第 5 层的 4 槽根力迫谓词**一字不改直接复用**：
     $$\mathrm{Qs\_force\_d}(\psi_s,\; Q, T, \sigma_{AB}, \omega, a_0, \tau, b, p) \;:=\; \exists s_0\,t_0,\; \mathrm{Check\_d}(M, b, \omega, s_0) \land \mathrm{Check\_d}(M, b, a_0, t_0) \land \mathrm{Forces\_d}\bigl(M, Q, T, Q, \psi_s, [\sigma_{AB}, s_0, t_0, \tau], p\bigr).$$
   - 有界相对化 `Qs_check_d`（`lr_rel_m` 限制于 $X$，纯 `IsDelta0`）、根窗口守卫 `Qs_at_d`、非标准 $\omega$ 分支收敛 `qs_branch_l`、向小坍缩扩张的保树性 `image_qs_tree_l` 以及对任意 `{φ : Bool → Formula 1 4}` 原生多态的 `qs_context_l` **100% 零改动开箱即用**！

---

## 3. 小坍缩力迫覆盖反射：`Formula 1 12` 与 `Formula 1 80` 严格 0 槽位平移架构

审视 [`TwinTreeOutward.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean#L31-L472) 的前半部分：对任意闭见证公式对 $\theta : \mathrm{Bool} \to \mathrm{Formula}\ 1\ 4$，目标是证明在小坍缩 $Q = \mathrm{Col}(\omega, \alpha)$（其中 $\alpha = \delta_0 \subseteq \kappa_1$ 为较小 Woodin 基数）中，**任意正条件** $p \in Q \setminus \{Q\}$ 均以自身 $p$ 为检查名基准标签力迫正负查询树穷尽一切实数：
$$p \Vdash_{\mathrm{Col}(\omega, \alpha)} \texttt{td\_cover0\_m}\bigl(\check{\omega}_p, \check{\omega}_p, \check{Y}_{n,p}, \check{F}_{n,p}, \check{T}^+_p, \check{Y}_{n,p}, \check{F}_{n,p}, \check{T}^-_p\bigr).$$

通过一阶可数模型语义反射（`FirstOrderSemantics.countable_consequence_l` + `forces_countable_l`），只需将输入数据打包为一阶闭公式 `qs_input_cov_m θ : Formula 1 80`，即可转入外部可数模型 $\mathcal{N} \models \mathrm{ZFC}$ 及其外部 $\mathcal{N}$-泛型扩张 $\mathcal{N}[H_{\mathrm{small}}]$ 中完成证明，自动推广至任意不可数、非良基背景模型 $\mathcal{M} \models \mathrm{ZFC}$！

### 3.1 `qs_source_cov_m`（`Formula 1 12`）与 `qs_input_cov_m`（`Formula 1 80`）零平移槽位布局

**定理 3.1（完备性侧对互补树的零耦合性与 80 槽 0 平移不变量）**
在小坍缩覆盖侧（`qs_collapse_cover_l` $\to$ `countable_cover_l` $\to$ `qs_force_cover_cov_l`），**完全不需要**知晓 $\dot{A}^*$ 来自哪对互补树 $(U^+, U^-)$！通用覆盖源公式 `qs_source_cov_m θ : Formula 1 12` 与最小坏码薄包装 `qs_source_min_m φ : Formula 1 12` 严格复用原有的全部 12 个槽位 `v[0..11]`（映射至 `qs_input_cov_m θ : Formula 1 80` 的 `a[0, 5..15]`，**80 个下标 `0..79` 一个数字都不动**）：

| `qs_source_*_m` 槽位 | `qs_input_*_m` 对应槽位 | 数学对象 | `qs_source_cov_m θ` 内部一阶约束 |
| :---: | :---: | :--- | :--- |
| `v[0]` | `a[0]` | $\omega$ | `IsOmega`（在外层 `qs_input_cov_m`） |
| `v[1]` | `a[5]` | $A_0 = \langle \delta_1, \delta_2, \dots \rangle$ | `IsSetFunctionFromTo v[1] v[0] v[4]` |
| `v[2], v[3]` | `a[6], a[7]` | $(P, V)$（对称坍缩乘积偏序） | `Fp_product_d v[0] v[1] v[2] v[3]` |
| `v[4]` | `a[8]` | $W_0$（Woodin 序列值域界） | 见 `v[1]` |
| **`v[5]`（原位升级）** | **`a[9]`（0 平移）** | **$\sigma_{AB} = \mathrm{Nkpair}(P, \dot{A}^*, r)$** | **`Rp_lar_pair_d v[0] v[1] v[2] v[5]`** |
| **`v[6]`（自然放宽）** | **`a[10]`（0 平移）** | **$a_0 \in \omega^\omega$（任意实数参数）** | **`Fn0_d v[0] v[0] v[6]`**（`qs_source_min_m` 加强为 `Bc_binary_d`） |
| `v[7]` | `a[11]` | $o = \emptyset \in P$（空顶条件） | `IsEmpty v[7]` |
| `v[8]` | `a[12]` | $\kappa_1 = \delta_1 = A_0(0)$ | `Entry_d v[7] v[8] v[1]` |
| `v[9]` | `a[13]` | $q_0$（`min` 模式的最小坏序数码） | `cov` 模式下无额外约束（通用入口内部填 `o.val`） |
| `v[10]` | `a[14]` | $\check{a}_{0,o}$（实数参数检查名） | `Check_d v[7] v[6] v[10]` |
| `v[11]` | `a[15]` | $\check{q}_{0,o}$（`min` 模式序数码检查名） | `cov` 模式下无额外约束（通用入口内部填 `o.val`） |
| 顶力迫项 | — | $o \Vdash_P \texttt{dm\_lar\_pair\_cov\_m}(\theta)[\sigma_{AB}, \check{a}_0]$ | `force_at_sat_l[(dm_lar_pair_cov_m θ)] (rowₛ[v[5], v[10]], v[2], v[3], v[2], v[7])` |

其余 `qs_input_cov_m θ : Formula 1 80` 的全部槽位 `a[0..79]` 与原 `TwinTreeOutward.lean` **逐槽 100% 恒等**：
- `a[0..4]`：$\omega, c, X, R, \theta_{\mathrm{rk}}$；`a[5..15]`：上述 11 个源内参数（`qs_source_parameters_m = [0, 5..15]`）；
- `a[16..19]`：小坍缩 $\alpha \subseteq \kappa_1$、条件集 $Q = \mathrm{Col}(\omega, \alpha)$、偏序 $U$、**任意正条件 $p \in Q \setminus \{Q\}$**；
- `a[20..33]`：`Sh_tree_d`（14 槽）；`a[34..42]`：`Gn_tree_d`（8 槽）及**参数登记表 `C`（`a[42]`）**；
- `a[43..53]`：`Jt_tree_d`（11 槽）；`a[54..69]`：`Nr_link_d`（16 槽）；
- `a[70..71]`：正负查询子树 `positive, negative`；`a[72..79]`：以 `p = a[19]` 为基准标签的 8 个检查名（`qs_cover_parameters_m = [0, 0, 65, 68, 70, 65, 68, 71]`）。
- 同时，最小坏码源公式 `qs_source_min_m φ : Formula 1 12` 通过 `forces_of_countable_generics_l` + `Dm_lar_min_d.signed_queries_l` 在 **8 行纯 `ZF`** 内导出 `Qs_source_min_d.to_cov_l : Qs_source_min_d hZF φ ρ → Qs_source_cov_d hZF (jp_lar_signed_m φ) ρ`，直接汇入同一套小坍缩覆盖引擎！

### 3.2 小坍缩覆盖定理 `qs_collapse_cover_l` 的严密推导

**引理 3.2（可数模型小坍缩扩张中的正负查询树完备覆盖）**
设可数一阶模型 $\mathcal{N} \models \mathrm{ZFC}$（带外部满枚举 `s : Nat → N.Domain`）满足 `Qs_cover_cov_data_d hZF θ ρ`（`ρ : Env N 80`），且 $H_{\mathrm{small}}$ 是 $Q = \mathrm{Col}(\omega, \alpha)$（$\alpha \subseteq \kappa_1$）上的外部 $\mathcal{N}$-泛型滤子，$k : \mathcal{N} \to \mathcal{N}[H_{\mathrm{small}}]$ 为地面嵌入。则在 $\mathcal{N}[H_{\mathrm{small}}]$ 中成立 `Td_cover_d`，即对 $\mathcal{N}[H_{\mathrm{small}}]$ 中的**每一个**实数 $x : k(\omega) \to k(\omega)$，$x \in p[k(T^+)]$ 或 $x \in p[k(T^-)]$。

**证明**：
1. 记源模型 $N_X := (X, \in \upharpoonright X) \models \mathrm{ZFC}$。因 $\alpha \subseteq \kappa_1 = A_0(0)$ 且 $\mathcal{N}$ 外部可数，直接调用**零改动现成定理** `Smem_d.countable_absorb_names_l`（[`ProductRankAbsorption.lean:903`](../YesMetaZFC/Model/Forcing/Collapse/ProductRankAbsorption.lean#L903)，其完全不接收 $\sigma$，直接输出 `Rp_value_d`！）：在 $\mathcal{N}[H_{\mathrm{small}}]$ 内存在 $(P, V)$ 上的 $N_X$-泛型滤子 $G$（带商嵌入 $\iota : N_X[G] \hookrightarrow \mathcal{N}[H_{\mathrm{small}}]$ 及地面嵌入 $j_G : N_X \to N_X[G]$），使得 $\mathcal{N}[H_{\mathrm{small}}]$ 的全部实数均被有限阶段实数并捕获！
2. 任取 $\mathcal{N}[H_{\mathrm{small}}]$ 中的实数 $x : k(\omega) \to k(\omega)$。由捕获性质与 `Rp_lar_pair_d N_X ω A₀ P σ_AB`，存在名字 $\tau \in N_X$ 及商有序对 $K = \mathrm{val}_G(\sigma_{AB}) = \langle A^*_G, Z \rangle$（其中 $Z = \mathrm{val}_G(r)$），使 $\mathrm{val}_G(\tau) = y \in Z$ 且 $\iota(y) = x$。
3. 因空顶条件 $o = \emptyset \in G$ 且 $o \Vdash_P \texttt{dm\_lar\_pair\_cov\_m}(\theta)[\sigma_{AB}, \check{a}_0]$，由 `Rp_lar_pair_d.cov_query_top_l`（内部直调零改动的 [`QueryAttempt.lean:301`](../YesMetaZFC/Model/Forcing/Order/QueryAttempt.lean#L301) `qs_truth_l`），存在 $p_0 \in G$ 满足正支 `Qs_force_d (dq_lar_pair_m (θ true))` 或负支 `Qs_force_d (dq_lar_pair_m (θ false))`！
4. 调用**零改动**的 `Qs_tree_d.extension_complete_l`（[`QueryContext.lean:135`](../YesMetaZFC/Model/Forcing/Order/QueryContext.lean#L135)，仅需 `Name_d N_X P σ_AB`，由 `nkpair_name_l` 自动给出！），在 $\mathcal{N}[H_{\mathrm{small}}]$ 中直接构造出穿过 $k(T^+)$ 或 $k(T^-)$ 且第一坐标投影为 $x$ 的无穷分支 $q : k(\omega) \to k(Y_n)$！$\square$

由 `forces_countable_l` 与 `FirstOrderSemantics.countable_consequence_l`，引理 3.2 对任意正条件 $p \in Q \setminus \{Q\}$ 直接给出以 $p$ 自身为检查名基准的 `Forces_d M Q U Q td_cover0_m η_p p`（零跨条件重标即得全正锥 `Ub_force_cover_d Q U Q`！），进而由**零改动**的 `td_ground_l` 在地面模型 $\mathcal{M}$ 中同时输出地面穷尽覆盖与辅助类型博弈必胜策略二择一！

---

## 4. 正负查询树分支的防伪声音性与顶条件矛盾闭合

现在补齐另一半拼图：为什么地面 $\mathcal{M}$ 中 $T^+$ 与 $T^-$ 的投影必然**互斥**，且精确命中**真实背景内模型 $L(A, \mathbb{R})$** 中的同一个最小坏收益集 $D_{\mathrm{ground}}$？

**定理 4.1（正负查询树分支的通用真谓词防伪上传 `qs_tree_truth_l`）**
设在源秩层 $X = V_\kappa$（其中 $\kappa > \sup_n \delta_n$）中：
- $(\tilde{U}^+, \tilde{U}^-) \in V_\kappa$ 是字母表 $\tilde{Y} = \omega \times \bar{\Gamma} \in V_\kappa$（序列空间 $\tilde{F} \in V_\kappa$）上关于乘积偏序 $(P, V)$ 的互补树对，在地面 $\mathcal{M}$ 中精确投影出 $p[\tilde{U}^+]^{\mathcal{M}} = A$ 与 $p[\tilde{U}^-]^{\mathcal{M}} = \mathbb{R} \setminus A$；
- $\dot{A}^* \in V_\kappa$ 是由 $r = \dot{\mathbb{R}}^*$ 与 $\tilde{U}^+$ 定义的对称谓词名（`Ap_name_d`），$\sigma_{AB} = \mathrm{Nkpair}(P, \dot{A}^*, r) \in V_\kappa$ 为规范有序对对称名；
- 参数登记表 $C$（`Jt_params_d`，通过 `qs_context_l` 的 `[A₀, σ_AB, a₀]` 及 `base` 序列前插 7 项）已登记全部 **10 个参数** $[A_0, \sigma_{AB}, a_0, \dot{A}^*, r, \bar{\Gamma}, \tilde{Y}, \tilde{F}, \tilde{U}^+, \tilde{U}^-]$（其中 $a_0 \in \omega^\omega$ 为任意实数参数 `Fn0_d ω ω a₀`）。

则对任意闭见证矩阵 $\psi : \mathrm{Formula}\ 1\ 4$ 与地面 $\mathcal{M}$ 中的任意实数 $x \in \omega^\omega$，由 $\psi$ 构造的查询子树 $T_\psi$（`Qs_tree_d hZF (dq_lar_pair_m ψ)`）满足：
$$x \in p[T_\psi]^{\mathcal{M}} \;\Longrightarrow\; \mathrm{Lq\_lar\_d}\bigl(h_{\mathrm{ZF}},\; \psi,\; \omega,\; A,\; a_0,\; x\bigr).$$
特别地，取 $\psi := \texttt{jp\_lar\_signed\_m}(\varphi, \varepsilon)$（$\varepsilon \in \{\mathrm{true}, \mathrm{false}\}$）即输出 `Lq_lar_signed_d hZF φ ε ω A a₀ x`（在真实背景内模型 $L(A, \mathbb{R})$ 中恢复唯一最小坏收益集 $D_{\mathrm{ground}}$ 并给出 $x \in D_{\mathrm{ground}}$ 或 $x \notin D_{\mathrm{ground}}$）！

**证明**：
1. **初等壳坍缩与真互补树回拉**：
   设 $q' : \omega \to Y_n$ 是 $T_\psi$ 中第一坐标投影为 $x$ 的一条分支。由**零改动**的 `Qs_tree_d.sound_l`（[`QueryContext.lean`](../YesMetaZFC/Model/Forcing/Order/QueryContext.lean#L277-L328)），$q'$ 解码出可数初等壳 $N_{\mathrm{hull}} \prec (V_\kappa, \in)$、Mostowski 坍缩可数传递模型 $B_{\mathrm{cand}}$、**模型内部的集合初等反坍缩嵌入 $g : B_{\mathrm{cand}} \to V_\kappa$**（`collapse.embedding : Smap_d`）以及 $B_{\mathrm{cand}}$-泛型滤子 $G_{\mathrm{cand}} \subseteq P'$。
2. **10 项登记参数的精确初等对齐**：
   因 $[A_0, \sigma_{AB}, a_0, \dot{A}^*, r, \bar{\Gamma}, \tilde{Y}, \tilde{F}, \tilde{U}^+, \tilde{U}^-]$ 已全部登记在 $C$ 中，它们全部落入 $N_{\mathrm{hull}}$，从而在 $B_{\mathrm{cand}}$ 中拥有原像 $[A', \sigma'_{AB}, a', \dot{A}^{*\prime}, r', \bar{\Gamma}', \bar{Y}', \tilde{F}', U^{\prime+}, U^{\prime-}]$，由 $g : B_{\mathrm{cand}} \to V_\kappa$ 的一阶初等性（配合同时省略 $B, A$ 的一阶闭谓词 `Ub_tree_pair_d` / `ub_tree_pair_m`！）一行 `transferₛ` 同时传输四条性质：
   - $A'$ 是 $B_{\mathrm{cand}}$ 内的递增 Woodin 序列，$(P', V')$ 是其有限支撑坍缩乘积，$r'$ 是对称实数并名，`Nkpair_d B_cand P' ȧ*' r' σ'_AB`；
   - $a' = a_0$（任意实数 `Fn0_d ω ω a₀` 在固定 $\omega$ 的初等映射下原像等于自身：`relation_preimage_l`）；
   - **$(U^{\prime+}, U^{\prime-})$ 在 $B_{\mathrm{cand}}$ 内部满足 `Ub_tree_pair_d`**（笛卡尔积 $\bar{Y}' = \omega \times \bar{\Gamma}'$、序列空间 $\tilde{F}'$、双树与 `Ub_force_cover_d` 全部由 `ub_tree_pair_sat_l` 从 $(V_\kappa, \in)$ 初等下传至 $B_{\mathrm{cand}}$！）；
   - **$\dot{A}^{*\prime}$ 在 $B_{\mathrm{cand}}$ 内部满足 `Ap_name_d`**！
   同时根力迫检验通过零改动的 `qs_value_l` 给出 $p', b' \in G_{\mathrm{cand}}$ 与 $\tau' \in B_{\mathrm{cand}}$，使 $\mathrm{val}_{G_{\mathrm{cand}}}(\tau') = x$ 且 $p'$ 力迫 $\texttt{dq\_lar\_pair\_m}(\psi)[\sigma'_{AB}, \check{\omega}, \check{a}_0, \tau']$。
3. **调用带谓词的吸收上传引理 8.5（`ab_lar_lemma85_l`）**：
   在可数扩张 $E_{\mathrm{cand}} = B_{\mathrm{cand}}[G_{\mathrm{cand}}]$ 中，拆开有序对 $\mathrm{val}_{G_{\mathrm{cand}}}(\sigma'_{AB}) = \langle A^*_{\mathrm{cand}}, \mathbb{R}^*_{\mathrm{cand}} \rangle$，力迫真值定理给出关于 $(A^*_{\mathrm{cand}}, \mathbb{R}^*_{\mathrm{cand}})$ 及实数参数 `![a₀, x]` 的传递见证 `Dr_lar_truth_d`。因返回映射 $g : B_{\mathrm{cand}} \to V_\kappa$ 将 $(U^{\prime+}, U^{\prime-})$ 映回真互补树 $(\tilde{U}^+, \tilde{U}^-)$，调用 [第 III 卷 定理 4.2](LAR_AD_ABSORPTION.md)（带泛 Baire 谓词的 Neeman Lemma 8.5），该见证沿 $\omega$-步迭代吸收与测试壳反坍缩无损上传至真实背景 $L(A, \mathbb{R})$，输出 `Lq_lar_d hZF ψ ω A a₀ x`！$\square$

### 4.1 顶条件最小坏码的彻底排除（`qs_no_minimum_l`）

结合引理 3.2、双树地面定理 `td_ground_l`、`td_winner_l` 与定理 4.1，立即在 $X = V_\kappa$ 上闭合顶条件反证（升级 [`TwinTreeOutward.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean#L806-L923)）：
1. **正负树地面互斥**：若存在实数 $x \in p[T^+]^{\mathcal{M}} \cap p[T^-]^{\mathcal{M}}$，定理 4.1 同时给出 `Lq_lar_signed_d ... true ... x` 与 `Lq_lar_signed_d ... false ... x`。由 `Jp_min_d.unique_l` 与 `Jp_d.unique_l`（固定 $(A, \mathbb{R}, a_0)$ 唯一决定最小坏码 $c$ 与最小坏收益集 $D_{\mathrm{ground}}$），导出 $x \in D_{\mathrm{ground}} \land x \notin D_{\mathrm{ground}}$ 矛盾！故 $p[T^+]^{\mathcal{M}} \cap p[T^-]^{\mathcal{M}} = \emptyset$。
2. **双树胜略转入 $L(A, \mathbb{R})$**：将互斥性与 `td_ground_l` 的胜略二择一喂入**零改动**的 `td_winner_l`（[`TwinTreeOutward.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean#L608-L631)），结合地面覆盖 $p[T^+]^{\mathcal{M}} \cup p[T^-]^{\mathcal{M}} = \mathbb{R}$，得到 $p[T^+]^{\mathcal{M}} = D_{\mathrm{ground}}$ 以及地面模型中的获胜策略 $\sigma_{\mathrm{win}} : \omega^{<\omega} \to \omega$。
3. **策略自动落入 $L(A, \mathbb{R})$**：因有限序列空间 $\omega^{<\omega}$ 与 $\omega$ 之间有规范绝对编码，$\sigma_{\mathrm{win}}$ 由单个背景实数编码；而 $\mathbb{R} \subseteq \mathrm{TC}(\{A, \mathbb{R}\}) \subseteq L(A, \mathbb{R})$，由现有 `det_image_l` 知 $\sigma_{\mathrm{win}} \in L(A, \mathbb{R})$ 是 $L(A, \mathbb{R})$ 内部关于 $D_{\mathrm{ground}}$ 的获胜策略，直接与 $D_{\mathrm{ground}}$ 在 $L(A, \mathbb{R})$ 中不决定矛盾！$\square$

---

## 5. Woodin Remark 4.4 点类闭合定理、小偏序吸收引理与不可数序数码精确边界

本节对“五层查询树能否直接给出 Woodin Remark 4.4 / Poveda Corollary 3.8 所需的点类闭合性质”给出**严格证明与精确边界裁决**（抓出一处极易忽视的不可数序数码基数坍缩反例！）。

### 5.1 小偏序 Kripke–McAloon 稠密树嵌入引理与超紧基数一步封顶

> **定理 5.1（小偏序吸收覆盖引理 `ub_small_poset_absorb_l` — 零新 Kripke 代码，~45 行直接复用仓库 868 行现成 `fseq_pair_absorption_l`！）**
> 设 $\mathcal{M} \models \mathrm{ZFC}$，$\alpha > \omega$ 为**不可数基数**（`M.IsUncountableCardinal I ω α`；当 $\alpha$ 为 Woodin 基数时自动成立，且一切 $C \in V_\alpha$ 均满足 $|C| < \alpha$）。若树对 $(T^+, T^-)$ 在 $\mathcal{M}$ 中投影互斥且空顶条件 $o_\alpha = \emptyset \in \mathrm{Col}(\omega, \alpha)$ 力迫 `td_cover0_m`，则对 $\mathcal{M}$ 内任意满足 $|C| \le \alpha$ 的带零元条件序 $(C, R_C, z_C)$ 及正条件 $q_0 \in C \setminus \{z_C\}$，均有 $q_0 \Vdash_C \texttt{td\_cover0\_m}$（且在一切 $C$-扩张中投影互斥）。

**严密证明与仓库现成 API 战术级对接（兼容非良基 $\mathcal{M}$ 与非标准 $\omega$，0 行新 Kripke 树代码）**：
1. **可数泛型反射与正锥满同构（直接复用 `DenseGround.lean:15`，零手写限制名！）**：调用 [`Criterion.lean:240`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Reflection/Criterion.lean#L240) `forces_of_countable_generics_l` 转入外部可数 $\mathrm{ZFC}$ 模型 $\mathcal{N}$ 及含 $q_0$ 的 $\mathcal{N}$-泛型 $U \subseteq C$。切出以 $b := q_0 \in U$ 为最大元、$Q$ 为零元的正锥 $Q := \{q \in C \setminus \{z_C\} \mid q \le_{R_C} q_0\}$（$|Q| \le |C| \le \alpha$，`Cond_order_d N Q T_Q Q`，`cone_inclusion_reg_l`）；恒等包含图 $F_{\mathrm{inc}} = \mathrm{id}_Q$ 在 $q_0$ 下稠密且满足 `Reg_map_d`，调用一次 **[`DenseGround.lean:15`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Boolean/DenseGround.lean#L15) `reg_inc.dense_ground_values_l`** 直接给出限制泛型 $H = U \cap Q$ 及**满 $\in$-同构 $f_{\mathrm{iso}} : \mathcal{N}[H] \xrightarrow{\sim} \mathcal{N}[U]$**（省去 30 行限制实数名双模拟！）。
2. **868 行 Kripke–McAloon 吸收一步直调**：在中间商扩张 $E = \mathcal{N}[H] \models \mathrm{ZFC}$（`preserves_zfc_l`）内由 `extension_countable_l` + `internal_generic_l` 取 $j(\mathrm{Col}(\omega, \alpha))$ 上的 $E$-泛型滤子 $G_E$，直接调用 **[`ProductRankAbsorption.lean:359`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Collapse/ProductRankAbsorption.lean#L359) `fseq_pair_absorption_l`**，一行输出 $\mathrm{Col}(\omega, \alpha)^{\mathcal{N}}$ 上的 $\mathcal{N}$-泛型滤子 $F_{\mathrm{col}}$ 与商同构 `iso : Miso_over_d (N[F_col]) (E[G_E])`！
3. **双树分支反射、4 行纯 `ZF` 检查名基准重标与满同构推前收口**：
   - **重标防呆（4 行纯 `ZF` `forces_check_retag_l`，零新 `import`！）**：在 [`SupportBound.lean:40`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Check/SupportBound.lean#L40) 中，规范检查名 $\check{x}_b = \{\langle \check{y}_b, b \rangle \mid y \in x\}$ 硬编码了基准条件标签 $b$；而在 [`ClosedTruth.lean:37-71`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Truth/ClosedTruth.lean#L37-L71)（`TwinTreeOutward.lean:5` 已导入！）中早已具备 `forces_closed_regular_l` 与 `check_forces_bases_l`，串联两者 **4 行纯 `ZF`** 即完成任意 $q \le b$ 的检查名重标 `forces_check_retag_l`（在 `qs_signed_trees_l` 内更可直接以 `(q₀ := a₀, sq := sa)` 零虚空外部参数输出 `Ub_poset_trees_d`）！
   - 调用 [`ExtensionRealization.lean:14`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Boolean/ExtensionRealization.lean#L14) **`iso.realize_l`** 得单射成员满嵌入 $e : E \hookrightarrow \mathcal{N}[F_{\mathrm{col}}]$（$e \circ j = k_{F_{\mathrm{col}}}$）；在 $\mathcal{N}[F_{\mathrm{col}}]$ 中解出 `Td_cover_d`，在 $E \models \mathrm{ZFC}$（具备 `ZFC.dc_l`）上调用 **[`TreeProjectionTransfer.lean:491`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Cardinals/TreeProjectionTransfer.lean#L491) `tp_projection_reflect_l`** 将分支覆盖反射回 $E = \mathcal{N}[H]$，最后沿满同构 $f_{\mathrm{iso}} : \mathcal{N}[H] \xrightarrow{\sim} \mathcal{N}[U]$ 调 `Tp_projection_d.image_l` 即证毕（第 VI 卷已交付零 `sorry` 代码）！$\square$

- **超紧基数 $\delta_{\mathrm{sc}}$ 下 `<δ_sc`-uB $\iff \Gamma^\infty$（5 行封顶）**：在 Remark 4.4 / Corollary 3.8 背景下存在超紧基数 $\delta_{\mathrm{sc}}$。一旦 $D \subseteq \mathbb{R}$ 对一切 $C \in V_{\delta_{\mathrm{sc}}}$ 有互补树，对宇宙中任意大偏序 $\mathbb{Q}$ 取 $\eta > |\mathbb{Q}| + \mathrm{rank}(\mathbb{Q})$ 的 $\eta$-超紧嵌入 $j : V \to M_{\mathrm{sc}}$，因 $M_{\mathrm{sc}}^\eta \subseteq M_{\mathrm{sc}}$ 保持原始实数关系幂集 $\mathcal{W}_{\mathrm{real}}(\tilde{\mathbb{Q}})^{M_{\mathrm{sc}}} = \mathcal{W}_{\mathrm{real}}(\tilde{\mathbb{Q}})^V$，由 [第 III 卷 断言 2.2](LAR_AD_ABSORPTION.md) 纯 $\Delta_0$ 公式 $\Theta_{\mathrm{dense}}^{\Delta_0}$ 的向上单调性，$M_{\mathrm{sc}}$ 内的 $\tilde{\mathbb{Q}}$-互补树在真 $V$ 中即已是 $\mathbb{Q}$-绝对互补树！

### 5.2 超投射谱系 $L_{\omega_1^{\mathcal{M}}}(A, \mathbb{R})$ 的零尾迭代闭合、不可数序数码反例与精细点类大基数阈值表

1. **零尾迭代白拿定理（$\omega$ 个 Woodin + $1$ 个不可达 $\theta \implies \mathcal{P}(\mathbb{R}) \cap L_{\omega_1^{\mathcal{M}}}(A, \mathbb{R}) \subseteq {<}\delta_0\text{-uB}$ 且 $L_{\omega_1^{\mathcal{M}}}(A, \mathbb{R}) \models \mathrm{AD}$）**：
   - *避开 `Ob_eval_d` 秩膨胀陷阱*：`PayoffModelMinimum.lean` 的 `Ob_eval_d` 底层经冯·诺依曼幂集层 $V_\beta$ 与 Lévy 反射选层，即便 $D \in J_\gamma(S_1)$（$\gamma < \omega_1^{\mathcal{M}}$）也会将序数码膨胀至 $\ge (\omega_1)^{L(S_1)}$！
   - *`wo_code_exists_l` + 13 算子内部有限长度 `m ∈ ω` 求值迹*：直接复用 [`RelationCode.lean:318`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Descriptive/Coding/RelationCode.lean#L318) 现成纯 `ZF` 定理 `wo_code_exists_l` 编码层良序双射 $h_{\mathrm{ord}} : (D_{\mathrm{ord}}, R_{\mathrm{ord}}) \xrightarrow{\sim} (\gamma, \in)$，并沿 [`Hierarchy.lean:18,91`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/Relative/Hierarchy.lean#L18-L91) 与 [`Rudimentary/Step.lean:12`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/Rudimentary/Step.lean#L12) 的 **13 个三元纯 $\Delta_0$ 算子 `rd_menu_l`** 将任意 $D \in J_\gamma(S_1)$（$\gamma < \omega_1^{\mathcal{M}}$）表示为从 $\{A, B, \omega\}$、内部有限个整层 $\{J_{\alpha_j}(S_1)\}$ 与有限个实数生成的**长度 $s = m + 1 \in \omega^{\mathcal{M}}$ 内部有限求值迹**（经 `Oc_pair_d` 与 `fr_encode_l` 压入单个实数 $a_0 \in \omega^\omega$，省去无穷 DAG、秩良序与二值重编码！）。在非标准 $\omega^{\mathcal{M}}$ 下，$j_G(\gamma)$ 在 $V_\theta[G] \models \mathrm{ZF}$ 中仍是真序数，故 $j_G(h_{\mathrm{ord}}) \in L(A^*, \mathbb{R}^*)$ 唯一锁定 $D^*$，**零尾迭代、零可测基数、零驻集塔**即接入 `qs_signed_trees_l` 证出整个超投射段 $\mathcal{P}(\mathbb{R}) \cap L_{\omega_1^{\mathcal{M}}}(A, \mathbb{R}) \subseteq {<}\delta_0\text{-uB}$ 且 $L_{\omega_1^{\mathcal{M}}}(A, \mathbb{R}) \models \mathrm{AD}$！
2. **无驻集塔的理论绝对天花板定理（尾迭代回推 $\implies (\mathbf{\Delta}^2_1(A))^{L(A, \mathbb{R})} = \mathcal{P}(\mathbb{R}) \cap L_{\delta^2_1(A)}(A, \mathbb{R}) \subseteq {<}\delta_0\text{-uB}$）**：
   - 经 Wave 6A & 9D 逐量词极限审稿确认（消除弱测试壳 $P_0 \not\models \mathrm{KP}$ 无法解码 `dr_lar_m` 的隐患！）：若 $D \in (\mathbf{\Delta}^2_1(A))^{L(A, \mathbb{R})}$ 具有无序数参数的正负传递见证矩阵 $(\theta_+, \theta_-)$，在地面 $\mathcal{M} \models \mathrm{ZFC}$ 中直接调用 [`TruthSyntax.lean:88`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/Relative/TruthSyntax.lean#L88) **`la_bound_l`** 将全体实数的见证集收进单层 $W_0 = J_{\beta_0}(S_1)$ 及其递归证书 $(D_c, H_c, W_c)$，配合 [`SetTruthReals.lean:121`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/SetTheory/Truth/SetTruthReals.lean#L121) **`st_rel_sat_l`**（`st_rel_delta_l`）装配为 10 参 **100% 纯 `IsDelta0` 证书 `Dw_cert0_d`**；
   - 将该 10 元组放入可数传递测试壳 $P_0 \prec V_{\alpha_{\mathrm{test}}}$ 参数列，直接由 **`smap_delta_l`（零 $P_0 \models \mathrm{KP}$ 假设！）** 读出原像 $\bar{\beta}_0 \in \mathrm{Ord} \cap P_0$，经尾迭代越过 $\bar{\beta}_0 < \ell \subseteq N_2$ 后，在 $E_2 = N_2[H_0] \models \mathrm{ZF}$ 中对 $W_E = J_{k_2(\bar{\beta}_0)}(S^*_2)$（$f_{\mathrm{bg}}(W_E) = \bar{W}_0$）调双向 `(st_image_l ...).mpr` 证得闭句 $\Phi_{\mathrm{cov}}(A^*_2, Z_2, k_2(a_0))$；
   - 因 $\bar{\beta}_0$ 已存在绑定于 `dr_lar_m` 内部，$\Phi_{\mathrm{cov}}$ 的自由名字 $[\sigma_2, f_2(\check{a}_0)]$ 100% 落在 $f_2 : N_\infty \to N_2$ 值域内且对称，由 `top_truth_l.mpr` 得 $N_2 \models o_2 \Vdash \Phi_{\mathrm{cov}}$，沿 $f_2, e$ 初等回推至**真 $V_\kappa \models \emptyset \Vdash_{P_{\mathrm{prod}}} \Phi_{\mathrm{cov}}$**，直接喂入唯一通用双树引擎 `qs_signed_trees_l` + 定理 5.1 **无需任何驻集塔立得 $(\mathbf{\Delta}^2_1(A))^{L(A, \mathbb{R})} \subseteq {<}\delta_0\text{-uB}$**！
3. **跨越 $\underset{\sim}{\delta}^2_1(A)$ 的不可数序数码基数坍缩反例与五级精细阈值总表**：
   - 取不可数序数码 $c_0 := \omega_1^{\mathcal{M}}$ 及 $D := \{x \in \mathbb{R}^{\mathcal{M}} \mid L(\mathbb{R})^{\mathcal{M}} \models \text{“}c_0\text{ 不可数”}\} = \mathbb{R}^{\mathcal{M}}$：一方面可数壳 $\pi_0^{-1}$ 将 $c_0$ 压扁为可数序数 $\bar{c}_0 < \omega_1^{\mathcal{M}}$ 且 $\bar{c}_0 \notin \mathrm{ran}(f_2)$，另一方面 $P_{\mathrm{prod}}$ 的首因子 $\mathrm{Col}(\omega, \delta_1)$ 坍缩 $\check{c}_0$ 迫使 $D^* = \emptyset \implies p[T_D^+] = \emptyset \neq D$！
   - 这从正反两面 **100% 精确锁定了决定性与泛 Baire 闭合的分叉点恰为 Martin–Steel / Woodin 尺度极限 $\underset{\sim}{\delta}^2_1(A)$**：

   | 精细点类层次（$A \in \Gamma^\infty$） | 参数编码与集合论复杂度 | **决定性（$\mathrm{AD}$）** 最弱大基数 | **${<}\delta_0\text{-uB}$ 闭合** 最弱大基数 |
   | :--- | :--- | :--- | :--- |
   | **第 0 级**：谓词自身及 $\Lambda_0(A) = \mathrm{Borel}(A)$ | 现成互补树 $(U^+, U^-)$ + 可数并补编织 | **$1$ 个 Woodin $\delta_0$**（`wd1_ub_det_l`；纯 `ZFC` 下 $L[\vec{\mu}]$ 中 $\Pi^1_2$-完备 $A \in \Gamma^\infty$ 证伪 $0$-Woodin $\mathrm{Det}(A)$！） | 纯 `ZFC`（$0$ Woodin）已对 $\mathrm{Borel}(A)$ 闭合；胜策纯 `ZFC` 全宇宙力迫持久！ |
   | **第 $0.5_n$ 级**：有限博弈包络 $\Lambda_n(A) = (\mathrm{Borel} \circ \Game)^n(\mathrm{Borel}(A)) \supseteq \mathcal{B}(\mathbf{\Sigma}^1_n(A))$（$1 \le n < \omega$） | 双有界闭集截断 `Rq_follows_prefix0_d` 保 `Cr_absorb_measured_d.specified` 测度池 $U_t$ + 迭代 `Demand/` 测度商树（`wd1_game_quantifier_ub_l`） | **$n+1$ 个 Woodin $\delta_0 < \dots < \delta_n$**（+ 不可达顶 $\theta$）得 $\Lambda_n(A)\text{-Det} \implies \mathbf{\Pi}^1_n(A)\text{-Det}$！（**最优边界**：细结构 $M_n[\vec{\mu}]$ 含 $n$ Woodin + 真类可测但 $\neg\mathbf{\Pi}^1_n(A)\text{-Det}$；对比 $A = \emptyset$ 因 Shoenfield $+1$ 与可测 $+1$ 白赚层得 Martin–Steel $\mathbf{\Pi}^1_{n+1}\text{-Det}$！） | **$n$ 个 Woodin $\delta_0 < \dots < \delta_{n-1}$**（+ 不可达顶 $\theta$，零可测依赖！每次 $\mathrm{Borel} \circ \Game$ 消耗 $1$ 个 Woodin 精确推进 $+1$ 层至 $\Lambda_n(A) \subseteq \mathbf{\Delta}^1_{n+1}(A)$） |
   | **第 1 级**：相对投射全谱系 $\mathbf{\Sigma}^1_\omega(A)$ | 固定层 $Q_0$ 上纯 `IsDelta0(A, ℝ, a₀)` | **$\omega$ Woodin + $1$ 不可达 $\theta$**（零尾迭代） | **$\omega$ Woodin + $1$ 不可达 $\theta$**（零尾迭代、零驻集塔） |
   | **第 2 级**：超投射截段 $\mathcal{P}(\mathbb{R}) \cap L_{\omega_1^{\mathcal{M}}}(A, \mathbb{R})$ | `wo_code_exists_l` + 13 算子内部有限求值迹 $a_0 \in \omega^\omega$ | **$\omega$ Woodin + $1$ 不可达 $\theta$**（零尾迭代！） | **$\omega$ Woodin + $1$ 不可达 $\theta$**（零尾迭代、零驻集塔！） |
   | **第 3 级**：稳定截段 $(\mathbf{\Delta}^2_1(A))^{L(A,\mathbb{R})} = \mathcal{P}(\mathbb{R}) \cap L_{\delta^2_1(A)}(A, \mathbb{R})$ | 无序数参数正负 $\Sigma_1(A, \mathbb{R}, a_0)$ 矩阵 $(\theta_+, \theta_-)$ | **$\omega$ Woodin + $1$ 可测 $\kappa$**（或 $\omega+2$ Woodin + $1$ 不可达） | **$\omega + 1$ Woodin + $1$ 不可达 $\theta$**（或 $\omega$ Woodin + $1$ 可测 $\kappa$；10 参纯 `IsDelta0` `Dw_cert0_d` + `HeightPreserve` + `top_truth_l` 回推，**零驻集塔**！紧致反例：$L(M_\omega \mid \mu)$ 含 $\omega$ Woodin + $\theta$ 但 $<_{M_\omega} \in (\Delta^2_1)^{L(\mathbb{R})}$ 无 Baire 性质！） |
   | **第 4 级**：全内模型 $\mathcal{P}(\mathbb{R}) \cap L(A, \mathbb{R})$ | 本质不可数序数码 $c_0 \ge \underset{\sim}{\delta}^2_1(A)$ | **仍只需 $\omega$ Woodin + $1$ 可测 $\kappa$**（最小坏码压回第 3 级，**零驻集塔**！） | 需 **可数驻集塔 $\mathbb{Q}_{<\delta}$**（仓库 `SingleTower*` 已零 `Acc` 就绪，见 [第 V 卷](LAR_AD_REMARK44.md)） |

---

## 6. 第 II 卷逐模块 Lean 4 函数级精确签名蓝图（`Nkpair_d` 80 槽 0 平移锁定主方案）

全仓统一采用 **`Nkpair_d` 有序对对称名 $\sigma_{AB} = \mathrm{Nkpair}(P, \dot{A}^*, r)$ + `base` 序列登记方案**（全部五层 14 个查询树模块 **0 行改动**，`lr_payoff_m : Formula 1 4` **0 字改动**，`qs_source_m : Formula 1 12`、`qs_input_m : Formula 1 80`、`nm_payoff_safe_m : Formula 1 9` **严格 0 槽位平移**）：

### 6.1 [`PayoffQuerySound.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InnerModel/Relative/PayoffQuerySound.lean) 与 [`ProductQueryTop.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Collapse/ProductQueryTop.lean)（`Rp_lar_pair_d`、0 槽位平移拆对与“一核三用”通用覆盖查询 `dm_lar_pair_cov_m`）

> **底层架构惊喜（“一核三用”零胶水复用）**：源码核验确认 [`QueryContext.lean:342`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Order/QueryContext.lean#L342) 的 `qs_context_l` **原本就对任意闭公式族 `{φ : Bool → Formula 1 4}` 完全多态**，且 [`QueryHull.lean:257,330`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/QueryHull.lean#L257-L331) 仅需任意 Baire 实数 `Fn0_d ω ω a`（无需限制为二值 `Bc_binary_d`）！因此将查询上传与双树引擎参数化在任意闭见证对 `θ : Bool → Formula 1 4` 上，**同一套 0 槽位平移引擎 `qs_signed_trees_l` 即可零重复代码同时驱动主定理 `wd_lar_trees_ad_l`、第 2 级超投射闭合 $L_{\omega_1^{\mathcal{M}}}(A, \mathbb{R}) \subseteq {<}\delta_0\text{-uB}$ 与第 3 级无驻集塔闭合 $(\mathbf{\Delta}^2_1(A))^{L(A, \mathbb{R})} \subseteq {<}\delta_0\text{-uB}$**！

```lean
-- 1. 通用单侧有序对解包查询公式（零配对解释 I 依赖，仅需 KP；非 Term 公式参数置于外层 section variable）：
section
variable {M : Structure.{u}} (hKP : M.Models KP) (ψ : Formula 1 4) (hc : ψ.FreeClosed)
attribute [local simp] dr_lar_closed_l
set_predicate Dq_lar_pair_fields_d / dq_lar_pair_m (K ω a x) bound in M
    using hKP, hKP.1, ψ, hc satisfies dq_lar_pair_read_l :=
  ⟪∃ A_star Z, kpair_sat_l(K, A_star, Z) ∧ A_star ⊆ Z ∧
    fn0_sat_l(ω, ω, a) ∧ fn0_sat_l(ω, ω, x) ∧ dr_lar_sat_l[ψ] (A_star, Z, rowₛ[a, x])⟫
end

-- 2. 通用空顶条件二择一覆盖句 Φ_cov(θ) : Formula 1 2（槽 [K, a]，同样仅需 KP）：
section
variable {M : Structure.{u}} (hKP : M.Models KP) (θ : Bool → Formula 1 4)
  (hct : (θ true).FreeClosed) (hcf : (θ false).FreeClosed)
attribute [local simp] dr_lar_closed_l
set_predicate Dm_lar_pair_cov_fields_d / dm_lar_pair_cov_m (K a) bound in M
    using hKP, hKP.1, hct, hcf satisfies dm_lar_pair_cov_read_l :=
  ⟪∃ A_star Z, kpair_sat_l(K, A_star, Z) ∧ A_star ⊆ Z ∧ a ∈ Z ∧
    ∀ y ∈ Z, dr_lar_sat_l[θ true] (A_star, Z, rowₛ[a, y]) ∨
             dr_lar_sat_l[θ false] (A_star, Z, rowₛ[a, y])⟫
end

-- 3. 通用背景内模型 L(A, ℝ) 上传真值谓词（主定理实例仅需 1 行 abbrev Lq_lar_signed_d）：
noncomputable defₛ Lq_lar_d (hZF : M.Models ZF) (ψ : Formula 1 4) (ω A a x : M.Domain) : Prop :=
  let I := kp_pair_l (ZF.modelsKP hZF)
  let L := lar_model_l hZF A
  ∃ B, Baire_d I ω B ∧ Fn0_d ω ω a ∧ Fn0_d ω ω x ∧
    ∃ A_L b : L.Domain, A_L.val = A ∧ b.val = B ∧
      ∃ v : Fin 2 → L.Domain, (v 0).val = a ∧ (v 1).val = x ∧ Sr_lar_truth_d A_L b ψ v

abbrev Lq_lar_signed_d (hZF : M.Models ZF) (φ : Formula 1 4) (s : Bool) (ω A a x : M.Domain) : Prop :=
  Lq_lar_d hZF (jp_lar_signed_m φ s) ω A a x

-- 4. 有序对打包对称名谓词（{M} 隐式，带 (hZF : M.Models ZF) 与 Rp_name_d 参数表 100% 同构，直接置入第 5 槽替换 rp_name_m）
set_predicate Rp_lar_pair_d / rp_lar_pair_m (ω A P σ) in M using hZF, hZF.1 :=
  ⟪∃ α_nm r, name_sat_l(P, α_nm) ∧ rp_name_sat_l(ω, A, P, r) ∧ nkpair_sat_l(P, α_nm, r, σ)⟫

-- 5. 保持 Formula 1 3 元数不变的最小坏码解包公式（K = ⟨A*, Z⟩，{φ : Formula 1 4} 不变！）
section
variable {M : Structure.{u}} (hZF : M.Models ZF) (φ : Formula 1 4) (hc : φ.FreeClosed)
set_predicate Dm_lar_pair_min_fields_d / dm_lar_pair_min_m (K a c) bound in M
    using hZF, hZF.1, φ, hc satisfies dm_lar_pair_min_read_l :=
  ⟪∃ A_star Z, kpair_sat_l(K, A_star, Z) ∧ ⌜dm_lar_min_m φ⌝ₚ(A_star, Z, a, c)⟫
end

-- 6. 由 Rp_name_d + Ap_name_d + Nkpair_d 一步导出 Rp_lar_pair_d 与双对称性 Fp_sym_name_d
theoremₛ Rp_lar_pair_d.of_ap_name_l {ω A P R r Y F₀ U_pos α_nm σ : M.Domain}
    (hw : M.IsOmega ω) (product : Fp_product_d hZF ω A P R)
    (rp : Rp_name_d hZF ω A P r) (ap : Ap_name_d ω P R r Y F₀ U_pos α_nm) (pair : Nkpair_d M P α_nm r σ) :
    Rp_lar_pair_d hZF ω A P σ ∧ Fp_sym_name_d I P R α_nm ∧ Fp_sym_name_d I P R σ
-- 同文件裁撤 122 行零调用死代码（Dm_prefix_d / minimum_prefix_l / counterexample_l），使 ProductQueryTop.lean 净减 ~30 行！
-- 配 Rp_name_d.lar_derived_model_l、Fp_sym_name_d.lar_minimum_top_l、forces_dm_min_to_cov_l 与通用顶条件分流 Rp_lar_pair_d.cov_query_top_l
-- （其中 cov_query_top_l 零 Fp_sym_name_d / 零 Bc_binary_d 前提，直接调用 0 行改动的 QueryAttempt.qs_truth_l！）
```

### 6.2 [`QueryTreeTruth.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Determinacy/QueryTreeTruth.lean)、[`TwinTreeSyntax.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeSyntax.lean)、[`TwinTreeOutward.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean) 与 [`MeasuredPayoffClose.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredPayoffClose.lean)

1. **`QueryTreeTruth.lean` 源秩层证书包 `Ap_lar_source_d`（对接全仓唯一 `Ub_tree_pair_d` / `Ub_poset_trees_d`）**：
   ```lean
   structure Ap_lar_source_d {c X R : M.Domain} (source : Smem_d I c X R)
       (native : (smdl_structure_l I (R := R) source.1.2.1).Models ZF)
       (ω A₀ P V σ : (smdl_structure_l I (R := R) source.1.2.1).Domain)
       (B_sp A_set : M.Domain)
       (ȧ_star r_nm Γ̃ Ỹ F̃ Ũ_pos Ũ_neg : (smdl_structure_l I (R := R) source.1.2.1).Domain) : Prop where
     baire : Baire_d I ω.val B_sp
     in_rank : M.mem A_set X
     trees : Ub_poset_trees_d hZF P.val V.val P.val ω.val B_sp A_set Γ̃.val Ỹ.val F̃.val Ũ_pos.val Ũ_neg.val
     local_pair : Ub_tree_pair_d native P V P ω Γ̃ Ỹ F̃ Ũ_pos Ũ_neg
     rp_name : Rp_name_d native ω A₀ P r_nm
     ap_name : Ap_name_d (M := smdl_structure_l I (R := R) source.1.2.1) ω P V r_nm Ỹ F̃ Ũ_pos ȧ_star
     pair : Nkpair_d (smdl_structure_l I (R := R) source.1.2.1) P ȧ_star r_nm σ
   ```
   - `qs_tree_truth_l` 对任意闭 `{ψ : Formula 1 4} (hc : ψ.FreeClosed)` 多态，接收 `(ap_src : Ap_lar_source_d ...)`、`(fa : Fn0_d ω.val ω.val a₀.val)` 与 `(extraC : ∀ j : Fin 7, ∃ i, Rd_entry_d i ([ȧ_star.val, r_nm.val, Γ̃.val, Ỹ.val, F̃.val, Ũ_pos.val, Ũ_neg.val].get j) C)`（由 `TwinTreeOutward.lean:903` 用 `jt_params_finite_l` 前插进 `base` 序列并从 **0 行改动 `qs_context_l`** 的第 6 输出 `coverB` 直接读出！），对 `ap_src.local_pair` 与 `ap_src.ap_name` 一行 `transferₛ` 下传至 $B_{\mathrm{cand}}$ 后调 `gh_lar_query_upload_l` 直接输出 `Relative.Lq_lar_d hZF ψ ω.val A_set a₀.val x`！
2. **`TwinTreeSyntax.lean` & `TwinTreeOutward.lean`（80 个槽位 `0..79` 一个数字都不动 + 唯一双树主引擎 `qs_signed_trees_l`！）**：
   - `TwinTreeSyntax.lean:155-200`（`qs_collapse_cover_l`，微改 ~6 行）：对 `{θ : Bool → Formula 1 4}` 多态，将 `Rp_name_d` 换为 `Rp_lar_pair_d`、`dm_min_m` 换为 `dm_lar_pair_cov_m θ`、`dq_signed_m` 换为 `dq_lar_pair_m (θ s)`；
   - `TwinTreeOutward.lean`：定义通用覆盖源公式 `qs_source_cov_m (θ : Bool → Formula 1 4) : Formula 1 12`（保持槽 `0..11` 与 `qs_input_cov_m θ : Formula 1 80` 全部下标 `0..79` **严格 0 改动**；无序数码的通用入口内部以 `o.val` 填充闲置槽 `a[13], a[15]`，对外签名零虚空参数，严格遵守 `AGENTS.md` Rule 15！）以及最小坏码薄包装 `qs_source_min_m φ : Formula 1 12` + 8 行纯 `ZF` 桥接 `Qs_source_min_d.to_cov_l`；
   - **唯一通用双树与决定性输出核 `qs_signed_trees_l`**：给定 `o ⊩_P dm_lar_pair_cov_m θ [σ, sa]` 与背景 `Lq_lar_d (θ true)` / `Lq_lar_d (θ false)` 互斥性，一步在任意较小 Woodin 基数 $\alpha \subseteq \kappa$ 的小坍缩 $Q = \mathrm{Col}(\omega, \alpha)$（配合 `ub_small_poset_absorb_l` 即一切 $|C| \le \alpha$ 偏序）上同时输出 **`Ub_poset_trees_d`、双侧投影刻画 `p[T_pos] = D_pos` 与必胜证书 `Td_winner_d`**！由此：
     - **实例 1（主定理 `qs_no_minimum_l` / `wd_lar_trees_ad_l`）**：取 `θ := jp_lar_signed_m φ`，接 `Qs_source_min_d.to_cov_l` 25 行直接导出最小坏码矛盾；
     - **实例 2（第 1–2 级 $L_{\omega_1^{\mathcal{M}}}(A, \mathbb{R}) \subseteq {<}\delta_0\text{-uB}$）**：取 `wo_code_exists_l` + 13 算子内部有限求值迹的正负矩阵 `θ_trace`，零尾迭代一步输出 `<δ₀`-互补树与决定性；
     - **实例 3（第 3 级 $(\mathbf{\Delta}^2_1(A))^{L(A, \mathbb{R})} \subseteq {<}\delta_0\text{-uB}$）**：取无序数参数互斥穷尽对 `fun s => if s then θ_pos else θ_neg`，经测试壳反射 + 尾迭代 + `top_truth_l.mpr` 回推，零驻集塔一步输出 `<δ₀`-互补树与决定性！
3. **`MeasuredPayoffClose.lean`（`nm_payoff_safe_m : Formula 1 9` 与 `Fin 12` 置换表 0 下标改动！）**：
   - `nm_payoff_safe_rank_l` 在真秩层 $V_\kappa$ 接收 `ap_src` 一行调 `qs_no_minimum_l`；
   - `nm_payoff_derived_l` 在尾模型 $N_2$ 接收 `(name : Rp_lar_pair_d ...)` 与 `(sym : Fp_sym_name_d ...)`（由 $N_\infty \to N_2$ `transferₛ` 搬运 `Ap_name_d` + `Nkpair_d` 后调 `Rp_lar_pair_d.of_ap_name_l` 自动给出！）；
   - `nm_payoff_close_l` 结合 `ap_background_image_l` 识别 $f_{\mathrm{bg}}(A^*_2) = y_A \implies f_{\mathrm{bg}}(\mathrm{TC}(\{A^*_2, B_2\})) = y_1$，调零改动的 `jp_pull_l` 闭合矛盾！
4. **`LReal.lean` 九大旗舰主定理、$A = \emptyset$ 的 6 行无损退化与 10 行策略下传**：
   - 顶层完整交付 9 条最弱前提定理：`wd_lar_trees_ad_l`（$\omega+1$ Woodin + $1$ 可测 + 单乘积偏序互补树）、`wd_ub_lar_ad_l`、`wd_proper_lar_trees_ad_l`（仅需 $\omega+2$ Woodin + $1$ 强不可达 $\theta$ + 单乘积偏序互补树，**零可测、零真类 Woodin**！）、`wd_proper_ub_lar_ad_l`、**原签名逐字符 0 改动**的 `wd_lr_ad_l` 与 `wd_proper_lr_ad_l`（调 `ub_empty_poset_trees_l` + `lar_model_empty_eq_l` 6 行直接导出！）、单 Woodin `wd1_trees_det_l`、`wd1_ub_det_l` 以及三层战略贯通 `wd1_ub_strategy_trinity_l`（其中策略向无选择内模型 $L(A, \mathbb{R})$ 的下传 `lar_gm_win_inward_l` 由 [`GameWitness.lean:70-87`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Descriptive/Game/GameWitness.lean#L70-L87) `gs_setup_l` + `gs_encode_l` + `gs_decode_l` 在 **10 行纯 `ZF`** 内闭合！）。
