# 第 III 卷：互补树秩压缩、对称坍缩重解释 $\dot{A}^*$、迭代吸收与正规测度尾迭代

> **关联总纲**：[LAR_AD.md](LAR_AD.md) · **姊妹卷**：[第 II 卷（类型博弈与查询树）](LAR_AD_TYPE_GAME.md) · [第 IV 卷（泛 Baire 与相对内模型）](LAR_AD_RELATIVE.md) · [第 V 卷（底层结构与 Remark 4.4）](LAR_AD_REMARK44.md) · [第 VI 卷（10 层编译级战术代码图谱）](LAR_AD_TACTIC_BLUEPRINT.md)
> **全局模型约定**：全文在满足一阶 $\mathrm{ZFC}$ 的任意隶属结构 $\mathcal{M}$（`hZFC : M.Models ZFC`）中工作，内部自然数集记为 $\Omega$（`hw : M.IsOmega Ω`），**绝不假定 $\mathcal{M}$ 外部良基（无 `Acc M.mem κ`），亦绝不假定 $\Omega$ 外部标准**。

---

## 1. 吸收—尾迭代管线的全局架构与零改动边界

在现有 $L(\mathbb{R}) \models \mathrm{AD}$ 证明（[`MeasuredCounterPayoff.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredCounterPayoff.lean)）中，给定严格递增的 Woodin 基数序列 $A : \Omega \to \kappa$（$\delta_0 < \delta_1 < \dots < \kappa$）与上方的可测基数 $\kappa$（`Measurable_d I κ`），反证管线分四段闭合：

1. **序列右移切分**（`nm_woodin_tail_l`）：切出最小 Woodin 基数 $\alpha = \delta_0$ 供双树地面定理 `td_ground_l` 使用，将尾序列 $A'(i) = \delta_{i+1}$（首项 $K = \delta_1 > \delta_0$，上界 $\mu = \sup_i \delta_{i+1} < \kappa$）及其有限支撑坍缩乘积 $P_{\mathrm{prod}} = \prod_{i \in \Omega} \mathrm{Col}(\Omega, \delta_{i+1}) \in V_\kappa$ 装入根可数壳 $X_0 \prec V_\kappa$（带初等反坍缩映射 $j : X_0 \to V_\kappa$）。
2. **吸收测试壳实数的 $\Omega$-步迭代树**（`nm_counterexample_run_l`）：取包含反例收益数据的可数传递测试壳 $P_0 \prec V_\beta$（反坍缩映射 $\pi_0 : P_0 \to V_\beta$，序数上界 $\gamma = \mathrm{Ord} \cap P_0$），构造 $\Omega$-步迭代树将 $X_0$ 迭代至直接极限 $N_\infty$（迭代腿 $e_0 : X_0 \to N_\infty$，返回映射 $e : N_\infty \to V_\kappa$，满足交换三角形 **$e \circ e_0 = j$**），同时构造 $N_\infty$-泛型滤子 $H_0$，使有限阶段对称实数并精确等于测试壳实数集 $\mathbb{R} \cap P_0$。
3. **$V_\kappa$ 排除最小坏码与长度 $\ell$ 正规测度尾迭代提升**（`nm_tail_step_l` & `nm_payoff_safe_rank_l`）：在真实秩层 $V_\kappa$ 上证真“无顶条件最小坏码”的一阶排除句 $\psi_{\mathrm{safe}}$，沿返回映射 $e : N_\infty \prec V_\kappa$ 拉回 $N_\infty$；再选取超过测试壳高度的可数极限序数 $\ell > \gamma$，用 $\kappa$ 上的正规超滤子对包络模型做长度 $\ell$ 的内部尾迭代，限制到低层得初等嵌入 $f_2 : N_\infty \prec N_2$，满足 **$\ell \subseteq N_2$ 且 $\forall t \in N_\infty,\; f_2(t) = t$（逐点恒等！）**。
4. **越界末模型反例拉回对撞**（`nm_payoff_close_l`）：在 $N_2[H_0]$ 中，实数集仍是 $\mathbb{R} \cap P_0$，排除句 $\psi_{\mathrm{safe}}$ 给出派生模型满足决定性；而 $\ell \subseteq N_2$ 保证测试壳 $P_0$ 中反例收益的层号与定义序数码全部落在 $N_2$ 内，由 `jp_pull_l` 拉回导出矛盾！

### 1.1 两大致命雷区与一举廓清的破局定理

将上述管线推广到 $L(A, \mathbb{R})$ 时面临两处潜在结构冲突：
- **雷区 1（树高越过可测基数 $\kappa$）**：泛 Baire 集 $A$（例如由高于 $\kappa$ 的大基数产生的集或任意 $A \in \Gamma^\infty$）给出的 $P_{\mathrm{prod}}$-互补树 $(U^+, U^-) \subseteq (\Omega \times \Gamma^\pm)^{<\Omega}$ 中，辅助字母表 $(\Gamma^+, \Gamma^-)$ 的秩**可能远大于 $\kappa$**！若 $(U^+, U^-) \notin V_\kappa$，它们无法进入低层壳 $X_0 \prec V_\kappa$，更会在临界点为 $\kappa$ 的长度 $\ell$ 正规测度尾迭代中被非平凡拉伸，破坏 $f_2$ 对树与对称名的逐点固定性！
- **雷区 2（非标准 $\Omega$ 下的分支搬运与伪分支排除）**：在 $E_\infty = N_\infty[H_0]$ 与 $E_2 = N_2[H_0]$ 中，$\Omega$ 可能外部非标准，不能对长度 $n \in \Omega$ 做宿主递归来复合返回映射。

**本卷核心成果**：
1. **证明纯一阶 $\mathrm{ZFC}$ + $\kappa$ 强不可达下的互补树秩压缩引理（定理 2.1）**：无需 $\kappa$ 上方任何大基数，对任意偏序 $P_0 \in V_\kappa$ 及任意秩的 $P_0$-互补树对 $(U^+, U^-)$，总存在压缩进 $V_\kappa$ 的集合字母表 $\bar{\Gamma} \in V_\kappa$ 与树对 $(\tilde{U}^+, \tilde{U}^-) \in V_\kappa$，保持地面投影 $p[\tilde{U}^+] = A$、$p[\tilde{U}^-] = \mathbb{R} \setminus A$ 且仍为 $P_0$-绝对互补树！
2. 由此 $(\tilde{U}^+, \tilde{U}^-) \in V_\kappa$ 直接装入 `nm_root_l` 的多态参数向量（`Fin 11`），在尾迭代 $f_2 : N_\infty \to N_2$ 下**逐点字面不动**，使得 **`MeasuredWoodinTail.lean`、`MeasuredRoot.lean`、`MeasuredRawEdge.lean`、`MeasuredLimit.lean`、`MeasuredTestRun.lean`、`MeasuredRealLimit.lean`、`MeasuredTailRun.lean`、`MeasuredTailHeight.lean`、`MeasuredTail.lean`、`TestRun.lean`（1091 行）、`Target.lean`、`Limit.lean` 全部保持严格 0 行改动**（仅在 [`Links.lean:835`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/Links.lean#L835) 改 1 行原位替换唯一供 `QueryHull.lean:44` 消费的第 3 号查询公式 `dr_m → dr_lar_query_m`）！
3. **单一偏序最弱前提核验（`AGENTS.md` Rule 12）**：全证明链中 $(U^+, U^-)$ **从未**在小坍缩 $\mathrm{Col}(\Omega, \delta_0)$ 扩张中被求值，其所有泛型求值**100% 仅发生在单一右移乘积偏序 $P_{\mathrm{prod}} = \prod_{i \in \Omega}^{\mathrm{fin}} \mathrm{Col}(\Omega, \delta_{i+1})$ 及其初等副本/原像上**；且同一套 `ub_tree_compress_l` 同时闭合**有可测基数路线**（$\omega$ 个 Woodin + 1 个可测 $\kappa$）与**无可测基数路线**（$\omega + 2$ 个 Woodin + 1 个强不可达 $\theta$，见 §4.4）。

---

## 2. 互补树秩压缩引理（纯一阶 $\mathrm{ZFC}$ + $\kappa$ 强不可达）

先注意到一项免费的不交性简化（**自由不交引理**）：若树对 $(U^+, U^-)$ 在**地面模型 $\mathcal{M} \models \mathrm{ZFC}$** 中已满足 $p[U^+]^{\mathcal{M}} = A$ 与 $p[U^-]^{\mathcal{M}} = \mathbb{R} \setminus A$，则纤维积树 $U_{\otimes} := U^+ \otimes U^-$（定义在字母表 $\Omega \times (\Gamma^+ \times \Gamma^-)$ 上）在 $\mathcal{M}$ 中无无穷分支。由 $\mathcal{M} \models \mathrm{DC}_\Omega$（`ZFC.dc_l`）及 [`TreeWellFounded.lean:280`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Descriptive/Tree/TreeWellFounded.lean#L280) / [`TreeProjectionTransfer.lean:503`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Cardinals/TreeProjectionTransfer.lean#L503) 的 `tree_rank_l`，在地面 $\mathcal{M}$ 内存在严格递降的序数树秩函数 $r_{\mathrm{rk}} : U_{\otimes} \to \alpha_{\mathrm{rk}}$（`Cg_rank_d`，其一阶公式 `cg_rank0_m` 已由 `cg_rank0_delta_l` 证为纯 `IsDelta0`！）。对**任何**力迫扩张 $\mathcal{M}[G]$，地面嵌入 $k : \mathcal{M} \to \mathcal{M}[G]$ 将 $r_{\mathrm{rk}}$ 搬运为 $k(U_{\otimes})$ 上的序数树秩（`image_tree_rank_l`），从而在 $\mathcal{M}[G]$ 中**自动无条件保证 $p[k(U^+)]^{\mathcal{M}[G]} \cap p[k(U^-)]^{\mathcal{M}[G]} = \emptyset$**！

> **定理 2.1（互补树向 $V_\kappa$ 的 Löwenheim–Skolem 秩压缩引理 `ub_tree_compress_l`）**
> 设 $\mathcal{M} \models \mathrm{ZFC}$，$\kappa$ 是强不可达基数（特别地，当 `Measurable_d I κ` 时由 `meas.regular_l` 与 `meas.strong_limit_l` 自动成立）且 $\Omega \in \kappa$。设 $(Q_0, R_0, z_0)$ 是满足 $Q_0, R_0, z_0 \in V_\kappa$ 的任意偏序（`Cond_order_d M Q₀ R₀ z₀`），$A \subseteq \mathbb{R} = \Omega^\Omega$，且存在任意辅助集 $\Gamma^+, \Gamma^-$（**其秩可任意超越 $\kappa$**）上的树对 $(U^+, U^-)$ 满足：
> 1. $\mathcal{M} \models p[U^+] = A$ 且 $\mathcal{M} \models p[U^-] = \mathbb{R} \setminus A$；
> 2. 每个正条件 $p \in Q_0 \setminus \{z_0\}$ 均力迫 `td_cover0_m`（即在 $(Q_0, R_0, z_0)$ 泛型扩张中 $p[\check{U}^+] \cup p[\check{U}^-] = \mathbb{R}$）。
>
> 则在 $\mathcal{M}$ 内部存在**小于 $\kappa$ 的集合 $\bar{\Gamma}^+, \bar{\Gamma}^- \in V_\kappa$**（及 $\tilde{Y}^\pm = \Omega \times \bar{\Gamma}^\pm \in V_\kappa$、$\tilde{F}^\pm = (\tilde{Y}^\pm)^{<\Omega} \in V_\kappa$）上的树对 $(\tilde{U}^+, \tilde{U}^-) \in V_\kappa$，同样满足：
> 1. $\mathcal{M} \models p[\tilde{U}^+] = A$ 且 $\mathcal{M} \models p[\tilde{U}^-] = \mathbb{R} \setminus A$；
> 2. **在 $\mathcal{M}$ 与 $(V_\kappa, \in)$ 中同时成立**：每个正条件 $p \in Q_0 \setminus \{z_0\}$ 均力迫 `td_cover0_m` 对 $(\tilde{U}^+, \tilde{U}^-)$ 成立（且拥有属于 $V_\kappa$ 的纤维积树秩证书 `Cg_rank_d`，在一切扩张中互斥）！

### 定理 2.1 的完整纸面证明（100% 纯 $\Delta_0$ 原始关系幂集证书 $\Theta_{\mathrm{dense}}^{\Delta_0}$，零外部良基假设）

> **形式化审稿防呆说明（为什么必须彻底避开 `Forces_d` 与递归 `Check_d` 池）**：
> 1. 在仓库 [`Truth/Truth.lean:35-68`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Truth/Truth.lean#L35-L68) 与 [`Atomic/Recursion.lean:43`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Atomic/Recursion.lean#L43) 中，`force_at_m` 将每个量词翻译为无界全体名字量词 `∀ x, name_m(Q₀, x)` 且 `eq_force_m` 含无界 `∃ F`；同时若 $Q_0$ 含秩 $\ge \omega$ 的条件 $p_0$，递归检查名 $\check{d}_{p_0}$ 的秩会膨胀过 $\omega \cdot 2 > \eta_0 + 7$！因此 `Forces_d` 绝非 $\Delta_0$ 公式，不能从基数 $\le \lambda < \kappa$ 的非 $\mathrm{ZFC}$ 坍缩集 $(\bar{M}_0, \in)$ 沿恒等包含抬回 $\mathcal{M}$。
> 2. **一石三鸟的纯 $\Delta_0$ 解法**：直接以**地面原始关系幂集** $\mathcal{W}_{\mathrm{real}} := \mathcal{P}((\Omega \times \Omega) \times Q_0)$ 与 $\mathcal{W}_\pm := \mathcal{P}((\Omega \times Y^\pm) \times Q_0)$ 替代递归好名字池！既无需任何 `Check_d` 图（字面满足 $\mathcal{W}_{\mathrm{real}} \in V_{\eta_0 + 7}$），又使等价的稠密覆盖句 $\Theta_{\mathrm{dense}}^{\Delta_0}$ 成为 **100% 纯 `IsDelta0` 公式**，一次性打通 $V_\alpha$、$\bar{M}_0$、$\mathcal{M}$ 与 $(V_\kappa, \in)$！

#### 第一步：锁定低层秩段 $V_\eta \in V_\kappa$、原始实数关系幂集 $\mathcal{W}_{\mathrm{real}} \in V_\eta$ 与无穷基数界 $\lambda \in \kappa$
1. 因 $\Omega, Q_0, R_0, z_0 \in V_\kappa$ 且 $\kappa$ 为极限序数，存在序数 $\eta_0 \in \kappa$ 使 $\Omega, Q_0, R_0, z_0 \in V_{\eta_0}$。取内部有限后继 $\eta := \eta_0 + 7 \in \kappa$。
2. 在 $V_\eta$ 内，$D_\Omega = \Omega \times \Omega \in V_{\eta_0 + 3}$，地面 Baire 空间 $B = \Omega^\Omega \subseteq \mathcal{P}(D_\Omega)$ 满足 $B \in V_{\eta_0 + 5}$，$A \subseteq B$ 满足 $A \in V_{\eta_0 + 6}$；且地面原始实数条件关系幂集
   $$\mathcal{W}_{\mathrm{real}} \;:=\; \mathcal{P}\bigl((\Omega \times \Omega) \times Q_0\bigr)$$
   因 $(\Omega \times \Omega) \times Q_0 \in V_{\eta_0 + 5}$ 而**字面满足 $\mathcal{W}_{\mathrm{real}} \in V_{\eta_0 + 7} = V_\eta$ 且 $\mathcal{W}_{\mathrm{real}} \subseteq V_\eta$**！
3. 因 $\kappa$ 强不可达，调用 [`InaccessibleHierarchy.lean:16`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InaccessibleHierarchy.lean#L16) 的 `ZFC.inaccessible_level_small_l` 得序数 $\mu \in \kappa$ 使 $|V_\eta| \le \mu$；再紧接调用 [`SmallBound.lean:17`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Card/SmallBound.lean#L17) 的 **`ZF.common_cardinal_l`**（传入 $\Omega \in \kappa$ 与 $\mu \in \kappa$），一步产出**内部无穷基数 $\lambda \in \kappa$**（`M.IsInfiniteCardinal I Ω λ`）使 $|V_\eta| \le \lambda < \kappa$！

#### 第二步：力迫穷尽性 `td_cover0_m` 的 100% 纯 `IsDelta0` 原始关系幂集等价刻画 $\Theta_{\mathrm{dense}}^{\Delta_0}$
对任意字母表 $Y^\pm = \Omega \times \Gamma^\pm$（序列空间 $F^\pm$）上的树对 $(T^+, T^-)$，令 $\mathcal{W}_\pm := \mathcal{P}((\Omega \times Y^\pm) \times Q_0)$。定义两个**所有量词均严格有界在集合参数上的纯 `IsDelta0` 公式**：
1. **$\mathrm{ForcedReal}_0(Q_0, R_0, z_0, \Omega, p, D)$**（对 $D \in \mathcal{W}_{\mathrm{real}}$ 表示 $D$ 在 $p$ 下解码为 $\Omega \to \Omega$ 全函数）：
   - *单值相容*：$\forall q_1 \in Q_0 \setminus \{z_0\},\; q_1 \le_{R_0} p \to \forall n, m_1, m_2 \in \Omega,\; \forall r_1, r_2 \in Q_0,\; (q_1 \le_{R_0} r_1, r_2 \land \langle\langle n, m_1 \rangle, r_1\rangle \in D \land \langle\langle n, m_2 \rangle, r_2\rangle \in D) \to m_1 = m_2$；
   - *逐位稠密*：$\forall n \in \Omega,\; \forall q_1 \in Q_0 \setminus \{z_0\},\; q_1 \le_{R_0} p \to \exists q_2 \in Q_0 \setminus \{z_0\},\; \exists m \in \Omega,\; \exists r \in Q_0,\; q_2 \le_{R_0} q_1, r \land \langle\langle n, m \rangle, r\rangle \in D$。
2. **$\mathrm{ForcedBranchProj}_0(Q_0, R_0, z_0, \Omega, \Gamma^\pm, Y^\pm, T^\pm, q, D, E^\pm)$**（对 $E^\pm \in \mathcal{W}_\pm$）：
   - $E^\pm$ 在 $q$ 下单值相容且对 $\Omega \to Y^\pm$ 逐位稠密；
   - *左投影匹配稠密*：$\forall n \in \Omega,\; \forall q_1 \in Q_0 \setminus \{z_0\},\; q_1 \le_{R_0} q \to \exists q_2 \in Q_0 \setminus \{z_0\},\; \exists m \in \Omega,\; \exists \gamma \in \Gamma^\pm,\; \exists y \in Y^\pm,\; \exists r_D, r_E \in Q_0,\; q_2 \le_{R_0} q_1, r_D, r_E \land y = \langle m, \gamma \rangle \land \langle\langle n, m \rangle, r_D\rangle \in D \land \langle\langle n, y \rangle, r_E\rangle \in E^\pm$；
   - *内部有限前缀落入 $T^\pm$ 稠密（零外部 `Nat` 归纳，完全兼容非标准 $\Omega$！）*：
     $$\forall l \in \Omega,\; \forall q_1 \in Q_0 \setminus \{z_0\},\; q_1 \le_{R_0} q \longrightarrow \exists q_2 \in Q_0 \setminus \{z_0\},\; \exists s_0 \in T^\pm,\; q_2 \le_{R_0} q_1 \land \mathrm{Fn0\_d}(l, Y^\pm, s_0) \land \forall i \in l,\; \forall y \in Y^\pm,\; \mathrm{Rd\_entry\_d}(i, y, s_0) \to \exists r \in Q_0,\; q_2 \le_{R_0} r \land \langle\langle i, y \rangle, r\rangle \in E^\pm.$$

**断言 2.2（纯 $\Delta_0$ 稠密刻画）**：在任意 $\mathrm{ZFC}$ 模型（特别是 $\mathcal{M}$ 与 $(V_\kappa, \in)$）中，$\forall p \in Q_0 \setminus \{z_0\},\; p \Vdash_{Q_0} \texttt{td\_cover0\_m}$ 等价于如下**纯 `IsDelta0` 公式** $\Theta_{\mathrm{dense}}^{\Delta_0}(Q_0, R_0, z_0, \Omega, \Gamma^+, Y^+, T^+, \Gamma^-, Y^-, T^-, \mathcal{W}_{\mathrm{real}}, \mathcal{W}_+, \mathcal{W}_-)$：
$$\forall p \in Q_0 \setminus \{z_0\},\; \forall D \in \mathcal{W}_{\mathrm{real}},\; \Bigl(\mathrm{ForcedReal}_0(p, D) \longrightarrow \exists q \in Q_0 \setminus \{z_0\},\; q \le_{R_0} p \land \bigl[\exists E^+ \in \mathcal{W}_+,\; \mathrm{ForcedBranchProj}_0(\dots, T^+, q, D, E^+) \lor \exists E^- \in \mathcal{W}_-,\; \mathrm{ForcedBranchProj}_0(\dots, T^-, q, D, E^-)\bigr]\Bigr).$$
*证明*：经 `FirstOrderSemantics.countable_consequence_l` + `forces_of_countable_generics_l`（[`Criterion.lean:240`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Reflection/Criterion.lean#L240)）转入可数 $\mathrm{ZFC}$ 模型 $\mathcal{N}$ 及其泛型扩张 $\mathcal{N}[G]$（地面嵌入 $k : \mathcal{N} \to \mathcal{N}[G]$ 成员满）：
- 任意 $D \in \mathcal{W}_{\mathrm{real}}$ 在 $\mathcal{N}[G]$ 中按 $\mathrm{decode}_G(D) := \{\langle k(n), k(m) \rangle \mid \exists r \in G,\; \langle\langle n, m \rangle, r\rangle \in D\}$ 解码（反之任意泛型函数 $g : k(\Omega) \to k(X)$ 由名字 $\tau$ 经 $E_\tau = \{\langle\langle i, y \rangle, r\rangle \mid r \Vdash \check{\langle i, y \rangle} \in \tau\} \in \mathcal{W}_X^{\mathcal{N}}$ 表示）；
- 对任意（含非标准）长度 $l \in \Omega^{\mathcal{N}}$，分支 $f \in [k(T^\pm)]$ 的截断 $f \upharpoonright k(l) \in k(T^\pm)$ 由 $k$ 的**成员满性**必等于某个地面节点 $k(s_0)$（$s_0 \in T^\pm$），取力迫 $f \upharpoonright k(l) = k(s_0)$ 的**单个条件** $q_2 \in G$ 即同时覆盖全部 $i \in l$！
- **正存在单调性**：$\Theta_{\mathrm{dense}}^{\Delta_0}$ 对 $\mathcal{W}_+, \mathcal{W}_-$ 仅含正有界存在量词 $\exists E^\pm \in \mathcal{W}_\pm$，故当 $\bar{\mathcal{W}}_\pm \subseteq \tilde{\mathcal{W}}_\pm$ 时无条件向上保持！

#### 第三步：免 `ZF.lr_finite_l` 传递容器 $U = \mathrm{TC}(A_{\mathrm{seed}})$ 与无穷基数 $\lambda < \kappa$ 的司寇伦坍缩入 $V_\kappa$
1. **一行锁定不动传递核 $T_0 \in V_\kappa$**：由 $B = \Omega^\Omega \in V_\kappa$（`ZF.v_function_space_mem_l`）及 $A \subseteq B$，直接调用 [`CumulativeClosure.lean:80`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/CumulativeClosure.lean#L80) 的零公理引理 **`v_subset_mem_l`** 一行立得 **$A \in V_\kappa$**！故不动传递核 $T_0 := \mathrm{TC}(\{\Omega, A, B, Q_0, R_0, z_0, \mathcal{W}_{\mathrm{real}}\}) \in V_\kappa$ 满足 $|T_0| \le \lambda < \kappa$。
2. **并入分支幂集 $\{Q_{\mathrm{pos}}, Q_{\mathrm{neg}}\}$ 彻底省去 `ZF.lr_finite_l`**：将两个地面分支幂集 $Q_{\mathrm{pos}} := \mathcal{P}(\Omega \times Y^+)$、$Q_{\mathrm{neg}} := \mathcal{P}(\Omega \times Y^-)$ 与纤维积树秩 $(W, \rho_{\mathrm{rk}}, \alpha_{\mathrm{rk}})$ 一并纳入 13 元种子集
   $$B_0 := \{\Gamma^+, Y^+, U^+, \mathcal{W}_+, Q_{\mathrm{pos}},\; \Gamma^-, Y^-, U^-, \mathcal{W}_-, Q_{\mathrm{neg}},\; W, \rho_{\mathrm{rk}}, \alpha_{\mathrm{rk}}\}, \qquad A_{\mathrm{seed}} := T_0 \cup B_0,$$
   并直接取传递闭包容器 $U := \mathrm{TC}(A_{\mathrm{seed}})$（**完全无需极限秩层 $V_\alpha$ 与 `ZF.lr_finite_l`**！）：在 $(U, \in)$ 上，笛卡尔积 `Prod0_d(Ω, Γ±, Y±)`、不提及序列空间的树结构 `Tree0_d(Ω, Y±, U±)`、有界于 $Q_{\mathrm{pos}} / Q_{\mathrm{neg}}$ 的地面分支投影 `Branch0_d(Ω, Y±, U±, x, q)`、纤维积树秩 `Ub_disjoint_rk0_d` 以及稠密覆盖 $\Theta_{\mathrm{dense}}^{\Delta_0}$ **合取为单一 20 参数纯 `IsDelta0` 证书 `Ub_dense0_d`**，由 $\Delta_0$ 绝对性从 $\mathcal{M}$ 直接下传至传递集 $(U, \in)$！
3. 调用 [`ElementaryTrace.lean:18`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/SetTheory/Embedding/ElementaryTrace.lean#L18) 的 **`selem_hull_bound_l`**（原生支持任意无穷基数 $\lambda$！）与 [`Internal/Collapse.lean:40`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/SetTheory/Internal/Collapse.lean#L40) 的 **`selem_collapse_l`**（10 行组合为 `selem_hull_card_collapse_l`）：在 $(U, \in)$ 中取包含 $A_{\mathrm{seed}}$（$|A_{\mathrm{seed}}| \le \lambda < \kappa$）的司寇伦壳并坍缩，得到传递集 $\bar{M}_0$（满足 $|\bar{M}_0| \le \lambda < \kappa$）与完整内部初等反坍缩映射 $\pi : (\bar{M}_0, \in) \to (U, \in)$（`Smap_d`）。
4. **一行证出 $\bar{M}_0 \in V_\kappa$**：调用 [`InaccessibleHierarchy.lean:81`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/InaccessibleHierarchy.lean#L81) 的 **`ZFC.inaccessible_hereditary_l`**（$H_\kappa = V_\kappa$），由 $\bar{M}_0$ 传递且 $|\bar{M}_0| \le \lambda \in \kappa$ 立得 **$\bar{M}_0 \in V_\kappa$**，故 $\bar{M}_0$ 的所有成员均属于 $V_\kappa$！
5. **逐点固定 $T_0$**：因 $T_0$ 传递且 $T_0 \subseteq A_{\mathrm{seed}} \subseteq \mathrm{ran}(\pi)$，由 [`EmbeddingFixed.lean:37`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Collapse/EmbeddingFixed.lean#L37) 的 **`mem_embedding_fixed_l`** 得 $\forall z \in T_0,\; \pi(z) = z$，特别地 $\pi(Q_0)=Q_0, \pi(R_0)=R_0, \pi(z_0)=z_0, \pi(\Omega)=\Omega, \pi(B)=B, \pi(A)=A, \pi(\mathcal{W}_{\mathrm{real}})=\mathcal{W}_{\mathrm{real}}$ 且 $\forall x \in B,\; \pi(x) = x$！

#### 第四步：纯 `ZF` 反向桥 `ub_dense0_to_force_cover_l` 同时在 $\mathcal{M}$ 与 $(V_\kappa, \in)$ 中读回双输出证书
记 $(\bar{\Gamma}^\pm, \tilde{Y}^\pm, \tilde{U}^\pm, \bar{\mathcal{W}}_\pm, \bar{Q}_\pm, \bar{W}, \bar{\rho}_{\mathrm{rk}}, \bar{\alpha}_{\mathrm{rk}}) \in \bar{M}_0 \subseteq V_\kappa$ 为 $\pi$ 下的原像。
1. **统一非空字母表与双向投影一步到位**：纯 `IsDelta0` 证书 `Ub_dense0_d` 沿初等嵌入 $\pi : (\bar{M}_0, \in) \to (U, \in)$ 拉回至传递集 $\bar{M}_0$，再由 `IsDelta0` 向上绝对性直接在 $\mathcal{M}$ 与传递集 $(V_\kappa, \in) \models \mathrm{ZFC}$（`rt_model_delta_l`）中同时成立！取 $e_0 \in \Omega$，令统一非空字母表 $\bar{\Gamma} := \bar{\Gamma}^+ \cup (\bar{\Gamma}^- \cup \{e_0\}) \in V_\kappa$，$\tilde{Y} := \Omega \times \bar{\Gamma} \in V_\kappa$，由 `ZF.fseq_space_exists_l` 在 $\mathcal{M}$ 中生成 $\tilde{F} := \tilde{Y}^{<\Omega} \in V_\kappa$（由 $V_\kappa$ 传递自动也是 $(V_\kappa, \in)$ 内的真序列空间！）。
2. **`Branch0_d` 正存在向上保持直接给出 $p[\tilde{U}^+]^{\mathcal{M}} = A$ 与 $p[\tilde{U}^-]^{\mathcal{M}} = B \setminus A$**：
   - 对任意 $x \in A$（或 $x \in B \setminus A$），`Ub_dense0_d` 已在 $\bar{Q}_{\mathrm{pos}} \subseteq \bar{M}_0$（或 $\bar{Q}_{\mathrm{neg}}$）中给出满足 `Branch0_d(Ω, Ỹ±, Ũ±, x, q)` 的真实无穷分支 $q \in \bar{M}_0 \subseteq \mathcal{M}$，即 $A \subseteq p[\tilde{U}^+]^{\mathcal{M}}$ 且 $B \setminus A \subseteq p[\tilde{U}^-]^{\mathcal{M}}$；
   - 而 `Ub_disjoint_rk0_d` 在 $\mathcal{M}$ 中已保证 $p[\tilde{U}^+]^{\mathcal{M}} \cap p[\tilde{U}^-]^{\mathcal{M}} = \emptyset$，两相对比**无需再写任何 $\pi \circ q$ 复合**即一步锁死 $p[\tilde{U}^+]^{\mathcal{M}} = A$ 且 $p[\tilde{U}^-]^{\mathcal{M}} = B \setminus A$！
3. **纯 `ZF` 反向力迫桥双输出 `Ub_poset_trees_d ∧ Ub_tree_pair_d`**：因 $\bar{\mathcal{W}}_\pm \subseteq \mathcal{P}((\Omega \times \tilde{Y}) \times Q_0) \in V_\kappa$，正存在单调性使稠密覆盖条件对统一真幂集在 $\mathcal{M}$ 与 $(V_\kappa, \in)$ 中双双成立；在两模型中分别调用**仅需纯 `ZF`（`forces_of_generics_l`，在 $p_0^\perp$ 上填常值 $e_0$ 零 `AC` 构造全局 `Nice_real0_d`！）的反向桥 `ub_dense0_to_force_cover_l`**，`ub_tree_compress_l` 一步同时输出背景 $\mathcal{M}$ 的 `Ub_poset_trees_d` 与秩层模型 $(V_\kappa, \in)$ 内部的 `Ub_tree_pair_d`！$\square$

---

## 3. 对称坍缩中的重解释谓词名 $\dot{A}^*$、齐性固定与无新实数定理

现在进入任意一阶模型 $N \models \mathrm{ZF}$ 中的对称有限支撑坍缩乘积 $(P, R)$（`Fp_product_d hN ω A₀ P R`）及规范对称实数并名 $r = \dot{\mathbb{R}}^*$（`Rp_name_d hN ω A₀ P r`，[`ProductRealCollapse.lean`](../YesMetaZFC/Model/Forcing/Collapse/ProductRealCollapse.lean)）。设 $(\bar{Y}, \bar{F}, U^+) \in N$ 为正树数据，$o = \emptyset \in P$ 为空顶条件。

### 3.1 对称谓词名 $\dot{A}^*$（`Ap_name_d`）的构造与全自同构字面不变性

收集 $r$ 的子名字域 $K_r := \{\sigma \mid \exists q,\; \langle \sigma, q \rangle \in r\}$（已证 $\forall \sigma \in K_r,\; \mathrm{Name\_d}\ N\ P\ \sigma$），取以空顶条件 $o = \emptyset$ 为基的五个规范检查名 $\vec{c} = (\check{\omega}_o, \check{\omega}_o, \check{\bar{Y}}_o, \check{\bar{F}}_o, \check{U}^+_o)$，由 `name_comp_l` 一次性定义集合名字 $\dot{A}^* \in N$：
$$\dot{A}^* := \Bigl\{\langle \sigma, p \rangle \in K_r \times P \;\Big|\; \mathrm{Forces\_d}\bigl(N, P, R, P,\; \sigma \in r \land \texttt{tp\_projection\_m}(\check{\omega}_o, \check{\omega}_o, \check{\bar{Y}}_o, \check{\bar{F}}_o, \check{U}^+_o, \sigma),\; p\bigr)\Bigr\}.$$

**定理 3.1（$\dot{A}^*$ 的精确解释与保长自同构字面不动性）**
1. **商扩张精确解释（`Ap_name_d.value_l`）**：对任意 $N$-泛型滤子 $G \subseteq P$，记 $E = N[G]$、地面嵌入 $k : N \to E$、$Z = \mathrm{val}_G(r)$ 及 $A^* = \mathrm{val}_G(\dot{A}^*)$，则：
   $$\forall y \in E,\quad y \in A^* \;\Longleftrightarrow\; y \in Z \;\land\; \mathrm{Tp\_projection\_d}^E\bigl(k(\omega), k(\omega), k(\bar{Y}), k(\bar{F}), k(U^+), y\bigr).$$
2. **全乘积保长自同构字面不动性（`Ap_name_d.aut_fixed_l`）**：对 $(P, R)$ 的**任意**保长度自同构 $F$（`Fp_aut_d I P R F`，含一切冻结有限前缀的尾交换自同构 `Fp_tail_d`），**$\dot{A}^*$ 在名字映射下被字面逐元素固定**：
   $$\mathrm{Nmap\_d}\ N\ F\ \dot{A}^*\ \dot{A}^* !$$

**证明**：
(1) 由 `qval_mem_l` 与闭公式力迫真值定理 `forcing_closed_truth_l` 直接读出（若 $y \in Z$，则存在 $\sigma \in K_r$ 与 $q_1 \in G$ 使 $\langle \sigma, q_1 \rangle \in r$ 且 $\mathrm{val}_G(\sigma) = y$；若 $E \models \mathrm{Tp\_projection\_d}(\dots, y)$，存在 $q_2 \in G$ 力迫投影公式，取公共加强 $p \in G$，$p \le q_1, q_2$ 即得 $\langle \sigma, p \rangle \in \dot{A}^*$）。
(2) 设 `Fp_aut_d I P R F`。由 [`ProductTopTruth.lean`](../YesMetaZFC/Model/Forcing/Collapse/ProductTopTruth.lean#L862) 的 `Fp_aut_d.empty_fixed_l`，保长自同构固定空顶条件 $F(o) = o$；由 [`RealSetName.lean`](../YesMetaZFC/Model/Forcing/Automorphism/RealSetName.lean#L246) 的 `aut_check_fixed_l`，以被固定条件 $o$ 为基的五个检查名 $\vec{c}$ 全部满足 `Nmap_d N F c_i c_i`！同时由 `Rp_name_d.aut_fixed_l`，`Nmap_d N F r r`（从而 $\sigma \in K_r \iff F_*(\sigma) \in K_r$）。再由闭公式力迫的自同构不变性 `aut_forces_closed_l`：
$$p \Vdash_P \bigl(\sigma \in r \land \texttt{tp\_projection\_m}(\vec{c}, \sigma)\bigr) \;\Longleftrightarrow\; F(p) \Vdash_P \bigl(F_*(\sigma) \in r \land \texttt{tp\_projection\_m}(\vec{c}, F_*(\sigma))\bigr).$$
因 $F$ 与 $F_*$ 均为双射，外延性直接给出 $F_*(\dot{A}^*) = \dot{A}^*$，即 `Nmap_d N F ȧ_star ȧ_star`！$\square$

### 3.2 `Fp_sym_name_d` 抽象与 $L(A^*, \mathbb{R}^*)$ 的无新实数及顶条件最小码定理

在 [`ProductTopTruth.lean`](../YesMetaZFC/Model/Forcing/Collapse/ProductTopTruth.lean#L741-L750) 中，现有私有打包引理 `rp_params_names_l` 原本写为 `params : ∀ i, ρ.bound i = r ∨ Name_d M C (ρ.bound i)`。我们引入一个 **2 行抽象谓词**：
```lean
def Fp_sym_name_d (I : kpair_convention_l.Interpretation M) (P R t : M.Domain) : Prop :=
  Name_d M P t ∧ ∀ F, Fp_aut_d I P R F → Nmap_d M F t t
```
并将 `rp_params_names_l` 与 `top_force_l` 中的 `ρ.bound i = r` 原地替换为 `Fp_sym_name_d I P R (ρ.bound i)`！
- 由 `Rp_name_d.aut_fixed_l` 与定理 3.1(2)，**$r = \dot{\mathbb{R}}^*$ 与 $\dot{A}^*$ 双双满足 `Fp_sym_name_d`**！
- 于是 [`ProductTopTruth.lean`](../YesMetaZFC/Model/Forcing/Collapse/ProductTopTruth.lean) 与 [`ProductQueryTop.lean`](../YesMetaZFC/Model/Forcing/Collapse/ProductQueryTop.lean) 中的全部 10 条齐性约减定理（`tail_forces_l`、`tail_reduce_l`、`prefix_truth_l`、`top_force_l`、`top_decides_l`、`top_truth_l`、`prefix_decides_l`、`prefix_global_l`、`prefix_subset_l`、`prefix_real_l`）**一行证明不改**，立即允许公式环境中同时出现**任意多个对称名（特别是 $\dot{A}^*$ 与 $r$）**加上有限阶段 $C_n$ 的名字或地面检查名！

**定理 3.2（对称派生内模型 $L(A^*, \mathbb{R}^*)$ 无新实数定理 `lar_no_new_reals_l`）**
在任意对称坍缩泛型扩张 $E = N[G]$ 中，设 $Z = \mathrm{val}_G(r)$，且 $\alpha_{\mathrm{nm}} \in N$ 是满足 `Fp_sym_name_d` 及 $A^* := \mathrm{val}_G(\alpha_{\mathrm{nm}}) \subseteq Z$ 的**任意对称名字**（甚至无需在此处使用互补树性质！），令种子 $S_1 = \mathrm{TC}(\{A^*, Z\}) = \mathrm{TC}(\{Z\}) \cup \{A^*\}$。则：
$$\forall x \in E,\quad \mathrm{La\_d}\ S_1\ x \;\Longrightarrow\; \bigl(\mathrm{Fn0\_d}(k(\omega), k(\omega), x) \iff x \in Z\bigr).$$

**证明**（注意此处绝不假定 $A^* \in \mathrm{OD}^E(Z)$！）：
1. 设 $x \in L(S_1)$ 且 $x : k(\omega) \to k(\omega)$ 是 $E$ 中的实数。
2. 调用 [第 IV 卷](LAR_AD_RELATIVE.md) 的升级版 `dr_lar_parameters_l`（基于统一遗传参数集 $P'(S_1) = Z \cup \{A^*\} \subseteq \mathrm{HOD}^E(P')$ 与有限 $\omega$-子集的 `Od_d` 吸收引理 `od_finite_omega_subset_l`）：在 $E$ 中存在内部有限长度 $m \in k(\omega)$、**纯实数有限序列 $s : m \to Z$**、有序对 $p = \langle S_1, s \rangle$ 及序数 $q_E \in \mathrm{Ord}^E$，使得 `Ob_eval_d I q_E ⟨S_1, s⟩ x`！
3. 由力迫不添新序数（`check_map_ordinals_l`），存在地面序数 $\alpha \in \mathrm{Ord}^N$ 使 $q_E = k(\alpha)$。
4. 因 $s : m \to Z$ 是**纯实数序列**，直接调用**一行不改**的 `Rp_name_d.sequence_prefix_l`（[`ProductQueryTop.lean`](../YesMetaZFC/Model/Forcing/Collapse/ProductQueryTop.lean#L214-L243)）：存在有限前缀阶段 $n \in \omega$（前缀偏序 $C_n$）及前缀名字 $\tau \in \mathrm{Name}(C_n)$ 使 $\mathrm{val}_G(\tau) = s$！
5. 在 $E$ 中定义 $4$ 参数关系 $\Phi_{\mathrm{eval}}(A^*, Z, s, k(\alpha), y) :\equiv \exists S' \, p',\; \mathrm{Lar\_tc\_d}(A^*, Z, S') \land \mathrm{KPair\_d}(p', S', s) \land \mathrm{Ob\_eval\_d}(k(\alpha), p', y)$。由 `Lar_tc_d`、有序对及 `Ob_eval_d` 的唯一性，$\Phi_{\mathrm{eval}}(A^*, Z, s, k(\alpha), y) \iff y = x$！
6. 将环境 $\rho = [\alpha_{\mathrm{nm}}, r, \tau, \check{\alpha}_{b_n}]$ 喂入已支持 `Fp_sym_name_d` 的 `prefix_real_l`（其中前两槽 $\alpha_{\mathrm{nm}}, r$ 均为 `Fp_sym_name_d`，后两槽 $\tau, \check{\alpha}_{b_n}$ 均为 `Name_d N C_n`！），尾齐性立即将实数 $x \subseteq k(\omega) \times k(\omega)$ 回收至前缀扩张 $N[G \upharpoonright n]$，故 $x \in Z$！$\square$

**推论 3.3（`Nkpair_d` 有序对对称名 $\sigma_{AB}$ 与 0 槽位平移空顶条件最小坏码力迫 `Rp_lar_pair_d.lar_minimum_top_l`）**：
由 [`PairConstruction.lean:167-280`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Names/PairConstruction.lean#L167-L280) 的规范有序对名字 `Nkpair_d N P ȧ_star r σ_AB`，三次应用 `npair_entry_l` + `nmap_unique_l`（18 行，`aut_nkpair_fixed_l`）即证 **`Fp_sym_name_d I P R σ_AB`**，且在任意泛型扩张 $E = N[G]$ 中由 `nkpair_val_l` 精确求值为有序对 $K = \langle A^*, Z \rangle$！
由此若 $a_0 \in 2^\omega \cap N$ 是地面二值实数，且在 $E = N[G]$ 中 `Dm_lar_pair_min_d hE φ K (k a₀) c` 成立（其中 $\varphi : \mathrm{Formula}\ 1\ 4$ 保持 `lr_payoff_m` 原签名不变，`dm_lar_pair_min_m φ : Formula 1 3` 拆解 $K = \langle A^*, Z \rangle$ 保持与原 `dm_min_m` 完全相同的 **3 槽签名**！），则存在地面序数 $q_0 \in \mathrm{Ord}^N$ 使 $k(q_0) = c$，且由 `top_truth_l` 直接得出**空顶条件 $o = \emptyset$ 力迫该 3 槽最小性（0 槽位增加！）**：
$$o \Vdash_P \texttt{dm\_lar\_pair\_min\_m}(\varphi)\bigl[\sigma_{AB},\; \check{a}_{0,o},\; \check{q}_{0,o}\bigr] !$$

---

## 4. 非标准 $\Omega$ 防伪分支搬运、Lemma 8.5 升级与尾迭代收口

### 4.1 统一防伪重解释对齐引理（同时服务会合点 1 与会合点 2）

在整条吸收与尾迭代管线中，共有两处需要将对称扩张 $E = L_{\mathrm{lim}}[H]$ 中的重解释谓词 $A^*_E = \mathrm{val}_H(\dot{A}^*)$ 与目标模型中的真实谓词截口对齐：
- **会合点 1（查询树声音性 / `ab_lar_lemma85_l`）**：在 [`QueryHull.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/QueryHull.lean) 中，吸收直接极限 $L_{\mathrm{lim}} = X_\infty$ 的返回初等嵌入 $\sigma_{\mathrm{ret}} : X_\infty \to Y_0$ 与测试壳限制映射 $\pi_{\mathrm{test}} \upharpoonright Y_0 : Y_0 \to Y$（其中 $Y = V_\kappa$ 或 $V_\theta$ 为运行通用双树引擎 `qs_signed_trees_l`——主定理特化为 `qs_no_minimum_l`——的背景真秩层）由 `test.restrict_l` + `it_comp_elementary_l` 复合为直达真地面的内部初等嵌入 $\hat{\eta} : X_\infty \to Y$，满足 $\hat{\eta}(U_1^\pm) = \tilde{U}^\pm$；商坍缩嵌入 $e_{\mathrm{bg}} : E \hookrightarrow \mathcal{M}$ 满足 $e_{\mathrm{bg}}(Z) = \mathbb{R} \cap P_{\mathrm{test}}$，对齐 $e_{\mathrm{bg}}(A^*_\infty) = A \cap (\mathbb{R} \cap P_{\mathrm{test}}) = A_P$ 后喂入 [`Realization.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/Realization.lean) 的单行上传定理 `Ab_limit_d.lar_row_upload_l`；
- **会合点 2（正规测度尾迭代末模型 / `nm_payoff_close_l`）**：在 [`MeasuredPayoffClose.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredPayoffClose.lean#L136-L217) 中，尾迭代末模型 $N_2$ 包含 $N_\infty$ 且 $f_2 \upharpoonright N_\infty = \mathrm{id}$，返回初等嵌入 $\eta_{\mathrm{ret}} : N_\infty \to V_\kappa$ 将 $(U_\infty^+, U_\infty^-) \in N_\infty \subseteq N_2$ 映为真互补树 $(\tilde{U}^+, \tilde{U}^-) \in V_\kappa$，商坍缩嵌入 $f_{\mathrm{bg}} : N_2[H_0] \hookrightarrow \mathcal{M}$ 满足 $f_{\mathrm{bg}}(B_2) = \mathbb{R} \cap P_0$。

两处会合点由**同一条纯内部 ZFC 引理**一次性闭合：

> **引理 4.1（非标准 $\Omega$ 下的分支复合防伪对齐引理 `ap_background_image_l`）**
> 设在 $\mathcal{M} \models \mathrm{ZF}$ 内：
> - $L_1, L_2, N_{\mathrm{tar}}$ 是 $\mathcal{M}$ 内部的传递 $\mathrm{ZF}$ 集合模型（`Smem_d`），含同一内部自然数集 $\Omega$；
> - $\iota_{12} : L_1 \prec L_2$ 是逐点固定 $L_1$ 的初等包含（会合点 1 取 $L_1 = L_2 = X_\infty, \iota_{12} = \mathrm{id}$；会合点 2 取 $L_1 = N_\infty, L_2 = N_2, \iota_{12} = f_2$），且 $\eta : L_1 \to N_{\mathrm{tar}}$ 是**模型内部的集合初等映射**（`Smap_d`）；
> - $(P_1, R_1) \in L_1$ 在 $\iota_{12}$ 下固定为 $(P_2, R_2) = (P_1, R_1)$，$(U_1^+, U_1^-) \in L_1$（在 $\bar{Y}_1 = \Omega \times \bar{\Gamma}_1$, $\bar{F}_1$ 上）在 $L_1$（从而沿 $\iota_{12}$ 在 $L_2$）内力迫 `td_cover0_m`（覆盖 $P_2$-扩张的全部实数），且 $\eta(U_1^\pm) = \tilde{U}_{\mathrm{tar}}^\pm \in N_{\mathrm{tar}}$ 在背景模型 $\mathcal{M}$ 中满足：
>   $$\forall x \in B_{\mathrm{tar}},\quad \bigl(x \in p[\tilde{U}_{\mathrm{tar}}^+]^{\mathcal{M}} \implies x \in A_{\mathrm{tar}}\bigr) \;\land\; \bigl(x \in p[\tilde{U}_{\mathrm{tar}}^-]^{\mathcal{M}} \implies x \notin A_{\mathrm{tar}}\bigr);$$
> - $H$ 是 $L_2$-泛型滤子，商扩张 $E = L_2[H]$ 经 `bg_extension_l` 坍缩为单射成员满嵌入 $f_{\mathrm{bg}} : E \to \mathcal{M}$（对地面元 $a \in L_2$ 满足 $f_{\mathrm{bg}}(k(a)) = a$），满足 $f_{\mathrm{bg}}(Z) = B \subseteq B_{\mathrm{tar}}$（其中 $Z = \mathrm{val}_H(r)$），且 $A^*_E = \mathrm{val}_H(\dot{A}^*)$。
>
> 则在 $\mathcal{M}$ 中字面成立：
> $$f_{\mathrm{bg}}(A^*_E) \;=\; A_{\mathrm{tar}} \cap B !$$

**证明（全程零外部 `Nat` 归纳）**：
因 $A^*_E \subseteq Z$ 且 $f_{\mathrm{bg}}$ 单射成员满，$f_{\mathrm{bg}}(A^*_E) \subseteq f_{\mathrm{bg}}(Z) = B$。任取 $x \in B$，存在唯一 $y \in Z$ 使 $f_{\mathrm{bg}}(y) = x$。
1. **若 $y \in A^*_E$，证 $x \in A_{\mathrm{tar}}$**：
   - 由定理 3.1(1)，$E \models \mathrm{Tp\_projection\_d}(k(\Omega), k(\Omega), k(\bar{Y}_1), k(\bar{F}_1), k(U_1^+), y)$。
   - 调用 [`TreeProjectionTransfer.lean:478`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Cardinals/TreeProjectionTransfer.lean#L478-L489) 的正向引理 **`Tp_projection_d.image_l`**（沿单射成员满映射 $f_{\mathrm{bg}} : E \to \mathcal{M}$，仅需纯 `ZF`、**零 `Dc_d` 前提**！）：在 $\mathcal{M}$ 中直接获得无穷分支 $q : \Omega \to \bar{Y}_1$，满足 `Branch_d F̄₁ U₁⁺ q` 且左投影为 $f_{\mathrm{bg}}(y) = x$！
   - 令 $\hat{\eta} : L_1 \to V_\kappa$ 为直达真地面 $V_\kappa$ 的内部集合初等映射（会合点 2 中即 $\hat{\eta} = \eta_{\mathrm{ret}}$；会合点 1 中即在 `QueryHull.lean` 内由 `test.restrict_l` + `it_comp_elementary_l` 构造的 $\hat{\eta} = (\pi_{\mathrm{test}} \upharpoonright Y_0) \circ \sigma_{\mathrm{ret}}$，满足 $\hat{\eta}(U_1^\pm) = \tilde{U}^\pm$！）。
   - 由 `ZF.fseq_compose_l` / `ZF.exists_compositionFunction` 在 $\mathcal{M}$ 内取集合函数复合 $q' := \hat{\eta} \circ q : \Omega \to \tilde{Y}$。因 $\hat{\eta}$ 保有序对且在 $\Omega$ 上逐点恒等（`natural_l`），$q'$ 左投影为 $x$。
   - 对**任意**（含非标准）有限前缀 $s' \in \tilde{F}$ 使 $s' \subseteq q'$（定义域 $m \in \Omega$）：截断 $s := q \upharpoonright m : m \to \bar{Y}_1$ 由 `sc_finite_function_l`（内部 $\Omega$-归纳）属于 $L_1$，故 $s \in \bar{F}_1$ 且 $s \in U_1^+$；函数像外延性给出 $\hat{\eta}(s) = s' \in \hat{\eta}(U_1^+) = \tilde{U}^+$！
   - 故 $q'$ 是真地面树 $\tilde{U}^+$ 的无穷分支，即 $x \in p[\tilde{U}^+]^{\mathcal{M}} = A$，结合 $x \in B$ 得 $x \in A \cap B = A_{\mathrm{tar}} \cap B$！
2. **若 $y \notin A^*_E$，证 $x \notin A_{\mathrm{tar}}$**：
   - 因 $(U_1^+, U_1^-)$ 在 $L_2$ 内力迫 `td_cover0_m`（由定理 2.1 在 $(V_\kappa, \in)$ 内成立并沿初等嵌入下传至 $L_1, L_2$！），在泛型扩张 $E = L_2[H]$ 中成立 $p[k(U_1^+)]^E \cup p[k(U_1^-)]^E = (\Omega^\Omega)^E \supseteq Z$。
   - 因 $y \in Z \setminus A^*_E$，必有 $y \in p[k(U_1^-)]^E$；对负树 $U_1^-$ 重复第 1 步的 **`Tp_projection_d.image_l`** 与复合 $q' = \hat{\eta} \circ q$，推出 $x \in p[\tilde{U}^-]^{\mathcal{M}} = \mathbb{R} \setminus A$，故 $x \notin A_{\mathrm{tar}}$！$\square$

### 4.2 零改动穿越 1091 行 `TestRun.lean`：接缝解剖与带泛 Baire 谓词的 Lemma 8.5

逐行审计 [`Links.lean:831-839`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/Links.lean#L831-L839)、[`TestRun.lean:974-988`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/TestRun.lean#L974-L988)、[`Realization.lean:888-1027`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/Realization.lean#L888-L1027) 与 [`QueryHull.lean:31-195`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/QueryHull.lean#L31-L195)：

1. **`Links.lean:835` 中 `ab_test_queries_l` 第 3 槽位的 1 行原位替换（`TestRun.lean` 保持 0 行改动）**：
   - `ab_test_run_l` 硬编码了 5 项列表 `ab_test_queries_l φ hc`，且强制 `φ : Formula 1 n` 的元数与纯实数参数列 `x : Fin n → M.Domain` 同为 `n`（`CounterLimit.lean:68` 与 `MeasuredStart.lean:83` 传 `n = 0, φ = lr_ad_m`）。索引 `0, 1, 2, 4` 被 `TestRun.lean` 读取，**索引 `3`（`Links.lean:835`）在全仓库的唯一消费者是 `QueryHull.lean:44`**！
   - 注意 `Dr_lar_truth_d A B ψ₀ x` 中 `x = ![a₀, x_q] : Fin 2 → M.Domain`（无需任何二值重编码 `code(x)`！）对任意闭见证公式 `ψ₀ : Formula 1 4`（主定理特化为 `jp_lar_signed_m φ sign`，超投射与 $\mathbf{\Delta}^2_1(A)$ 点类闭合实例分别取 `θ_trace s` 与正负见证矩阵）元数 $n = a + 2 = 4$ **恰与 `dr_lar_m` 的总自由参数数 $1(A) + 1(B) + 2(\vec{x}) = 4$ 完全相等**！因此在 `TruthSyntax.lean` 定义总包装 `dr_lar_query_m {n : Nat} (ψ : Formula 1 n) : Formula 1 n`（当 `n = a + 2` 时定义上等于 `dr_lar_m ψ (.bound 0) (.bound 1) (fun i => .bound i.succ.succ)`，当 `n < 2` 时为 `.truth`），在 [`Links.lean:835`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/Links.lean#L835) **1 行原位替换索引 `3`** 为 `⟨n, Relative.dr_lar_query_m φ, Relative.dr_lar_query_closed_l φ hc⟩`。
   - **生死核验（为什么 `x_pad := ![x_id, x_id, a₀, x_q]` 绝不污染第 3 号公式）**：`TestRun.lean` 全文件仅读取索引 `0, 1, 2, 4`，从不读取索引 `3`（`x_pad` 仅用于保证 `a₀, x_q ∈ P_test` 且被 `test.real_fixed_l` 固定）；而 [`ReflectedSeed.lean:68-72`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/SetTheory/Reflection/ReflectedSeed.lean#L68-L72) 的 `Rf_hull_d.formula_l` 对任意环境对 `(ρ : Env P_test 4, η : Env M 4)` 全称多态，在 `QueryHull.lean` 中直接喂入 `[A_P, B, y 0 (a₀), y 1 (x_q)]` $\leftrightarrow$ `[A, C, a₀, x_q]`，**`TestRun.lean`（1091 行）、`Target.lean`、`Limit.lean` 严格 0 行改动**！
2. **`Realization.lean` 与 `Rf_hull_d` 解耦 + `QueryHull.lean` 仅传单参数 `l := 1, z := fun _ => A`**：
   - `Realization.lean` 不导入 `ReflectedRankReals.lean`；保持 `Ab_common_d` 与 `Ab_run_d.finish_l` 为纯极限与实数吸收层（使 26 元组 `Rt_tuple_d`、`MeasuredRealLimit.lean:150`、`CounterLimit.lean:143` 零新增参数），将 `Ab_jensen_d` 原位升级为接受抽象参数 `(A_P : N_target.Domain)` 与 `(hA : e A*_∞ = A_P.val)` 的单行上传定理 `Ab_limit_d.lar_row_upload_l`（内部零改动复用 `Relative.ja_common_layer_l`）。
   - 在 `QueryHull.lean`（加一行 `import YesMetaZFC.Model.SetTheory.Reflection.ReflectedRankReals`，并在 `ab_lar_lemma85_l` 签名显式加入 `(hAY : M.mem A Y)`，当 $Y = V_\kappa$ 时由 `v_subset_mem_l` 自动成立！）中，向 `ab_test_run_l` 仅传入 **`l := 1, z := fun _ => A`**（单个参数！）：
     - 由 `test.params (Fin.natAdd 5 0)` 取出 $A_P \in P_{\mathrm{test}}$（$\pi(A_P) = A$），由 `hAY` 及 `test.map.member_l` 一行得 **`M.mem A_P Y₀.val`**，由 `test.real_fixed_l` 得 $A_P = A \cap (\mathbb{R} \cap P_{\mathrm{test}})$；
     - 对后继保存帧 $i = m + 1$ 运行 `Rf_hull_d.restrict_l`（[`ReflectedRankReals.lean:291`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/SetTheory/Reflection/ReflectedRankReals.lean#L291)）+ `it_comp_elementary_l`（12 行，与 `CounterLimit.lean:152-167` 完全同构且不依赖 `i = 0`）恢复 $\hat{\eta} = \chi \circ \sigma_{\mathrm{ret}} : X_\infty \to Y$ 及交换三角形 `It_comp_d q η̂ j₀`；
     - 调用引理 4.1 立得 `e_bg A*_∞ = A_P`，喂入 `lar_row_upload_l` + `test.formula_l` 直达背景 $L(A, \mathbb{R})$！

**定理 4.2（带泛 Baire 谓词的 $\Sigma_1(\mathbb{R}, A)$ 向上正确性 `ab_lar_lemma85_l`）**
在含 `(hAY : M.mem A Y)` 的源返回框架下，若可数扩张 $E_0 = N_0[G_0]$ 中实数元组 $\vec{y} \in Z_0^n$（背景图为 $\vec{x} \in \mathbb{R}^n$）满足 `Dr_lar_truth_d A*_0 Z_0 φ y`，则在真实背景内模型 $L(A, \mathbb{R})$ 中成立 `Sr_lar_truth_d A ℝ φ x`！$\square$

### 4.3 9 槽 0 平移排除句 `nm_payoff_safe_m : Formula 1 9` 与正规测度尾迭代最终闭合

最后核对主定理收口模块 [`MeasuredStart.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredStart.lean)、[`MeasuredPayoffClose.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredPayoffClose.lean) 与 [`MeasuredCounterPayoff.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredCounterPayoff.lean)：

1. **根壳装载（`MeasuredStart.lean`）**：
   先对右移乘积偏序 $P_{\mathrm{prod}} = \prod_{i \in \Omega} \mathrm{Col}(\Omega, \delta_{i+1}) \in V_\kappa$ 调用**定理 2.1（树秩压缩引理）**，取得统一辅助字母表下的 `Ub_poset_trees_d` 元组 $(\bar{\Gamma}, \tilde{Y}, \tilde{F}, \tilde{U}^+, \tilde{U}^-) \in V_\kappa$。将这 5 项追加进 `nm_root_l` 的多态参数列表 `z : Fin 11 → M.Domain`（原 `Fin 6` 加 5 项），并将 $A \in V_\kappa$ 追加进测试壳 `ab_test_l` 的参数列表（`Fin 27`），得到测试壳反例原像 $y_A = A \cap (\mathbb{R} \cap P_0) \in P_0$（种子 $y_1 = \mathrm{TC}(\{y_A, y_2\})$）与根壳原像 $(\bar{\Gamma}_0, \bar{Y}_0, \bar{F}_0, U_0^+, U_0^-) \in X_0$（满足 $j(U_0^\pm) = \tilde{U}^\pm$）。
2. **9 槽 0 平移排除句 `nm_payoff_safe_m : Formula 1 9` 的双向穿梭（`MeasuredCounterPayoff.lean`）**：
   - 在吸收直接极限 $N_\infty$ 中，令 $(\bar{\Gamma}_\infty, \bar{Y}_\infty, \bar{F}_\infty, U_\infty^+, U_\infty^-) := e_0(\bar{\Gamma}_0, \bar{Y}_0, \bar{F}_0, U_0^+, U_0^-) \in N_\infty$，由对称实数名 $r_0$ 与 $U_\infty^+$ 构造 `Ap_name_d` 名字 $\dot{A}^*_0 \in N_\infty$，再由 `Nkpair_d` 配成有序对对称名 $\sigma_0 = \mathrm{Nkpair}(e_0(Q), \dot{A}^*_0, r_0) \in N_\infty$，装入**原封不动的 9 槽环境**（`nm_payoff_slot_l : Fin 12 → Fin 12` 0 下标改动！）：
     $$\rho := \bigl[e_0(w),\; e_0(A_1),\; e_0(Q),\; e_0(G),\; e_0(\mu),\; \sigma_0,\; e_0(p),\; e_0(o_1),\; e_0(\xi)\bigr] : \mathrm{Env}\ N_\infty\ 9.$$
   - 由**零改动** `MeasuredRealLimit.lean` 输出的返回交换关系 `comm : It_comp_d e₀ e j`，在 $V_\kappa$ 中有 $e(e_0(Q)) = P_{\mathrm{prod}}$、$e(U_\infty^\pm) = \tilde{U}^\pm$；且因 `Ub_tree_pair_d`（`ub_tree_pair_m`，不含 $A$！）、`Ap_name_d`（`ap_name_m`）、`Rp_name_d`（`rp_name_m`）与 `Nkpair_d`（`nkpair_m`）全部是一阶闭公式，沿初等嵌入 $e : N_\infty \prec V_\kappa$ 与 $f_2 : N_\infty \prec N_2$ **一行 `transferₛ`** 即可双向搬运（再调 `Rp_lar_pair_d.of_ap_name_l` 即在 $N_2$ 内同时给出 `Rp_lar_pair_d` 与 `Fp_sym_name_d`，无需为自同构另写任何一阶公式！）。
   - 在 $V_\kappa$ 上调用 [第 II 卷](LAR_AD_TYPE_GAME.md) 的 `qs_no_minimum_l`（喂入真秩层 `Ap_lar_source_d`），证出 $V_\kappa \models \texttt{nm\_payoff\_safe\_m}[e(\rho)]$，沿 $e$ 与尾迭代嵌入 $f_2 : N_\infty \prec N_2$ 一步搬运得 $N_2 \models \texttt{nm\_payoff\_safe\_m}[f_2(\rho)]$（其中 $f_2(\sigma_0) = \sigma_0, f_2(\dot{A}^*_0) = \dot{A}^*_0, f_2(U_\infty^\pm) = U_\infty^\pm$）！
3. **末模型 $N_2[H_0]$ 种子识别与反例拉回闭合（`nm_payoff_close_l`）**：
   - 在 $E_2 = N_2[H_0]$ 中，由引理 4.1（取 $L_1 = N_\infty, L_2 = N_2, \eta = e : N_\infty \to V_\kappa$），商坍缩映射 $f_{\mathrm{bg}} : E_2 \to \mathcal{M}$ 满足：
     $$f_{\mathrm{bg}}(B_2) = \mathbb{R} \cap P_0 = y_2, \qquad f_{\mathrm{bg}}(A^*_2) = A \cap (\mathbb{R} \cap P_0) = y_A, \qquad f_{\mathrm{bg}}\bigl(\mathrm{TC}(\{A^*_2, B_2\})\bigr) = \mathrm{TC}(\{y_A, y_2\}) = y_1 !$$
   - 由 $\gamma = \mathrm{Ord} \cap P_0 < \ell \subseteq N_2$，测试壳反例收益的层号 $\alpha \in P_0$ 与序数参数 $q \in P_0$ 均在 $D_2 = L(A^*_2, B_2)$ 中有原像，由**零改动**的 [`PayoffImage.lean`](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffImage.lean#L39) `jp_pull_l` 拉回为 $D_2$ 中参数 $a_0$ 下的某个收益集 $A'_{\mathrm{payoff}}$；
   - 而 $N_2 \models \texttt{nm\_payoff\_safe\_m}[f_2(\rho)]$ 结合推论 3.3（`Rp_lar_pair_d.lar_minimum_top_l`）保证 $D_2$ 中参数 $a_0$ 下的**每个**收益集均决定，再经 `det_canonical_image_l` 传回测试壳 $P_0$，与测试壳中的非决定性反例直接矛盾！$\square$

### 4.4 无上方可测基数路线（$\omega + 2$ 个 Woodin + $1$ 个强不可达 $\theta$）的同步闭合

在仓库另一条**无需任何可测基数**的路线（[`WoodinInitial.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean)、[`BoundedLimit.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/BoundedLimit.lean)、[`CounterLimit.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/CounterLimit.lean)、[`HeightPreserve.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/HeightPreserve.lean)、[`CounterHeight.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/CounterHeight.lean)、[`CounterPayoff.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/CounterPayoff.lean)）中：
- 对接 [`WoodinInitial.lean:416`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean#L416) 的 `wd_initial_rank_l`（**0 行需改**），仅消费查询树小 Woodin $\alpha$、递增序列 $A_{\mathrm{seq}} : \Omega \to \mu$、$\mu$ 上方 **1 个备用 Woodin 基数 $\delta > \mu$** 以及上方 **1 个强不可达基数 $\theta > \delta$**（共 $\omega + 2$ 个 Woodin + $1$ 个强不可达，零可测基数！）。
- 因备用 Woodin 基数 $\delta > \mu$ **自身强不可达**且 $P_{\mathrm{prod}} \in V_\delta$，对强不可达基数 $\delta$ 调用一次**定理 2.1（`ub_tree_compress_l`）**将任意高秩 $P_{\mathrm{prod}}$-互补树压入 $(\bar{\Gamma}, \tilde{Y}, \tilde{F}, \tilde{U}^+, \tilde{U}^-) \in V_\delta \subseteq V_\theta$（注：`BoundedLimit.lean` 无备用 $\delta$，直接对强不可达 $\theta$ 调 `ub_tree_compress_l` 压入 $V_\theta$！）。
- **空树秩界防呆、6 行无检查池秩闭包与 `OldProduct.lean` 0 行改动**：若 $A = \emptyset$ 使 $U_1^+ = \emptyset$，仅冻结 $U_1^\pm$ 无法保证字母表 $\bar{Y}_1, \bar{F}_1$ 位于临界点下方！因 [`OldProduct.lean:87`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/OldProduct.lean#L87) 的 `old_product_l` 已输出整个低秩层 $V_{\mathrm{low}}$ 的逐点固定，只需保持传入 `old_product_l` 的主名字参数仍为 `r_1 : Rp_name_d`（**从而 `OldProduct.lean` 165 行一字不改！**），并在 [`HeightPreserve.lean:201,249`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Absorption/HeightPreserve.lean#L201-L254) 的 `ag_height_preserve_l` 中加入多态冻结列表 `extra : Fin 7 → N.Domain := [Γ̄₁, Ỹ₁, F̃₁, U₁⁺, U₁⁻, ȧ*_1, σ₁]`（其中由 $\alpha \subseteq (\bigcup\bigcup r) \times_K P$，无需检查池仅凭 6 行 `ZF.v_union_mem_l` + `ZF.v_product_mem_l` 即得 `Ap_name_d.rank_mem_l : ȧ*_1 ∈ V_δ` 与 `nkpair_rank_mem_l : σ₁ ∈ V_δ`！），在 `CounterHeight.lean:186` 保留全域返回映射 $\eta_2 : X_2 \to V_\theta$，即可对末模型 $X_2$ 直接调用 `qs_derived_det_l` 与**同一条引理 4.1（`ap_background_image_l`）**闭合 `CounterPayoff.lean`！

---

## 5. 第 III 卷逐模块 Lean 4 函数级精确签名规范（`Nkpair_d` 0 平移 & `Ub_tree_pair_d` 全仓统一版）

0. **`Tp_projection_d`、`Td_cover_d / td_cover0_m` 与 `td_checks_m` 下沉（100% 切断跨层 import 环）**：
   - 在 [`Descriptive/Tree/TreeTail.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/Descriptive/Tree/TreeTail.lean) 顶部增加 1 行最底层无环 `import YesMetaZFC.SetTheory.FunctionSpaceAlgebra`，在文件末尾独立单态 `section ProjectionCover`（`variable (I : kpair_convention_l.Interpretation M)`，避开 `{𝒞}` 多态污染！）下沉 `Tp_projection_d / tp_projection_m` 与 `Td_cover_d / td_cover_m / td_cover0_m`（`spw_fn → Formula.satisfies_isFunctionFromTo_iff`），并将 [`TwinTreeSyntax.lean:233-247`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeSyntax.lean#L233-L247) 的 14 行 `td_checks_m / td_checks_sat_l` 前移至 [`CheckPool.lean`](file:///e:/Dev/YesMetaZFC/YesMetaZFC/Model/Forcing/Ground/CheckPool.lean)，使 Layer 2 `UniversallyBaire.lean`、`ProductRealCollapse.lean` 与 `LargeCardinal/` 零循环依赖共享同一套闭公式！
1. **`ElementaryTrace.lean`（新增 ~12 行）**：
   - `selem_hull_card_collapse_l (hZFC) {ω λ c U R A} (hω) (hλ : M.IsInfiniteCardinal I ω λ) (hU) (hm : Smem_d I c U R) (hA) (ha : M.CardinalLessOrEqual I A λ)`：组合 `selem_hull_bound_l` + `selem_collapse_l` + `ZF.exists_compositionInjection`，原 `selem_hull_collapse_l` 作为 $\lambda = \omega$ 的 3 行特例。
2. **全仓唯一互补树三层规范结构体（定义于 `Descriptive/UniversallyBaire.lean`，全仓锁死 `{M}` 隐式 + `(C Q z ω ...)` 参数序 + `force_at_anchor_sat_l`）**：
   - `Ub_force_cover_d / ub_force_cover_m (C Q z ω Y F T_pos T_neg)`：语义端零 `hZF`/`I` 证明参数，在非 `:assign[k]` 谓词内通过 `using td_cover0_m, td_cover0_closed_l` + `force_at_anchor_sat_l` 闭合自由环境；
   - `Ub_tree_pair_d (hZF : M.Models ZF) (C Q z ω Γ Y F U_pos U_neg)`（**同时省略地面 `B` 与 `A`**！`publish` 自动剥离语法公式 `ub_tree_pair_m` 中的 `M, hZF`，支持一行 `transferₛ` 跨一切可数模型 $B_{\mathrm{cand}}, X_0, N_\infty, N_2, X_1, X_2$ 零阻碍搬运！）；
   - `Ub_poset_trees_d (hZF : M.Models ZF) (C Q z ω B A Γ Y F U_pos U_neg) extends Ub_tree_pair_d`（地面附加 `sub : A ⊆ B`、全域 `proj_pos : p[U_pos] = A`、`proj_neg : p[U_neg] = B \ A`，互斥性 `Ub_poset_trees_d.disjoint_l` 1 行自动导出，省去第 4 冗余字段！）。
3. **新增 `SetTheory/LargeCardinal/Cardinals/UbTreeCompression.lean`（预估 ~185 行，全 `IsDelta0` 免 `ZF.lr_finite_l` 精简版）**：
   - **消除 `Fseq_space_d` 反向无界隐患**：在 `Ub_dense0_d` 内部采用纯 `IsDelta0` 的 `Prod0_d(ω, Γ, Y)` 与不提及 $F$ 的 `Tree0_d(ω, Y, U_t)`（压缩出 $\bar{Y} = \omega \times \bar{\Gamma} \in V_\kappa$ 后再由 `ZF.fseq_space_exists_l` 造出 $\bar{F} = \bar{Y}^{<\omega}$），并将分支幂集 $Q_\pm = \mathcal{P}(\omega \times Y^\pm)$ 一并纳入传递容器 $U = \mathrm{TC}(A_{\mathrm{seed}})$，使结构类型、稠密覆盖与地面投影全部成为 **100% 纯 `IsDelta0`**（彻底省去 `ZF.lr_finite_l` 极限秩层反射！）；
   - 直接复用 `UniversallyBaire.lean` 的纯 `IsDelta0` 谓词 `Ub_rel_entry0_d` 与 `Nice_real0_d`，配 `Forced_branch0_d`、`Ub_disjoint_rk0_d`、`Ub_dense0_d`（全部 `deltaₛ` 一行证 `IsDelta0`）与双向桥 `ub_force_cover_iff_dense0_l`；
   - `ub_tree_compress_l`：输入允许任意高秩分裂字母表 `(Γ⁺, Y⁺, F⁺, U⁺, Γ⁻, Y⁻, F⁻, U⁻)`，内部统一非空字母表 $\bar{\Gamma} = \bar{\Gamma}^+ \cup (\bar{\Gamma}^- \cup \{0\}) \in V_\kappa$ 后直接输出背景 `Ub_poset_trees_d` 与 $(V_\kappa, \in)$ 内部的 `Ub_tree_pair_d`！
4. **`Model/Forcing/Collapse/` 四个模块（合计净增仅 `~+53` 行，含实测裁撤 `ProductQueryTop` 122 行零调用死代码！）**：
   - `ProductRealCollapse.lean`：`Ap_name_d / ap_name_m (ω P R r Y F U α)`（`{M}` 隐式、语义端零 `hZF`/`I` 证明参数，通过 `ap_proj0_m` + `force_at_anchor_sat_l` 闭合，不依赖 Woodin 序列 `A`，支持一行 `transferₛ`！）、`ap_name_exists_l`、`Ap_name_d.value_l`、`Ap_name_d.rank_mem_l`；
   - `ProductTopTruth.lean`：`Fp_sym_name_d I P R t`、`Rp_name_d.sym_name_l`、`Ap_name_d.aut_fixed_l` / `sym_name_l`、`aut_npair_fixed_l`、`aut_nkpair_fixed_l`、`Fp_sym_name_d.nkpair_l`，并将 6 条尾部齐性定理原位归位至 `Fp_product_d.*`（消除未用参数 `name : Rp_name_d`！）；
   - `ProductQueryTop.lean`（显式补无环 `import PayoffQuerySound` 与 `Criterion`；裁撤 122 行零调用死代码 `Dm_prefix_d / minimum_prefix_l / counterexample_l`，净减 `~ -30` 行！）：4 条前缀恢复定理归位至 `Fp_product_d.*`、`Rp_name_d.prefix_lar_ob_real_l`、`lar_no_new_reals_l`、`lar_derived_model_l`、`Rp_lar_pair_d / rp_lar_pair_m (ω A P σ)`、`Rp_lar_pair_d.of_ap_name_l`、`Fp_sym_name_d.lar_minimum_top_l`、`forces_dm_min_to_cov_l`、`Rp_lar_pair_d.cov_query_top_l`（零 `Fp_sym_name_d` / 零 `Bc_binary_d` 前提，内部直调零改动 `QueryAttempt.qs_truth_l`）；
   - `ProductTruthPrefix.lean`（265 行全量替换原 282 行，净减 `-17` 行！）：`ap_name_image_l`、`Fp_lar_truth_d`（显式携带对称谓词名 `α_nm` 与 `φ : Formula 1 (n + 2)`，`2 + 2 = 4` 字面 `rfl` 对齐 `Realization.lean`！）、`Fp_lar_truth_d.transfer_l`、`Rp_name_d.lar_truth_prefix_l`。
5. **`Absorption/` 改动模块（合计净增 ~160 行，14 个核心主干模块保持 0 行改动）**：
   - `Links.lean:835`（1 行：`dr_lar_query_m φ`）；
   - `Realization.lean`（`Ab_common_d` 剥离末尾上传字段，并以第 14 项 `Ab_lar_upload_d` 保持 `Ab_run_d.finish_l` 14 元组解包契约使 `MeasuredRealLimit.lean:150` 与 `CounterLimit.lean:143` **0 字符改动**！配单行上传 `Ab_limit_d.lar_row_upload_l`）；
   - `QueryHull.lean`（`smap_tp_projection_l`、`ap_background_image_l`、`ab_lar_lemma85_l`、多态 `ab_lar_query_l` 与 `gh_lar_query_upload_l`，裁撤二值解码净减 25 行！）；
   - `MeasuredStart.lean`（`nm_root_l` 传 `Fin 11`，`Jp_lar_counter_d` 尾槽 `v 18 = A_pred` 使 `Fin.addCases` 自动对齐 `Fin 27`）、`MeasuredPayoffClose.lean`（**保持 `nm_payoff_safe_m : Formula 1 9` 与 `Fin 12` 置换表 0 下标改动**，仅微调 ~8 行！）、`MeasuredCounterPayoff.lean`（`nm_lar_counterexample_close_l`）；
   - 无可测伴随路线：`HeightPreserve.lean`（+6 行 `extra : Fin 7`）、`WoodinInitial.lean`、`CounterLimit.lean`、`CounterHeight.lean`、`CounterPayoff.lean`、`BoundedLimit.lean`。
