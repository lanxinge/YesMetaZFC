# 带泛 Baire 谓词的 $L(A, \mathbb{R})$ 决定性：最小代码成本强化总纲

> **12 小时集群纸面推导与持续精化总控文档**
> - **推导时间窗口**：2026-12-25 21:42 — 2026-12-26 09:42（+08:00）
> - **核心课题**：在不假定背景模型 $\mathcal{M}$ 外部良基（无 `WellFounded M.mem` / 无 `Acc M.mem κ`）、不假定内部自然数集 $\omega$ 外部标准、且严格使用最弱数学前提的条件下，以**最小代码改动成本**将现有 [`wd_lr_ad_l`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean)（$L(\mathbb{R}) \models \mathrm{AD}$）原地强化为带泛 Baire 谓词的 **$L(A, \mathbb{R}) \models \mathrm{AD}$**，使 $A = \emptyset$ 成为零兼容层字面特例，并为攻克 **Woodin Remark 4.4 / Poveda Corollary 3.8**（$V = \mathrm{Ultimate}\text{-}L \implies \neg\exists\delta\text{ 超紧}$）奠定直接形式化基石。

---

## 0. 六卷专著体系导航与当前进度

> **同一前提下的 AD⁺ + DC**　[`wd_ub_lar_ad_plus_dc_d`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LRealPlus.lean) 已沿[第二条路线](LAR_AD_PLUS_BASIS.md)完成形式推导。见[完整 DC 的精确背景条件](LAR_AD_PLUS.md#62-完整-dc-的精确背景条件)和[证明模块对照](LAR_AD_PLUS.md#7-第二条路线的形式化)。本专题保留原 AD 路线。下表记录各卷纸面工作，形式化范围以[已编译的声明](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/README.md)为准。

| 卷次 | 文档链接 | 核心内容与已闭合成就 | 当前状态 |
| :---: | :--- | :--- | :---: |
| **第 I 卷** | **[LAR_AD.md](LAR_AD.md)**（本文档） | 主定理两级陈述、四大核心突破总结、10 层严格无环 `import` DAG、零改动边界与全仓净负/近零代码账单 | **已完成六卷跨卷一致性锁死与战术级闭环** |
| **第 II 卷** | **[LAR_AD_TYPE_GAME.md](LAR_AD_TYPE_GAME.md)** | `Types/`(15) + `Game/`(~120) + 查询树 **0 行业务逻辑改动**、`Nkpair_d` 80 槽 **0 平移**、**`qs_signed_trees_l`“一核三用”双树主引擎**、Kripke 小偏序吸收与含有限 $n$-Woodin 阶梯 $\Lambda_n(A)$ 的全谱系大基数阈值表 | **已完成 `qs_signed_trees_l` 三实例（`AD` / $L_{\omega_1}(A,\mathbb{R})$ / $\mathbf{\Delta}^2_1(A)$）与 `LReal.lean` 9 大主定理草稿** |
| **第 III 卷** | **[LAR_AD_ABSORPTION.md](LAR_AD_ABSORPTION.md)** | 纯 `ZFC` + $\kappa$ 强不可达**免 `ZF.lr_finite_l` 全 `IsDelta0` 树秩压缩**（双输出 `Ub_poset_trees_d ∧ Ub_tree_pair_d`）、`Ap_name_d` + `Fp_sym_name_d`、零改动穿越 `TestRun.lean` 与双路线闭合 | **已完成 `{M}` 隐式 `(C Q z ω ...)` 标准签名锁死与 `Collapse/` 完整编译级代码** |
| **第 IV 卷** | **[LAR_AD_RELATIVE.md](LAR_AD_RELATIVE.md)** | 纯 `KP` 种子分类、4 层 `Hp_d P' S₁`、传递见证 + 既有 `omega0_m` **连同 `ProductQueryTop` 实证裁撤 `-914` 行旧代码**、**单次调用 `Ub_top_d` 的反射单调茎不交并空间 $X_{\mathrm{ch}}$ 双向零布尔代数 FMW92** | **已完成纯 `KP` / `Hp_d` 零 `sorry` 证明体与 `-914` 行全仓零破坏审计** |
| **第 V 卷** | **[LAR_AD_REMARK44.md](LAR_AD_REMARK44.md)** | 纯 `ZFC` 零大基数战略持久性、单 Woodin `wd1_ub_det_l` 与**博弈量词 $\Game$ 传播 `wd1_game_quantifier_ub_l`**、Phase 2（~210 行）、`Stationary/` ~75 行拔除 `Acc`（统一 `woodin_small_forcing_l`）、**纯 `ZF` 锥正则化 Vopěnka**（Phase 3–4 压至 **6 模块 ~1,085 行**）及无驻集塔 $\Sigma_1(A,\mathbb{R},\mathbb{R})$ 双向绝对性与 $(A,\mathbb{R})^\#$ 初等嵌入 $i_g$ | **已完成多轮显微镜级对抗排雷与 `OmegaLogic/` 无缝咬合** |
| **第 VI 卷** | **[LAR_AD_TACTIC_BLUEPRINT.md](LAR_AD_TACTIC_BLUEPRINT.md)** | **Layer 0 $\to$ Layer 9 + Phase 2–4 严格拓扑序编译级 / 零 `sorry` Lean 4 战术代码总图谱**（共 **9,394 行、237 项零 `sorry` 声明**，完整收录双向零布尔代数 FMW92、单前提 `ub_tree_compress_l`、`Collapse/`、`qs_signed_trees_l`、`LReal.lean` 9 大主定理、`dw_cert0_height_top_force_l` 及无 Pass Martin–Monk / 4 行秩鸽笼 `VopenkaBounded` / 零 `Acc` 测度池迹限制） | **已完成 9,394 行零 `sorry` 战术全集闭环** |

---

## 1. 两级主定理精确陈述（最弱局部技术内核 + 拓扑泛 Baire 推论）

对任意一阶隶属结构 $\mathcal{M} \models \mathrm{ZFC}$（`hZFC : M.Models ZFC`），设 $\omega$ 为其内部自然数集（`hw : M.IsOmega ω`），$B = \omega^\omega$ 为内部 Baire 空间（`Baire_d I ω B`），$\eta : \omega \to \kappa$ 为严格递增的内部 Woodin 基数序列 $\delta_0 < \delta_1 < \dots < \kappa$（`Wd_sequence_d I ω η` 且 `M.IsSetFunctionFromTo I η ω κ`；最弱局部内核 `wd_lar_trees_ad_l` 仅消费首项 Woodin $\alpha < \eta(0)$、尾序列 $\eta$ 与上方可测基数 $\kappa$，而零可测内核 `wd_proper_lar_trees_ad_l` 仅消费 $\omega + 2$ 个 Woodin 与上方 $1$ 个强不可达基数 $\theta$）。定义相对可构造内模型：
$$L(A, \mathbb{R}) \;:=\; \bigcup_{\alpha \in \mathrm{Ord}^{\mathcal{M}}} J_\alpha\bigl(\mathrm{TC}(\{A, B\})\bigr) \quad (\texttt{lar\_model\_l hZF A}).$$

### 1.1 定理 A（最弱局部互补树内核定理 `wd_lar_trees_ad_l`）

设 $A \subseteq B$，且关于右移一位的有限支撑对称坍缩乘积偏序
$$P_{\mathrm{prod}} \;:=\; \prod_{i \in \omega}^{\mathrm{fin}} \mathrm{Col}\bigl(\omega,\; \eta(i+1)\bigr) \in V_\kappa$$
存在**任意集合字母表 $\Gamma^+, \Gamma^-$（其秩可任意大于或等于 $\kappa$！）**上的树对 $(U^+, U^-)$，使得：
1. **地面精确投影**：$\mathcal{M} \models p[U^+] = A$ 且 $\mathcal{M} \models p[U^-] = B \setminus A$（由此在 $\mathrm{ZFC}$ 内自动具有纤维积序数树秩 `Cg_rank_d`，从而在**一切**力迫扩张中自动互斥！）；
2. **$P_{\mathrm{prod}}$-力迫覆盖**：每个正条件 $p \in P_{\mathrm{prod}}$ 力迫 `td_cover0_m`（即在 $P_{\mathrm{prod}}$ 的泛型扩张中 $p[\check{U}^+] \cup p[\check{U}^-] = \mathbb{R}$）。

则：
$$\mathcal{M} \;\models\; L(A, \mathbb{R}) \models \mathrm{AD}.$$
- **无损统一原定理 `wd_lr_ad_l`**：当 $A = \emptyset$ 时，$\mathrm{TC}(\{\emptyset, B\}) = \mathrm{TC}(\{B\}) \cup \{\emptyset\} = \mathrm{TC}(\{B\})$ **字面集合相等**（故 `lar_model_l hZF ∅` 与 `lr_model_l hZF` 定义上完全一致！），取空树 $U^+ = \emptyset$ 与全空间树 $U^- = (\omega \times \omega)^{<\omega}$ 即在 3 行内退化为原 `wd_lr_ad_l`！

### 1.2 定理 B（拓扑泛 Baire 主定理 `wd_ub_lar_ad_l` 及零可测基数伴随定理 `wd_proper_ub_lar_ad_l`）

1. **可测封顶版（`wd_ub_lar_ad_l`）**：在 $\omega$ 个 Woodin 基数 + 上方 $1$ 个可测基数 $\kappa$ 下，若 $A \subseteq B$ 在 $\mathcal{M}$ 内部满足拓扑泛 Baire 定义 `Ub_top_d hZF ω B τB A`（直接复用 [`Topology/Basic.lean`](../YesMetaZFC/SetTheory/Topology/Basic.lean) 的 `Top_d` 与 `Tp_cont_d`，即 $A \in \Gamma^\infty$：对 $\mathcal{M}$ 内任意拓扑空间 $(X, \tau_X)$ 与连续映射 $f : X \to B$，$f^{-1}[A]$ 在 $X$ 中具有 Baire 性质），则由内部无紧性 FMW92 定理 3.2（[第 IV 卷 定理 4.1](LAR_AD_RELATIVE.md)）在单个偏序 $P_{\mathrm{prod}} \in V_\kappa$ 上实例化产出互补树，立即得到：
   $$\mathcal{M} \models A \in \Gamma^\infty \quad\Longrightarrow\quad \mathcal{M} \models \mathrm{AD}^{L(A, \mathbb{R})}.$$
2. **无可测基数版（`wd_proper_lar_trees_ad_l` / `wd_proper_ub_lar_ad_l`）**：仅在 **$\omega + 2$ 个 Woodin 基数 + 上方 $1$ 个强不可达基数 $\theta$**（或真类多 Woodin 基数 `Wd_proper_d`，零可测基数假设！）且对单一乘积偏序 $P_{\mathrm{prod}}$ 存在任意高秩互补树 $(U^+, U^-)$ 下，对备用 Woodin 基数 $\delta > \mu$（其自身强不可达！）调用同一条树秩压缩引理 `ub_tree_compress_l` 将树压入 $V_\delta \subseteq V_\theta$，同样推出 $L(A, \mathbb{R}) \models \mathrm{AD}$（详见 [第 III 卷 §4.4](LAR_AD_ABSORPTION.md)）。

---

## 2. 四大核心数学与架构突破（为什么代码成本能压到极致？）

```mermaid
flowchart TD
    UB["A ∈ Γ^∞ (拓扑泛 Baire)<br/>或任意秩 P_prod-互补树 (U+, U-)"] -->|"第 IV 卷 定理 4.1 & 4.2<br/>零布尔代数双向内部 FMW92"| Trees["任意高秩 P_prod-互补树<br/>rank(U+, U-) 可 ≫ κ"]
    Trees -->|"第 III 卷 定理 2.1<br/>100% Δ₀ 原始关系幂集证书 Θ_dense^Δ₀ + ≤λ 坍缩"| Vkappa["压缩互补树 (Ũ+, Ũ-) ∈ V_κ<br/>Ub_poset_trees_d extends Ub_tree_pair_d"]
    Vkappa -->|"装入 nm_root_l 多态参数 (Fin 11)<br/>MeasuredTail 等 9 模块 0 改动"| Ninf["吸收极限 N_∞ 中的 (U_∞+, U_∞-) 与 σ_AB = ⟨ȧ*, ℝ*⟩<br/>尾迭代 f₂ : N_∞ → N₂ 逐点字面固定!"]
    Vkappa -->|"Nkpair_d 打包 σ_AB + base 序列登记 7 项参数<br/>全部 14 个查询树模块 0 改动、80 槽 0 平移!"| QTree["五层正负查询树 (T+, T-) over V_κ<br/>Sh/Gn/Jt/Nr/Qs 五层全部 0 改动"]
    QTree -->|"Col(ω, δ₀) 覆盖 + td_ground_l<br/>Types/(15) + Game/(120) 严格 0 改动!"| Win["地面双树互斥覆盖 + 获胜策略 σ ∈ ℝ ⊆ L(A,ℝ)"]
    Win -->|"第 III 卷 定理 4.2 (Lemma 8.5)<br/>ab_test_run_l 传 l:=1 (z:=[A]), TestRun 0 改动"| Safe["V_κ 排除顶条件最小坏码 ψ_safe (Formula 1 9, 0 平移)"]
    Safe -->|"沿 e⁻¹ : V_κ → N_∞ 与 f₂ : N_∞ → N₂ 搬运"| N2["越界末模型 N₂[H₀] (ℓ ⊆ N₂)<br/>f_bg(A₂*) = A ∩ (ℝ ∩ P₀), jp_pull_l 0 改动闭合矛盾!"]
    Ninf --> N2
```

1. **突破一：`Types/`（15）+ `Game/`（~120）+ 全部五层 14 个查询树模块严格 0 行改动 + `80` 槽位 `0` 平移！**
   - `td_ground_l` 仅要求着法集 $\omega \in V_{\delta_0}$，对查询树字母表秩无任何上界（`tg_low_l` 动态在 $\delta_0 \cup \mathrm{rank}(S)$ 上方取局部不可辨对）。
   - **终极 `Nkpair_d` 有序对对称名塌缩**：复用 [`PairConstruction.lean:171`](../YesMetaZFC/Model/Forcing/Names/PairConstruction.lean#L171) 现成的规范配对名 `Nkpair_d N P ȧ_star r σ_AB`，18 行证得 $\sigma_{AB}$ 被全乘积一切自同构字面固定（`aut_nkpair_fixed_l`）且在任意扩张中精确求值为有序对 $\langle A^*, \mathbb{R}^* \rangle$；同时 [`TwinTreeOutward.lean:903`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean#L903) 原本传给 `qs_context_l` 的 `base : ω → X` 恰是一条被 `_` 丢弃的常值占位序列，直接通过 `jt_params_finite_l` 压入 7 项参数 `[ȧ_star, r, Γ̄, Ỹ, F̃, Ũ⁺, Ũ⁻]` 即可！
   - **惊人效果**：全部五层查询树业务逻辑 **0 行改动**（顺手裁撤 `QueryAttempt.lean:5, 322-334` 零外部引用的 13 行孤立包装 `qs_cover_l`，使 `Model/Forcing/Order/*` 与 `InnerModel/Relative/*` 彻底解耦！），**`qs_source_cov_m` / `qs_source_min_m` 保持 `Formula 1 12`、`qs_input_cov_m` 保持 `Formula 1 80`（80 个槽位 0 平移！）、`nm_payoff_safe_m` 保持 `Formula 1 9`**，且由单一参数化双树主引擎 **`qs_signed_trees_l`（“一核三用”）** 零胶水同时驱动 `wd_lar_trees_ad_l`、第 1–2 级 $L_{\omega_1^{\mathcal{M}}}(A, \mathbb{R}) \subseteq {<}\delta_0\text{-uB}$ 与第 3 级无驻集塔 $(\mathbf{\Delta}^2_1(A))^{L(A, \mathbb{R})} \subseteq {<}\delta_0\text{-uB}$！（详见 [第 II 卷 §5–6](LAR_AD_TYPE_GAME.md)。）

2. **突破二：纯一阶 `ZFC` + $\kappa$ 强不可达下的免 `ZF.lr_finite_l` 互补树秩压缩引理（20 参纯 `IsDelta0` 证书 `Ub_dense0_d`）**
   - 由 `v_subset_mem_l` 1 行锁定 $A \in V_\kappa$ 与不动传递核 $T_0 = \mathrm{TC}(\{\omega, A, B, P_{\mathrm{prod}}, R_{\mathrm{prod}}, z, \mathcal{W}_{\mathrm{real}}\}) \in V_\kappa$，将分支幂集 $Q_\pm = \mathcal{P}(\omega \times Y^\pm)$ 一并收入传递容器 $U = \mathrm{TC}(A_{\mathrm{seed}})$，使结构类型 `Prod0_d` / `Tree0_d`、地面分支投影 `Branch0_d`、纤维积树秩 `Ub_disjoint_rk0_d` 与稠密覆盖合取为 **100% 纯 `IsDelta0` 证书 `Ub_dense0_d`**（彻底免除无界 `Forces_d`、递归 `Check_d` 池及 `ZF.lr_finite_l` 极限秩层反射！并通过 `{M}` 隐式、统一 `(C Q z ω ...)` 前缀的 `Ub_force_cover_d → Ub_tree_pair_d → Ub_poset_trees_d` 三层规范结构——其中 `Ub_tree_pair_d` 同时省略 `B` 与 `A`，`Ub_poset_trees_d.disjoint_l` 1 行导出——支持跨一切可数模型一行 `transferₛ` 搬运！）。
   - 直接在传递集 $(U, \in)$ 上调用 `selem_hull_card_collapse_l` 做基数 $\le \lambda < \kappa$ 的司寇伦坍缩 $\pi : \bar{M}_0 \to U$（`mem_embedding_fixed_l` 逐点固定 $T_0$，`ZFC.inaccessible_hereditary_l` 一步得 $\bar{M}_0 \in H_\kappa = V_\kappa$），经纯 `ZF` 反向桥 `ub_dense0_to_force_cover_l` **一步双输出背景 `Ub_poset_trees_d` 与 $(V_\kappa, \in)$ 内的 `Ub_tree_pair_d`**！
   - 结果：$(\tilde{U}^+, \tilde{U}^-) \in V_\kappa$ 在临界点为 $\kappa$ 的长度 $\ell$ 正规测度尾迭代 $f_2 : N_\infty \to N_2$ 中**被逐点字面固定**，整套正规测度尾迭代与测度吸收层（9 个核心模块）**0 行改动**！（详见 [第 III 卷 §2](LAR_AD_ABSORPTION.md)。）

3. **突破三：`Fp_sym_name_d` 2 行抽象 + `Nkpair_d` 有序对打包 + 零改动穿越 1,091 行 `TestRun.lean`**
   - 基于空顶条件检查名定义的对称谓词名 $\dot{A}^*$（`Ap_name_d`）与规范配对名 $\sigma_{AB} = \mathrm{Nkpair}(P, \dot{A}^*, \dot{\mathbb{R}}^*)$（`Rp_lar_pair_d`）均被 $P_{\mathrm{prod}}$ 的**一切**保长自同构字面固定（`Fp_sym_name_d`）。在 `ProductTopTruth.lean` 中将 `ρ.bound i = r` 抽出为 2 行谓词 `Fp_sym_name_d`，10 条尾约减与顶判定定理一行证明不改同时覆盖 $[\dot{A}^*, \dot{\mathbb{R}}^*, \sigma_{AB}]$。
   - 仅在 [`Links.lean:835`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/Links.lean#L835) 原位升级唯一供 `QueryHull.lean:44` 消费的第 3 号查询公式（1 行 `dr_lar_query_m`），并向 `TestRun.lean` 的 `ab_test_run_l` 传入单个附加参数 `l := 1, z := fun _ => A`（`TestRun.lean`、`Target.lean`、`Limit.lean` 严格 0 行改动），即可由 `test.restrict_l` + `Tp_projection_d.image_l` + `ZF.fseq_compose_l` 在非标准 $\omega$ 下证出 $e_{\mathrm{bg}}(A^*_\infty) = A \cap (\mathbb{R} \cap P_{\mathrm{test}})$！（详见 [第 III 卷 §3–4](LAR_AD_ABSORPTION.md)。）

4. **突破四：种子 $S_1 = \mathrm{TC}(\{A, B\}) = \mathrm{TC}(\{B\}) \cup \{A\}$ 纯 `KP` 分类 + 传递见证实证裁撤 `-792` 行旧代码 + 零布尔代数双向 FMW92**
   - 在纯 `SetTheory.KP`（无外部良基、无 `KPi` 全 $\in$-归纳、无标准 $\omega$）下证明 $\{z \in S_1 \mid z \subseteq B\} = \{\emptyset, B, A\}$，结合内部有限 $\omega$-子集的 12 行 `HOD/OD` 归纳引理（`ZF.finite_ind_l` + `Hb_d ω`）与统一载体 $P' = B \cup \{A\}$ 上的 4 层 `Hp_d P' S₁`，将 $L(A, \mathbb{R})$ 的任意收益集压缩为**单个二值实数 $a \in 2^\omega$ + 单个序数码 $c$**，且保持 `lr_payoff_m : Formula 1 4` **一字不改**（仅将 `Jp_d` 第 0 槽喂种子 `S`）。
   - 在 `Dr_lar_truth_d` / `Sr_lar_truth_d` 中采用**传递见证集 $Q$**（含 $A \in Q, B \in Q$）并**零新增代码直接复用 [`Rudimentary/Closure.lean:181`](../YesMetaZFC/SetTheory/InnerModel/Rudimentary/Closure.lean#L181) 现成纯 `IsDelta0` 谓词 `omega0_m`**，连同 `ProductQueryTop.lean` 死代码清理实证净裁撤旧非传递商坍缩与冗余脚手架 **`-914` 行**（`PayoffQuerySound.lean` `-493` 行、`SetTruthReals.lean` `-260` 行、`ProductQueryTop.lean` `-122` 行、`QueryAttempt.lean` `-14` 行解耦、`QueryHull.lean` `-25` 行，使升级至核心互补树主定理 `wd_lar_trees_ad_l` 的全仓代码量达到**净负 `~ -430` 行**！），并在纯内部 `ZFC`（零布尔代数、零 Zorn、零紧性、零第二可数假设）下同时证穿 FMW92 `(1) ⇒ (2)`（兼容有原子偏序的反射单调茎不交并总空间 $(X_{\mathrm{ch}}, \tau_{\mathrm{ch}})$，全程仅调用 1 次 `Ub_top_d`！）与 `(2) ⇒ (1)`（残余 Baire 开集偏序 $C_X$，固定顶元 $U_1$ 统一检查名基准并复用 `Topology/Basic.lean` & `Closure.lean`）！（详见 [第 IV 卷 §2–5](LAR_AD_RELATIVE.md)。）

---

## 3. 逐目录零改动边界与模块重构概览（经 Wave 1–10 全仓源码实证核验）

| 模块子树 | 现有文件数 | 需改动/新增文件数 | 预估净代码变化 | 核心改动说明 |
| :--- | :---: | :---: | :---: | :--- |
| `Model/SetTheory/Types/` | 15 | **0** | **0 行** | 弹性类型与角色恢复，100% 零改动复用 |
| `LargeCardinal/Game/` | ~120 | **0** | **0 行** | 闭辅助类型博弈与 `Corollary610`，100% 零改动复用 |
| `LargeCardinal/Iteration/` | 全目录 | **0** | **0 行** | 迭代树与分支良基性，100% 零改动复用 |
| `Determinacy/TwinTreeRank`（及 `TwinTreeSyntax` 核心 `td_battle_l` / `td_generic_dichotomy_l`） | 2 | `TwinTreeRank` **0**（`TwinTreeSyntax` 仅 `qs_collapse_cover_l` 微改 ~6 行） | **0 / +6 行** | 双树序数秩证书与 `td_generic_dichotomy_l` 100% 零改动复用（`td_cover0_m` 9 行下沉至 `TreeTail.lean`） |
| `Absorption/`（测度尾迭代与吸收机器主干：`TestRun`[1091行], `Target`, `Limit`, `MeasuredRoot/RawEdge/Limit/TestRun/RealLimit/Tail*`, `MeasuredWoodinTail`, `OldProduct`[165行]） | 14 | **0** | **0 行** | 因 $(\tilde{U}^+, \tilde{U}^-) \in V_\kappa$ 被尾迭代逐点固定、`ab_test_run_l` / `nm_root_l` 已多态且 `Ab_common_d` 与单行 `lar_row_upload_l` 解耦，**14 个重型模块全部 0 行改动**（`Links.lean:835` 仅改 1 行）！ |
| **全部五层查询树**（`SkolemWitnessTree`, `GenericTreeGround`, `JointParameters`, `NameLetters`, `JointCollapse`, `NameTree`, `NameContext`, `NameComplete`, `NameValue`, `QueryAttempt`, `QueryTree`, `TreeCertificateSyntax`, `Ground/QueryTree`, `QueryContext`）+ `ProductRankAbsorption` | 15 | 业务逻辑 **0**（仅删 `QueryAttempt.lean` 14 行未用孤立包装解耦） | **`-14` 行** | 通过 `Nkpair_d` 有序对对称名 $\sigma_{AB} = \langle \dot{A}^*, \dot{\mathbb{R}}^* \rangle$ 与 `qs_context_l` 既有序列槽 `B` + `{φ : Bool → Formula 1 4}` 原生多态，**五层查询树核心 0 行改动**！ |
| **[新增]** `Cardinals/UbTreeCompression.lean`（+ `ElementaryTrace.lean` 12 行任意无穷基数坍缩）& `Descriptive/UniversallyBaire.lean` | 0 | **+2（新增）** | ~565 行 | `{M}` 隐式 `(C Q z ω ...)` 三层规范结构体、定理 2.1（免 `ZF.lr_finite_l` 20 参纯 `IsDelta0` 证书 `Ub_dense0_d`，~185 行）+ 定理 4.1 & 4.2（单次调用不交并茎空间 $X_{\mathrm{ch}}$ + 残余开核 $C_X$ 双向 FMW92 + 0 大基数重解释唯一性，~380 行） |
| **[原地升级 + 大幅瘦身]** `InnerModel/Relative/`（`TruthSyntax`, `TruthImage`, `PayoffLayer`, `PayoffModelMinimum`, `PayoffQuerySound`；其余 4 文件 0 改动）+ `SetTruthReals.lean` + `ReflectedSeed.lean` | 11 | **7** | **净减 ~592 行**（新增 ~161 行，实证裁撤旧非传递坍缩与二值重编码 `-753` 行！） | `Lar_tc_d` / `Lar_seed_d`（$A=\emptyset$ 字面退化）、纯 `KP` `lar_seed_subsets_l`、4 层 `Hp_d P' S₁`、传递见证 `Dr_lar_truth_d` + 既有 `omega0_m`（`PayoffQuerySound` `-493` 行，`SetTruthReals` `-260` 行！） |
| **[原地升级 + 死代码精简]** `Model/Forcing/Collapse/`（`ProductRealCollapse`, `ProductTopTruth`, `ProductQueryTop`, `ProductTruthPrefix`） | 4 | **4** | **~+53 行**（新增 ~192 行，实证裁撤 `ProductQueryTop` 零调用死代码 `-122` 行 + `ProductTruthPrefix` `-17` 行！） | 对称谓词名 `Ap_name_d`、`aut_nkpair_fixed_l`、`Fp_sym_name_d`、`Fp_product_d.*` 齐性归位、`Rp_lar_pair_d`、`lar_no_new_reals_l`、`lar_minimum_top_l`、`cov_query_top_l` |
| **[原地升级]** `Determinacy/TwinTreeSyntax`(~6行), `QueryTreeTruth`(~35行), `TwinTreeOutward`(~55行，**80 槽 0 平移 + `qs_signed_trees_l`“一核三用”**), `LReal` + `Absorption/Links`(1行), `Realization`(~15行), `QueryHull`(净增 ~40行，含裁撤 `-25` 行), `MeasuredStart`, `MeasuredPayoffClose`(~8行，**9 槽 0 平移**), `MeasuredCounterPayoff` (`HeightPreserve`+6行, `CounterLimit`, `CounterHeight`, `CounterPayoff`, `BoundedLimit`) | 15 | **15** | ~+220 行 | `Rp_lar_pair_d` 0 平移接入、`qs_signed_trees_l` 三实例统一引擎、`Links.lean:835` 1 行升级、引理 4.1 `ap_background_image_l`、顶层 9 大旗舰主定理 |

> **总成本核算（全仓净代码量接近零增长，核心主定理净负 `-430` 行！）**：在不触碰超过 **165 个核心类型博弈、迭代树、测度尾迭代与全部五层查询树主干模块**、且保持 `TwinTreeOutward.lean` **80 个公式槽位 0 平移**的前提下，新增与升级代码合计仅约 **870–940 行**，同时实证净裁撤旧非传递商坍缩、二值解码与零调用死代码 **`-914` 行**，**全仓库净代码变化仅约 $+30$ 至 $+195$ 行（核心互补树主定理 `wd_lar_trees_ad_l` 升级实现全仓净负 `~ -430` 行！）**，全部涉及模块峰值仅 **~1,190 行**（远低于 2,000 行上限），即可在任意非良基、非标准 $\omega$ 的一阶 `ZFC` 模型中完整交付 $L(A, \mathbb{R}) \models \mathrm{AD}$、无损涵摄 $L(\mathbb{R}) \models \mathrm{AD}$，并附赠：(1) 纯 `ZFC` 零大基数全宇宙战略持久性、单 Woodin $\Gamma^\infty$-决定性与**博弈量词 $\Game$ 传播 `wd1_game_quantifier_ub_l`**（导出有限 $n$-Woodin 阶梯 $\Lambda_n(A)\text{-Det}$ 与 Martin–Steel $\mathbf{\Pi}^1_{n+1}\text{-Det}$）；(2) 无驻集塔 $L_{\omega_1^{\mathcal{M}}}(A,\mathbb{R})$ 及 $(\mathbf{\Delta}^2_1(A))^{L(A,\mathbb{R})} \subseteq {<}\delta_0\text{-uB}$；(3) ~75 行拔除 `Stationary/` 三处 `Acc` 零重复统一 `woodin_small_forcing_l` 解锁第 4 级全量闭合 $\mathcal{P}(\mathbb{R}) \cap L(A_0,\mathbb{R}) \subseteq \Gamma^\infty$；(4) 无驻集塔 $\Sigma_1(A,\mathbb{R},\mathbb{R})$ 双向力迫绝对性、$(A,\mathbb{R})^\#$ 重解释恒等式与初等嵌入 $i_g : L(A,\mathbb{R})^{\mathcal{M}} \prec L(A^E,\mathbb{R}^E)^E$ 及纯 `ZFC` $\Omega$-可靠性 `ol_soundness_l`；(5) Phase 2 $L(\mathbb{R}, \Gamma^\infty) \models \mathrm{AD}$（~210 行）及纯 `ZF` 锥正则化 Vopěnka 将通往 `ultimate_l_no_supercompact_l` 的 Phase 3–4 剩余距离压降至 **6 个模块 ~1,085 行**！

---

## 4. 经源码实测验证的 10 层严格单向 `import` 拓扑序与 `< 15s` 编译防爆守则

1. **下沉 `Tp_projection_d`、`Td_cover_d / td_cover0_m` 与 `td_checks_m` 切断三角耦合（100% 零循环依赖铁证）**：
   - 在 **Layer 0** [`Descriptive/Tree/TreeTail.lean`](../YesMetaZFC/SetTheory/Descriptive/Tree/TreeTail.lean) 顶部加入 1 行最底层无环 `import YesMetaZFC.SetTheory.FunctionSpaceAlgebra`，在文件末尾独立单态 `section ProjectionCover`（`variable (I : kpair_convention_l.Interpretation M)`，避开 `{𝒞}` 多态污染）下沉 [`ShiftedProjection.lean:513`](../YesMetaZFC/SetTheory/LargeCardinal/Game/ShiftedProjection.lean#L513) 的 `Tp_projection_d / tp_projection_m` 与 [`TwinTreeSyntax.lean:27`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeSyntax.lean#L27) 的 `Td_cover_d / td_cover_m / td_cover0_m`（`spw_fn → Formula.satisfies_isFunctionFromTo_iff`），并将 [`TwinTreeSyntax.lean:233-247`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeSyntax.lean#L233-L247) 的 14 行 `td_checks_m / td_checks_sat_l` 前移至 [`CheckPool.lean`](../YesMetaZFC/Model/Forcing/Ground/CheckPool.lean)（同层包括既有 [`Topology/Basic.lean`](../YesMetaZFC/SetTheory/Topology/Basic.lean) 与 [`Topology/Closure.lean`](../YesMetaZFC/SetTheory/Topology/Closure.lean)）！
   - 由此 **Layer 2** `Descriptive/UniversallyBaire.lean` **零 `Collapse/*` 依赖、零 `LargeCardinal/*` 依赖**，形成严格单向 10 层 DAG：
     `L0: TreeTail & Topology/{Basic,Closure}` $\to$ `L1: LipschitzReduction & InnerModel/Relative/*` $\to$ `L2: UniversallyBaire` $\to$ `L3: Collapse/Product*` $\to$ `L4: Cardinals/UbTreeCompression` $\to$ `L5: TwinTreeSyntax` $\to$ `L6: Absorption/{Links, Realization, QueryHull}` $\to$ `L7: Determinacy/{QueryTreeTruth, TwinTreeOutward}` $\to$ `L8: Measured* & Counter*` $\to$ `L9: Determinacy/{LReal, UbEnvelope, HyperprojectiveUb}`！
   - **根聚合挂载铁律**：业务模块一律只导入叶子模块；**`UniversallyBaire.lean` 严禁写入 `Descriptive.lean` 根入口**（从根源锁死 `Descriptive.lean` 纯描述集合论零力迫依赖！）；新增模块分别挂载于 [`InnerModel.lean:58`](../YesMetaZFC/SetTheory/InnerModel.lean#L57)（`ThetaConfluence`）、[`Descriptive.lean:10`](../YesMetaZFC/SetTheory/Descriptive.lean#L9)（`LipschitzReduction`）与 [`LargeCardinal.lean:74-78`](../YesMetaZFC/SetTheory/LargeCardinal.lean#L73)（`UniversallyBaire`、`UbTreeCompression`、`CounterPayoff`、`UbEnvelope`、`HyperprojectiveUb`）。
2. **`set_predicate` 与 `deltaₛ` 单模块 `< 15s` 四条防爆守则**：
   - **单 `set_predicate` 量词深度 $\le 6$**：将复合公式拆为扁平子谓词链（避免 `Term.weaken` 链触发 $O(D^2)$ `whnf` 开销）；
   - **$>4$ 合取支 `IsDelta0` 引理显式拼装**：直接用 `.conj` / `.forallMem` / `.existsMem` 组合子谓词 `sub_delta_l ..`（内核耗时 $< 50\text{ ms}$）；
   - **10+ 槽环境统一用 `(v:assign[k]) bound`**；
   - **内嵌闭公式预挂 `attribute [local simp] ..._closed_l`**，使 `derive_free_closed` 一步零回溯收敛。
3. **顶层 [`Determinacy/LReal.lean`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean) 9 大旗舰出口**：`wd_lar_trees_ad_l`、`wd_ub_lar_ad_l`、`wd_proper_lar_trees_ad_l`、`wd_proper_ub_lar_ad_l`、原签名一字不改的 `wd_lr_ad_l`、`wd_proper_lr_ad_l`（均由 $A = \emptyset$ 6 行无损导出）、`wd1_trees_det_l`、`wd1_ub_det_l` 与三层模型战略贯通定理 `wd1_ub_strategy_trinity_l`！
