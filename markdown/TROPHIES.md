# 形式化成果总表（Trophies & Theorem Index）

本表按研究主题索引主库的核心定理、公共接口和数学前提。规模与构建范围见[全源构建说明](UNIFIED_VERIFICATION.md#1-全源构建与核验命令)。

- **语言与推导约定**：
  - **纯隶属语言 ZFC** 指 `PureModel.theory`（语言仅含隶属关系 $\in$、等号 $=$ 与一阶逻辑联结词/量词），形式推导使用项目标准的一阶 Hilbert 推导核 `Derives`。
  - **带支撑定义的 ZFC** 指 `intrinsic_zfc_theory`（在纯语言上作保守函数/关系定义扩张的工作理论），通过定义消元翻译 $\tau$ 与纯隶属语言双向连接。
  - **Project 集合论理论族**（`SetTheory.KP`、`KPi`、`Z`、`ZF`、`ZFC`）直接基于纯隶属一阶公式构建公理与公理模式，经 `FirstOrderSemantics.sound_l` 对接同一一阶推导核。
- **模型语义约定**：
  - 除显式声明（如 `WellFounded M.mem` 或 `Acc M.mem m`）外，仓库中的模型语义定理均对**任意**满足相应公理的一阶隶属结构成立——允许模型的隶属关系在宿主（Lean 元层）非良基，也允许模型内部的自然数集 $\omega$ 在外部非标准。
  - 在 $\mathbb{P}_{\max}$ 外部可迭代性与实数 sharp 项模型连接层中，涉及跨背景良基传递与外部标准自然数读取的终端定理均在类型签名中显式列出 `WellFounded M.mem`（或局部可达性 `Acc`）假设，不作隐式外推。
- **可信依赖边界**：
  - 全库生产源码不含任何 `sorryAx` 或自定义句法/数学 `axiom`；一般定理的元层公理并集仅为 Lean 标准内核公理 `propext`、`Quot.sound` 与 `Classical.choice`，而构造性 Zermelo 模型（`Model.Zermelo.z_consistent`）进一步不依赖排中律、选择或外延性。详见 [UNIFIED_VERIFICATION.md](UNIFIED_VERIFICATION.md#当前-lean-公理边界)。

## 章节导航

1. [旗舰成果总览（一致性、独立性、元数学、大基数 AD 与 Pmax 最大性）](#1-旗舰成果总览一致性独立性元数学大基数-ad-与-pmax-最大性)
2. [力迫法、超限支撑迭代、Proper 力迫、理想与 MA_ω₁](#2-力迫法超限支撑迭代proper-力迫理想与-ma_ω₁)
3. [内模型、可容许集合计算、OD/HOD 与 EM 不可分辨元](#3-内模型可容许集合计算odhod-与-em-不可分辨元)
4. [大基数、迭代树与泛 Baire 谓词的决定性](#4-大基数迭代树与泛-baire-谓词的决定性)
5. [全平稳塔、可数平稳塔、实数 Sharp 与 L(ℝ) 测度树表示](#5-全平稳塔可数平稳塔实数-sharp-与-lℝ-测度树表示)
6. [Woodin Pmax 力迫、L(𝒫(ω₁)) ⊨ ZFC 与含 NS_ω₁ 谓词的 Π₂ 最大性](#6-woodin-pmax-力迫l𝒫ω₁--zfc-与含-ns_ω₁-谓词的-π₂-最大性)
7. [Woodin Ω 逻辑、集合论复宇宙与复复宇宙](#7-woodin-ω-逻辑集合论复宇宙与复复宇宙)
8. [纯 ZF 描述集合论与无限博弈](#8-纯-zf-描述集合论与无限博弈)
9. [纯隶属语言 ZFC 的 Rosser 独立句专题](#9-纯隶属语言-zfc-的-rosser-独立句专题)
10. [可证明性条件 D1–D3、Löb 定理与第二不完备定理](#10-可证明性条件-d1d3löb-定理与第二不完备定理)
11. [Tarski 真不可定义性定理专题](#11-tarski-真不可定义性定理专题)
12. [内部数码、证明轨迹反射、算术子库与底层基础核验](#12-内部数码证明轨迹反射算术子库与底层基础核验)

---

## 1. 旗舰成果总览（一致性、独立性、元数学、大基数 AD 与 Pmax 最大性）

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **构造性 Zermelo（$\mathrm{Z}$）树模型与零公理一致性** | [Zermelo/Model](../YesMetaZFC/Model/Zermelo/Model.lean)：`models_z`、`z_consistent` | 用小分支树与双重否定稳定语义解释纯一阶 Zermelo 集合论（含无穷、幂集、基础与完整分离模式），无需排中律、选择公理、函数/命题外延性或模型存在假设即可证明 `Z` 一致。 |
| **原生小图 ZFC 模型与无条件一致性** | [SmallGraph/ZFC](../YesMetaZFC/Model/SmallGraph/ZFC.lean)：`sg_models_zfc`、`zfc_consistent` | 在 Lean 元层通过良基有根小图模双模拟取商，显式构造满足完整 ZFC 公理与公理模式的模型，无任何模型存在或一致性前提证明 `PureModel.theory` 一致。 |
| **完备布尔代数上的布尔值 ZFC 模型** | [Boolean/ZFC](../YesMetaZFC/Model/Boolean/ZFC.lean)：`bv_models_zfc`、`zfc_consistent` | 对任意完备布尔代数构造小图名称宇宙并核验全部 ZFC 公理及有限参数模式；由 Hilbert 六规则布尔值可靠性给出另一条 ZFC 一致性证明。 |
| **任意地模型的内部名称泛型商扩张** | [Forcing/Extension/Choice](../YesMetaZFC/Model/Forcing/Extension/Choice.lean)：`preserves_zfc_l`；[Truth](../YesMetaZFC/Model/Forcing/Truth/Truth.lean)：`forcing_truth_l` | 允许外部非良基地模型与非标准内部 $\omega$；在同 universe 层级构造带条件双模拟商模型，证明完整力迫真值定理及全部 $\mathrm{ZF}$ / $\mathrm{ZFC}$ 公理模式保持。 |
| **连续统假设（CH）在 ZFC 中的双侧独立性** | [Continuum/CH](../YesMetaZFC/Model/Forcing/Applications/Continuum/CH.lean)：`ch_model_l`；[NotCH](../YesMetaZFC/Model/Forcing/Applications/Continuum/NotCH.lean)：`not_ch_model_l`；[Independence](../YesMetaZFC/Model/Forcing/Applications/Continuum/Independence.lean)：`ch_independent_l`、`ch_consistency_l` | 结合小图模型的可数初等子模型、可数闭坍缩（得 $\mathrm{ZFC}+\mathrm{CH}$）与参数化 Cohen 力迫 $\mathrm{Add}(\omega,\omega_2)$（得 $\mathrm{ZFC}+\neg\mathrm{CH}$），在一阶 `Derives` 核中无额外假设证明 $\mathrm{ZFC} \nvdash \mathrm{CH}$ 且 $\mathrm{ZFC} \nvdash \neg\mathrm{CH}$。 |
| **选择公理（AC）在 ZF 中的双侧独立性** | [Cohen/NoChoice](../YesMetaZFC/Model/Forcing/Applications/Cohen/NoChoice.lean)：`ac_independent_l`、`zf_not_ac_model_l`、`cohen_no_choice_l` | 证明 Cohen 实数行族 $A$ 的相对序数可定义内模型 $\mathrm{HOD}(A) \models \mathrm{ZF}+\neg\mathrm{AC}$；结合原生小图 $\mathrm{ZFC}$ 模型，在一阶推导核中无额外假设证明 $\mathrm{ZF} \nvdash \mathrm{AC}$ 且 $\mathrm{ZF} \nvdash \neg\mathrm{AC}$。 |
| **超限支撑迭代保持 CCC、可数闭与 Properness** | [Recursion/Basic](../YesMetaZFC/Model/Forcing/Iteration/Recursion/Basic.lean)：`row_iteration_l`；[RecursionCCC](../YesMetaZFC/Model/Forcing/Iteration/FiniteSupport/RecursionCCC.lean)：`row_iteration_ccc_exists_l`；[Closed/Induction](../YesMetaZFC/Model/Forcing/Iteration/Closed/Induction.lean)：`row_iteration_closed_l`；[Proper/Preservation](../YesMetaZFC/Model/Forcing/Iteration/Proper/Preservation.lean)：`row_iteration_proper_l` | 在 $\mathrm{ZF}$ 内按任意内部序数长度超限递归构造有限/可数支撑迭代系统；在 $\mathrm{ZFC}$ 内证明有限支撑保持 CCC，并通过 $N[G] \prec H(\chi)[G]$ 提升与主前缀融合证明可数支撑全阶段保持可数闭与 Properness。 |
| **Martin 公理 $\mathrm{MA}_{\omega_1}$ 与真实 $\mathrm{NS}_{\omega_1}$ 陡峭性准备** | [Prep/MAExtension](../YesMetaZFC/SetTheory/Pmax/Prep/MAExtension.lean)：`ma_decided_forces_ma_l`；[LevyMAExtension](../YesMetaZFC/SetTheory/Pmax/Condition/LevyMAExtension.lean)：`co_levy_ma_extension_l`；[PreparationPrecipitous](../YesMetaZFC/SetTheory/Pmax/Condition/PreparationPrecipitous.lean)：`co_lcoll_precipitous_l` | 构造二步准备偏序 $\mathop{\mathrm{Coll}}\nolimits(\omega_1, <\eta) * \dot{R}$，证明扩张满足 $\mathrm{MA}_{\omega_1}$ 与 $2^\omega = \omega_2 = \eta$；当 $\eta$ 为 Woodin 基数时，由半适当反射与 $\omega$-c.c. 保持证明扩张的真实非平稳理想 $\mathrm{NS}_{\omega_1}$ 为陡峭理想（precipitous）。 |
| **可构造宇宙 $L \models \mathrm{ZFC}+\mathrm{GCH}$ 与 $\mathrm{HOD}$ 理论** | [GCH/Model](../YesMetaZFC/SetTheory/InnerModel/GCH/Model.lean)：`l_model_gch_l`；[HOD/BracketChoice](../YesMetaZFC/SetTheory/InnerModel/HOD/BracketChoice.lean)：`hb_model_zfc_l`；[Homogeneous/HOD](../YesMetaZFC/Model/Forcing/Homogeneous/HOD.lean)：`whom_hod_comparison_l` | 仅需背景模型满足 $\mathrm{ZF}$，证明其内部 Jensen 可构造宇宙 $L \models \mathrm{ZFC}+\mathrm{GCH}$、$\mathrm{HOD}[A] \models \mathrm{ZFC}$、$\mathrm{HOD}(A) \models \mathrm{ZF}$，以及弱齐性 $\mathrm{OD}$ 力迫下的包含比较 $\mathrm{HOD}^{\mathcal{M}[U]} \subseteq e[\mathrm{HOD}^{\mathcal{M}}]$。 |
| **纯 $\mathrm{ZF}$ 下的 Suslin 定理与完美集定理** | [`suslin_l`](../YesMetaZFC/SetTheory/Descriptive/Analytic/Suslin.lean)、[`an_perfect_l`](../YesMetaZFC/SetTheory/Descriptive/Topology/Analytic.lean)、[`borel_perfect_l`](../YesMetaZFC/SetTheory/Descriptive/Topology/Analytic.lean)、[`projective_strict_l`](../YesMetaZFC/SetTheory/Descriptive/Projective/Strict.lean) | 无需 $\mathrm{AC}_\omega$ 或 $\omega_1$ 正则性，在任意 $\mathrm{ZF}$ 模型内部证明不交解析集的 Borel 分离、$\Delta^1_1 = \mathrm{Borel}$（Suslin 定理）、解析集与有码 Borel 集的完美集二分定理，以及射影层级沿内部 $\omega$ 的严格增长。 |
| **$\omega$ 个 Woodin 及其上一个可测基数推出 $A\in\Gamma^\infty\Rightarrow L(A,\mathbb R)\models\mathrm{AD}^+ + \mathrm{DC}$** | [LRealPlus](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LRealPlus.lean) 中的 `wd_ub_lar_ad_plus_dc_d`、`wd_gamma_lar_ad_plus_dc_l` 和 `wd_lr_ad_plus_dc_d` | 使用原 `ZFCWoodinMeasurable`。[ZF 中的闭句等价](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LarPlus.lean) 将原 AD⁺ 推导加强为含完整 DC 的联合推导。逐坐标版本为 `wd_tc_lar_ad_plus_dc_d`，单阶段版本为 [`wd_bounded_lar_ad_plus_dc_d`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/BoundedPlus.lean) |
| **$L(A,\mathbb R)$ 中完整 DC 的精确背景条件** | [`lar_dc_internal_d`、`lar_dc_d`](../YesMetaZFC/SetTheory/InnerModel/Relative/LarDC.lean) 和 [`dcr_iff_lar_dc_d`](../YesMetaZFC/SetTheory/InnerModel/Relative/LarDCExact.lean) | ZF 中逐个参数证明内部 $\mathrm{DC}_{\mathbb R}$ 与 DC 等价。背景的 $\mathrm{DC}_{\mathbb R}$ 等价于对全部实数集 $A$ 同时有 $L(A,\mathbb R)\models\mathrm{DC}$，所以 ZFC 即可推出后一结论 |
| **$\omega$ 个 Woodin 及其上一个可测基数推出 $A\in\Gamma^\infty\Rightarrow L(A,\mathbb R)\models\mathrm{AD}$** | [Determinacy/LReal](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean) 中的 `wd_ub_lar_ad_d`、`wd_gamma_lar_ad_l`、`wd_lr_ad_l` | 在 ZFC 上加入一个大基数闭句，即可推导所有内部泛 Baire 谓词的相对决定性。允许外部非良基模型。空谓词恢复 $L(\mathbb R)\models\mathrm{AD}$。 |
| **双平稳塔、实数 Sharp（$\mathbb{R}^\#$）与 $L(\mathbb{R})$ 测度树表示** | [Stationary/FullP](../YesMetaZFC/SetTheory/Stationary/FullP.lean)：`fe_extension_p_l`；[SingleTowerWellFounded](../YesMetaZFC/SetTheory/Stationary/SingleTowerWellFounded.lean)：`ct_quotient_wf_l`；[CountableSharpMeasuredTrees](../YesMetaZFC/SetTheory/Stationary/CountableSharpMeasuredTrees.lean)：`cr_sharp_measured_trees_l` | 形式化完整 $\mathcal{P}(X)$ 全平稳塔与可数平稳塔、Jónsson 反射、SH14 双层公平调度捕获与对称坍缩 club 比较 $B_N = A_H^\#$。测度树的构造使用序列上方可测基数 $m$ 的 `Acc M.mem m`，给出 $\mathbb{R}^\#$ 及任意 $A \in \mathcal{P}(\mathbb{R}) \cap L(\mathbb{R})$ 的共用完备测度池互补树表示。 |
| **Woodin $\mathbb{P}_{\max}$ 扩张：$L(\mathbb{R})[G] = L(\mathcal{P}(\omega_1)) \models \mathrm{ZFC} + \psi_{\mathrm{AC}}$** | [Closure/CriticalPairedAxiom](../YesMetaZFC/SetTheory/Pmax/Closure/CriticalPairedAxiom.lean)：`co_pmax_canonical_lr_l`；[PowersetExtension](../YesMetaZFC/SetTheory/Pmax/Closure/PowersetExtension.lean)：`co_pmax_powerset_lr_l`；[ExtensionChoice](../YesMetaZFC/SetTheory/Pmax/Closure/ExtensionChoice.lean)：`co_pmax_zfc_lr_l` | 在外部良基 $\mathrm{ZFC}$ 背景及 Woodin 极限 $\Lambda < \text{可测 } m$ 下，$L(\mathbb{R})$ 的 $\mathbb{P}_{\max}$ 偏序可数闭、无新实数、保持 $\omega_1$ 与 $HC$，泛型理想精确等于真实 $\mathrm{NS}_{\omega_1}$，成立 $\psi_{\mathrm{AC}}$，且 $L(\mathbb{R})[G] = L(\mathcal{P}(\omega_1)) \models \mathrm{ZFC}$。 |
| **含任意 $A \in L(\mathbb{R})$ 与 $\mathrm{NS}_{\omega_1}$ 谓词的 $\mathbb{P}_{\max}$ $\Pi_2$-最大性** | [Closure/WitnessForced](../YesMetaZFC/SetTheory/Pmax/Closure/WitnessForced.lean)：`co_pmax_max_l`、`co_pmax_max_local_l`；[WitnessMaximality](../YesMetaZFC/SetTheory/Pmax/Closure/WitnessMaximality.lean)：`co_pmax_max_forced_l` | 同上前提下，对任意 $A_0 \in \mathcal{P}(\mathbb{R}) \cap L(\mathbb{R})$ 及秩低于 $\Lambda$ 的力迫偏序，若某非零条件在互补树解释下迫使 $\langle H(\omega_2), \in, \mathrm{NS}_{\omega_1}, A^H \rangle$ 的 $\Pi_2$ 见证矩阵，则每个 $L(\mathbb{R})[G]$ 均相对于自身 $\mathrm{NS}_{\omega_1}$ 与 $j(A_0)$ 实现该 $\Pi_2$ 真值。 |
| **Woodin $\Omega$-逻辑：非紧致性、力迫保持与真类 Woodin 基数下的力迫不变性** | [OmegaLogic/Noncompactness](../YesMetaZFC/Model/SetTheory/OmegaLogic/Noncompactness.lean)：`ol_noncompact_l`；[Preservation](../YesMetaZFC/Model/SetTheory/OmegaLogic/Preservation.lean)：`ol_valid_forces_l`、`ol_valid_extension_l`；[ForcingTheorem](../YesMetaZFC/Model/SetTheory/OmegaLogic/ForcingTheorem.lean)：`ol_from_forces_l`、`ol_forcing_l` | 在任意 $\mathrm{ZF}$ 地模型中证明 $\Omega$-后承的内部非紧致性与任意集合力迫下的向上保持；在满足 $\mathrm{ZFC}$ + 内部真类个 Woodin 基数的任意模型中，由 Woodin 高度全平稳塔吸收与坍塌证明 $\Omega$-后承的**集合力迫不变性定理**。 |
| **Gitman–Hamkins 复宇宙存在定理、类塌缩反证与复复宇宙自观察模型** | [Multiverse/Existence](../YesMetaZFC/Model/SetTheory/Multiverse/Existence.lean)：`gh_model_exists_l`；[ClassForcingObstruction](../YesMetaZFC/Model/SetTheory/Multiverse/ClassForcingObstruction.lean)：`mv_collapse_bad_poset_l`；[IteratedExistence](../YesMetaZFC/Model/SetTheory/Multiverse/IteratedExistence.lean)：`mm_model_exists_l` | 在 $\mathrm{ZFC}$ 一致性下证明外部可数可计算饱和 $\mathrm{ZFC}$ 世界族满足全部八条 Gitman–Hamkins 复宇宙公理；证明无保 $\mathrm{ZFC}$ 限制的可定义类塌缩破坏 $\mathcal{P}(\omega)$（故字面版复宇宙/复复宇宙无模型），并在补齐保 $\mathrm{ZFC}$ 限制后构造固定标准系统的**自观察复复宇宙模型**。 |
| **纯隶属语言 ZFC 的 Rosser、D1–D3、Löb、哥二与 Tarski 定理** | [PureRosserComplete](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureRosserComplete.lean)：`PureRosser.independent`；[PureProvability](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureProvability.lean)；[PureLoeb](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureLoeb.lean)；[PureSecondIncompleteness](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureSecondIncompleteness.lean)；[PureTarski](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureTarski.lean) | 在纯隶属语言 `PureModel.theory` 上无假设证明 D1–D3 与 Löb 定理；在 ZFC 一致性下证明 Rosser 双侧独立句与哥德尔第二不完备定理；用纯公式自身完整 AST 编码证明带参数不动点引理及句法/语义版 Tarski 真不可定义性。 |

---

## 2. 力迫法、超限支撑迭代、Proper 力迫、理想与 MA_ω₁

详见 [力迫模块导览](../YesMetaZFC/Model/Forcing/README.md)、[超限支撑迭代专题说明](../YesMetaZFC/Model/Forcing/ITERATION.md) 与 [理想与陡峭理想导览](../YesMetaZFC/SetTheory/Ideal/README.md)。

### 2.1 内部名称、规范代表与两步力迫

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **内部混合、最大值原理与全局公理力迫** | [Maximum/Bounded](../YesMetaZFC/Model/Forcing/Maximum/Bounded.lean)：`maximum_l`；[Reflection/Criterion](../YesMetaZFC/Model/Forcing/Reflection/Criterion.lean)：`forces_zf_l`、`forces_zfc_l` | ZFC 下存在一个混合名称，在全部非零条件上实现存在量词的力迫。ZF 下可用下文的 `unique_maximum_l` 处理各非零条件均迫使存在唯一的情形。ZF 与 ZFC 的公理及模式分别在相应理论强度下由顶条件迫使。 |
| **ZF 强度的全局泛型力迫判据** | [Reflection/Criterion](../YesMetaZFC/Model/Forcing/Reflection/Criterion.lean)：`forces_of_generics_l`；[TwoStep/Names/Forcing](../YesMetaZFC/Model/Forcing/TwoStep/Names/Forcing.lean)：`curry_forces_name_l` | 在 $\mathrm{ZF}$ 下同时反射模型公式与名称参数，将“对所有泛型滤子成立”转化为全局力迫证书；已用于规范配对与二步名称性验证。 |
| **内部累积层级与全局等价类的规范名称** | [CumulativeRank](../YesMetaZFC/SetTheory/CumulativeRank.lean)：`ZF.v_cover_l`；[CumulativeSelection](../YesMetaZFC/SetTheory/CumulativeSelection.lean)：`ZF.v_min_exists_l`；[Maximum/Normal](../YesMetaZFC/Model/Forcing/Maximum/Normal.lean)：`norm_name_exists_l` | 在 $\mathrm{ZF}$ 内构造覆盖全宇宙的累积层级 $V_\alpha$，从最早出现层的候选集中取得全局力迫等号类的唯一规范名称（带幂等证书）。 |
| **ZF 唯一见证混合与确定性 Cohen 后继** | [Maximum/Unique](../YesMetaZFC/Model/Forcing/Maximum/Unique.lean)：`unique_maximum_l`；[Cohen/Names](../YesMetaZFC/Model/Forcing/Applications/Cohen/Names.lean)：`cohen_names_l`；[Cohen/Successor](../YesMetaZFC/Model/Forcing/Applications/Cohen/Successor.lean)：`row_cohen_unique_l` | 对满足存在唯一性的公式，在 $\mathrm{ZF}$ 内通过有界局部见证池混合出唯一规范名称；使完整 Cohen 名称三元组与坐标后继偏序由一阶公式唯一确定。 |
| **两步泛型分解与阶段完全嵌入** | [TwoStep/Generic/Composition](../YesMetaZFC/Model/Forcing/TwoStep/Generic/Composition.lean)：`two_step_compose_l`；[TwoStep/Embedding](../YesMetaZFC/Model/Forcing/TwoStep/Embedding.lean)：`two_step_embed_l` | 实现两阶段泛型滤子的双向分解与精确恢复；由顶名称构造阶段完全嵌入图，并证明极大反链保持、恒等嵌入与复合律。 |
| **全局参数化 Cohen 后继步** | [Cohen/TwoStep](../YesMetaZFC/Model/Forcing/Applications/Cohen/TwoStep.lean)：`cohen_step_l` | 对任意添加量名称一次性装配全局条件集、序关系、顶名称与阶段完全嵌入；每个泛型解释均具备 CCC、基数保持与指定基数的新实数族。 |
| **阶段名称搬运、原子保持与扩张嵌入** | [`stage_nmap_l`](../YesMetaZFC/Model/Forcing/Stage/Names.lean)、[`stage_nmap_comp_l`](../YesMetaZFC/Model/Forcing/Stage/Names.lean)、[`stage_nmap_id_l`](../YesMetaZFC/Model/Forcing/Stage/Names.lean)、[`nmap_eq_l`](../YesMetaZFC/Model/Forcing/Stage/Atomic/Pull.lean)、[`nmap_mem_force_l`](../YesMetaZFC/Model/Forcing/Stage/Atomic/Basic.lean)、[`stage_extension_l`](../YesMetaZFC/Model/Forcing/Stage/Extension.lean) | 在 $\mathrm{ZF}$ 内证明沿完全嵌入搬运名称的递归图存在唯一性与严格复合律；证明完全嵌入双向保持等号与隶属力迫，自动回拉泛型并构造扩张间的隶属满覆盖单射。 |
| **二步名称转换、双重求值与关系规范化** | [TwoStep/Names/Interpretation](../YesMetaZFC/Model/Forcing/TwoStep/Names/Interpretation.lean)：`two_step_name_l`、`curry_val_entry_l`；[Valuation](../YesMetaZFC/Model/Forcing/TwoStep/Names/Valuation.lean)：`two_step_valuation_l`；[OrderCongruence](../YesMetaZFC/Model/Forcing/Truth/OrderCongruence.lean)：`forces_order_l` | 在 $\mathrm{ZF}$ 内构造二步名称向第一阶段扩张内第二阶段名称的唯一转换及双重求值递归；证明删除第二阶段关系域外条目不改变任何公式的力迫。 |
| **单次二步扩张与分步双重扩张同构** | [TwoStep/Names/Isomorphism](../YesMetaZFC/Model/Forcing/TwoStep/Names/Isomorphism.lean)：`two_step_iso_l`；[TwoStep/Flatten/Value](../YesMetaZFC/Model/Forcing/TwoStep/Flatten/Value.lean)：`flat_value_l` | 在 $\mathrm{ZF}$ 内通过三层条目递归将任意第二阶段名称摊平为二步名称并还原求值，构造单次二步扩张 $\mathcal{M}[G * H]$ 与分步扩张 $\mathcal{M}[G][H]$ 的隶属同构双射。 |

### 2.2 任意内部长度支撑迭代、CCC 保持与可数闭保持

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **支撑迭代的坐标后继与跨阶段投影拼接** | [Iteration/Stage/Basic](../YesMetaZFC/Model/Forcing/Iteration/Stage/Basic.lean)：`row_zero_l`、`row_successor_l`；[Condition/Projection](../YesMetaZFC/Model/Forcing/Iteration/Condition/Projection.lean)：`Row_link_d`、`row_link_comp_l`；[Condition/Splice](../YesMetaZFC/Model/Forcing/Iteration/Condition/Splice.lean)：`row_splice_supp_l` | 以部分函数统一表示零阶段与任意名称后继，保持旧条件完全嵌入、公共顶与精确前缀；构造单调限制投影与保留原尾部的加强拼接（有限/可数支撑拼接仅需 $\mathrm{ZF}$）。 |
| **模型内阶段序列的有限/可数支撑极限** | [Iteration/Limit/Basic](../YesMetaZFC/Model/Forcing/Iteration/Limit/Basic.lean)：`row_limit_l`、`row_system_limit_l`；[Stage/SystemSuccessor](../YesMetaZFC/Model/Forcing/Iteration/Stage/SystemSuccessor.lean)：`row_system_successor_l` | 从模型内部阶段序列构造有限或可数支撑极限偏序、各旧阶段的完全嵌入与保留尾部的条件加强；极限写回序列后可继续追加名称后继。 |
| **后继与极限偏序的确定性唯一构造** | [Maximum/UniqueRules](../YesMetaZFC/Model/Forcing/Maximum/UniqueRules.lean)：`name_hull_exists_l`；[Stage/Next](../YesMetaZFC/Model/Forcing/Iteration/Stage/Next.lean)：`row_next_unique_l`；[Limit/Syntax](../YesMetaZFC/Model/Forcing/Iteration/Limit/Syntax.lean)：`row_limit_unique_l` | 给定具体名称输入后，最小混合闭名称库、二步偏序、坐标后继与支撑极限对象均由一阶公式唯一确定。 |
| **任意内部序数长度的完整支撑迭代** | [Iteration/Recursion/Basic](../YesMetaZFC/Model/Forcing/Iteration/Recursion/Basic.lean)：`row_iteration_l`、`row_iteration_unique_l`、`row_iteration_step_l`、`cohen_iteration_l` | 给定可读取全部历史的一阶后继规则，在 $\mathrm{ZF}$ 内按超限递归构造任意内部序数长度的有限/可数支撑迭代系统，证明字面唯一性、前缀方程及参数化 Cohen 实例。 |
| **有限支撑直接并与 CCC 迭代保持** | [FiniteSupport/DirectUnion](../YesMetaZFC/Model/Forcing/Iteration/FiniteSupport/DirectUnion.lean)：`row_limit_union_l`；[RecursionCCC](../YesMetaZFC/Model/Forcing/Iteration/FiniteSupport/RecursionCCC.lean)：`row_iteration_ccc_exists_l`；[Cohen/FiniteSupport](../YesMetaZFC/Model/Forcing/Applications/Cohen/FiniteSupport.lean)：`cohen_iteration_ccc_l` | 在 $\mathrm{ZF}$ 内刻画非空阶段系统的有限支撑直接并；在 $\mathrm{ZFC}$ 内证明二步与有限支撑极限的 CCC 保持，由内部超限归纳装配全阶段 CCC（含参数化 Cohen 迭代实例）。 |
| **可数闭二步与坐标后继保持** | [TwoStep/Closed](../YesMetaZFC/Model/Forcing/TwoStep/Closed.lean)：`two_step_chain_bound_l`、`two_step_closed_l`；[Iteration/Closed/Successor](../YesMetaZFC/Model/Forcing/Iteration/Closed/Successor.lean)：`row_next_chain_bound_l`、`row_next_closed_l` | 对模型内部的下降条件链构造公共下界，并原样保留已压住整条链的指定前缀；从被迫可数闭性与名称链导出后继阶段的可数闭性。 |
| **完整可数支撑迭代的可数闭保持** | [Iteration/Closed/Induction](../YesMetaZFC/Model/Forcing/Iteration/Closed/Induction.lean)：`row_cl_induction_l`、`row_iteration_closed_l`、`row_iteration_closed_exists_l` | 通过链支撑并的有界/共尾分情况分析与相容前缀融合构造任意极限阶段下界，由一阶公式超限归纳证明全阶段可数闭性与完整区间保持。 |
| **参数化可数闭坍缩迭代与序列反射** | [Collapse/Iteration](../YesMetaZFC/Model/Forcing/Collapse/Iteration.lean)：`collapse_two_step_closed_l`、`row_collapse_closed_l`、`collapse_iteration_closed_l`、`collapse_iteration_preserves_l` | 由两组集合参数与内部长度直接构造可数支撑坍缩迭代；各阶段泛型扩张均满足 $\mathrm{ZFC}$，且不增加新实数、旧目标上的 $\omega$-函数或旧集合的新可数子集。 |

### 2.3 内部反射、初等子模型与 Proper 迭代保持

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **Lévy 有限公式反射** | [SetTheory/LevyReflection](../YesMetaZFC/Model/SetTheory/LevyReflection.lean)：`ZF.lr_finite_l`、`ZF.lr_reflect_l` | 在纯 $\mathrm{ZF}$ 中构造包含任意给定集合的累积层 $V_\alpha$，同时对层内全部参数赋值反射给定的有限公式族（无需额外反射公理或选择公理）。 |
| **内部集合结构编码与递归满足关系** | [`smdl_satisfaction_l`](../YesMetaZFC/Model/SetTheory/Internal/Theory.lean)、[`source_satisfaction_l`](../YesMetaZFC/Model/SetTheory/Internal/FiniteSource.lean)、[`scode_numbering_l`](../YesMetaZFC/Model/SetTheory/Internal/Countable.lean) | 在 $\mathrm{ZF}$ 内构造集合结构码、全体内部有限指令公式码、到内部 $\omega$ 的规范单射编号及完整递归真值表，并支持宿主 AST 公式的自动编译。 |
| **内部 Skolem 闭包与可数初等子模型** | [Reflection/RankSkolem](../YesMetaZFC/Model/SetTheory/Reflection/RankSkolem.lean)：`ssk_hull_l`；[Embedding/ElementaryTrace](../YesMetaZFC/Model/SetTheory/Embedding/ElementaryTrace.lean)：`selem_hull_l`；[Internal/TarskiVaught](../YesMetaZFC/Model/SetTheory/Internal/TarskiVaught.lean)：`selem_iff_tv_l` | 在 $\mathrm{ZF}$ 下证明内部 Tarski–Vaught 判据；在 $\mathrm{ZFC}$ 下构造包含任意内部可数种子的可数初等子模型（保持全体内部公式码与完整内部赋值）。 |
| **可定义类上的内部依赖选择** | [SetTheory/ClassChoice](../YesMetaZFC/Model/SetTheory/ClassChoice.lean)：`class_indexed_choice_l` | 在 $\mathrm{ZFC}$ 中利用反射见证闭包构造秩界，再结合集合选择与内部 $\omega$ 归纳生成类关系上的 $\omega$-选择序列（无需全局选择公理）。 |
| **内部主条件、CCC 与可数闭的 Properness** | [Proper/Basic](../YesMetaZFC/Model/Forcing/Proper/Basic.lean)：`ccc_proper_l`、`proper_mstr_l`；[Closed/Proper](../YesMetaZFC/Model/Forcing/Closed/Proper.lean)：`closed_proper_l`；[Cohen/Proper](../YesMetaZFC/Model/Forcing/Applications/Cohen/Proper.lean)：`cohen_names_proper_l` | 构造可数主条件 club，证明任意 CCC 偏序与任意可数闭预序均满足 Properness，并为参数化 Cohen 名称与坍缩规则提供全局 Properness 证书。 |
| **全内部 $N[G] \prec X[G]$ 初等提升与 $H(\chi)$ 对应** | [Proper/Generic/ElementaryHull](../YesMetaZFC/Model/Forcing/Proper/Generic/ElementaryHull.lean)：`ng_elementary_hull_l`；[Hereditary/Hull](../YesMetaZFC/Model/Forcing/Proper/Hereditary/Hull.lean)：`ng_hchi_hull_l`；[TwoStep/Proper/Decomposition](../YesMetaZFC/Model/Forcing/TwoStep/Proper/Decomposition.lean)：`two_step_master_iff_l`；[Family/Basic](../YesMetaZFC/Model/Forcing/Proper/Family/Basic.lean)：`ng_family_hull_l` | 从 Properness 与可数种子自动构造传递集 $X$、初等子模型 $N \prec X$ 及主加强 $q$ 实现 $N[G] \prec X[G]$；证明二步主条件分解，并构造同一可数 $N$ 支持全部成员阶段的 $N[G] \prec H(\chi)[G]$ 提升。 |
| **商名称投影、固定前缀见证与可数支撑前缀融合** | [Iteration/Names/ProjectionName](../YesMetaZFC/Model/Forcing/Iteration/Names/ProjectionName.lean)：`row_project_name_l`；[Witness](../YesMetaZFC/Model/Forcing/Iteration/Names/Witness.lean)：`row_next_represent_l`、`row_next_witness_l`；[Fusion/Basic](../YesMetaZFC/Model/Forcing/Iteration/Fusion/Basic.lean)：`row_fusion_l`；[Thread/Master](../YesMetaZFC/Model/Forcing/Iteration/Proper/Thread/Master.lean)：`row_pr_master_fusion_l` | ZF 下构造前缀商名称，给定坐标名称时由 `row_next_represent_l` 保留指定前缀。ZFC 下由 `row_next_witness_l` 选择使正文成立的名称，`row_fusion_l` 构造可数共尾前缀族的唯一融合条件，`row_pr_master_fusion_l` 沿共尾于 $\sup(N\cap\beta)$ 的阶段列构造极限主条件。 |
| **任意内部长度全阶段 Proper 保持与可数覆盖定理** | [Proper/Induction](../YesMetaZFC/Model/Forcing/Iteration/Proper/Induction.lean)：`row_iteration_pr_l`；[Proper/Preservation](../YesMetaZFC/Model/Forcing/Iteration/Proper/Preservation.lean)：`row_iteration_proper_l`；[CoverValue](../YesMetaZFC/Model/Forcing/Proper/Preservation/CoverValue.lean)：`proper_set_cover_l`；[Proper/Extension](../YesMetaZFC/Model/Forcing/Iteration/Proper/Extension.lean)：`row_iteration_preserves_l` | 由一阶公式超限归纳统一零、后继与极限阶段，证明**可数支撑迭代全阶段保持 Properness**；导出旧集合新可数子集的旧可数覆盖、可数性反射、$\omega_1$ 保持及 $\mathop{\mathrm{cf}}\nolimits(\alpha)=\omega$ 双向保持。 |

### 2.4 闭无界集、非平稳理想、陡峭理想（Precipitous Ideals）与 $\mathrm{MA}_{\omega_1}$

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **闭无界集、对角交、非平稳理想与 Fodor 引理** | [Ideal/ClubIntersection](../YesMetaZFC/SetTheory/Ideal/ClubIntersection.lean)：`oc_diagonal_club_l`、`oc_small_inter_club_l`；[Nonstationary](../YesMetaZFC/SetTheory/Ideal/Nonstationary.lean)：`ns_is_ideal_l`、`ns_complete_l`、`ns_normal_l`、`ns_omega_one_l` | 对正则不可数 $\kappa$，ZF 给出已指定的闭无界集列的小交与对角交，并证明 $\mathrm{NS}_\kappa$ 是真理想。ZFC 给出 $\kappa$-完备性及正规性（Fodor 引理），也给出 $\omega_1$ 上的实例。 |
| **Proper / 可数闭力迫保持平稳集与 $\omega$-c.c. 下生成理想** | [Ideal/ProperStationary](../YesMetaZFC/SetTheory/Ideal/ProperStationary.lean)：`proper_stationary_l`、`proper_ns_trace_l`、`closed_stationary_l`；[CCCClub](../YesMetaZFC/SetTheory/Ideal/CCCClub.lean)：`ccc_club_ground_l`、`ccc_ns_generated_l` | 在 ZFC 下证明 Proper 与可数闭力迫保持旧平稳集及 $\mathrm{NS}$ 旧迹；证明 $\omega$-c.c. 扩张中每个新闭无界集包含地面闭无界子集，故新 $\mathrm{NS}_{\omega_1}$ 恰由地面 $\mathrm{NS}_{\omega_1}$ 生成。 |
| **陡峭理想、泛型超幂良基等价与 $\omega$-c.c. 保持** | [Ideal/GenericUltrapower](../YesMetaZFC/SetTheory/Ideal/GenericUltrapower.lean)：`id_precipitous_iff_ultrapower_wf_l`；[CCCPrecipitous](../YesMetaZFC/SetTheory/Ideal/CCCPrecipitous.lean)：`ccc_preserves_precipitous_l`、`ccc_ns_precipitous_l`、`cohen_measurable_precipitous_l` | 在 ZFC 下建立分割序列无空分支与泛型超幂内部良基性的双向等价；证明 $\omega$-c.c. 力迫保持陡峭性与 $\mathrm{NS}_{\omega_1}$ 陡峭性，并给出可测基数添加 Cohen 实数的实例。 |
| **二步 Lévy 坍缩 + 有限支撑簿记迭代迫使 $\mathrm{MA}_{\omega_1}$** | [Prep/LevyCollapse](../YesMetaZFC/SetTheory/Pmax/Prep/LevyCollapse.lean)；[MABookkeeping](../YesMetaZFC/SetTheory/Pmax/Prep/MABookkeeping.lean)；[MAExtension](../YesMetaZFC/SetTheory/Pmax/Prep/MAExtension.lean)：`ma_decided_forces_ma_l`；[LevyMAExtension](../YesMetaZFC/SetTheory/Pmax/Condition/LevyMAExtension.lean)：`co_levy_ma_extension_l` | 对不可达/Woodin $\eta$，先以 $\mathop{\mathrm{Coll}}\nolimits(\omega_1, <\eta)$ 坍缩使 $\eta = \omega_2$，再沿长度 $\eta$ 的有限支撑 $\omega$-c.c. 迭代处理所有小偏序稠密任务，证得扩张满足 $\mathrm{MA}_{\omega_1}$ 且 $2^\omega = \omega_2 = \eta$。 |
| **Woodin 半适当反射与真实 $\mathrm{NS}_{\omega_1}$ 陡峭性** | [Prep/Semiproper](../YesMetaZFC/SetTheory/Pmax/Prep/Semiproper.lean)；[WoodinSemiproperClub](../YesMetaZFC/SetTheory/Pmax/Prep/WoodinSemiproperClub.lean)；[Condition/PreparationPrecipitous](../YesMetaZFC/SetTheory/Pmax/Condition/PreparationPrecipitous.lean)：`co_lcoll_precipitous_l` | 当 $\eta$ 为 Woodin 基数时，将 $\mathop{\mathrm{Coll}}\nolimits(\omega_1,<\eta)$ 中的分割列反射到中间阶段并取得半适当尾项，直接证明坍缩后及随后 $\mathrm{MA}_{\omega_1}$ 扩张中的**真实 $\mathrm{NS}_{\omega_1}$** 为陡峭理想。 |
| **Ulam 矩阵与几乎不交实数编码（Almost-Disjoint Coding）** | [Condition/UlamMatrix](../YesMetaZFC/SetTheory/Pmax/Condition/UlamMatrix.lean)；[AlmostDisjointCodingPoset](../YesMetaZFC/SetTheory/Pmax/Condition/AlmostDisjointCodingPoset.lean)；[AlmostDisjointCodingCCC](../YesMetaZFC/SetTheory/Pmax/Condition/AlmostDisjointCodingCCC.lean)；[AlmostDisjointCodingReal](../YesMetaZFC/SetTheory/Pmax/Condition/AlmostDisjointCodingReal.lean) | 在后继基数（特别地 $\omega_1$）上构造 Ulam 矩阵并导出不交平稳族行引理；构造几乎不交实数族与 $\omega$-c.c. 编码偏序，将 $\omega_1$ 子集编码进单个实数参数。 |
| **理想 Laver 力迫的可数近似与新鲜函数谱** | [一般定理](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Theorem.lean) 的 `fresh_d`、[密度零实例](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Answer.lean) 的 `question_7_18_d` | 任意 ZFC 地模型中，$J$ 为包含所有有限集的真理想时，$\operatorname{FRESH}(\mathrm{La}(J))=\{\omega\}$。给出逐条件力迫、任意泛型商中的结论及[原 ZFC 闭句推导](FRESH_FUNCTIONS.md)。 |
| **理想 Laver 泛型枝的可预测位置** | [位置分类](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Visibility.lean) 的 `observable_iff_l`、[实际泛型商](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Observation.lean) 的 `density_standard_cut_l` | 在外部可数、可计算饱和的 ZFC 地模型上先固定有限参数。可安排每个标准位置各有一条可定义旧预测器答准，所有非标准位置一律超过这些预测器的答案。见[语义边界](LAVER_NOVELTY.md)。 |
| **有限见证、完整一阶型与同时实现** | [逐条消息判据](../YesMetaZFC/Model/SetTheory/Multiverse/WindowSchedule.lean) 的 `read_iff_l`、[同型 Cohen 族](../YesMetaZFC/Model/Forcing/Applications/Cohen/SparseTable.lean) 的 `Coin.separate_and_pack_l` | ZF 模型中可读的无限消息由标记子列的内部编号刻画。对外部可数、可计算饱和的 ZFC 地模型，保持原自然数序的共存性精确等于尾相等，一次超幂可以同时实现所有消息。见[条件与证明](Clamps/FiniteToGlobal.zh.md)。 |
| **有限见证与终态歧义** | [期限分类](../YesMetaZFC/Model/SetTheory/Supertasks/TaskClassification.lean) 的 `non_borel_iff_l`、[取球](../YesMetaZFC/Model/SetTheory/Supertasks/UrnRelay.lean) 的 `Ambiguous_l.complete_l` | 普通自然数上的逐项有限任务。固定可编辑轮次后，只要两条相容日程就清空与否给出相反答案，每步至多一球替换即可实现全部解析问题。见[标准模型专题](Clamps/Supertasks/README.md)。 |
| **下密度的零端点** | [共同见证](../YesMetaZFC/Model/SetTheory/Supertasks/GammaEndpoint.lean) 的 `rational_endpoint_l`、[对偶端点](../YesMetaZFC/Model/SetTheory/Supertasks/GammaResidues.lean) 的 `dual_endpoint_l` | 以可吸收有序对等因子的指标类型表述。ZFC 中推出 $0<p<1/2$ 时两个密度基数均与零端点相等。见[量词和边界](Clamps/Supertasks/Gamma.zh.md)。 |
| **同一有限层级上的任意覆盖范围** | [完整分类](../YesMetaZFC/Model/SetTheory/Supertasks/GammaSpectrum.lean) 的 `classification_l`、[权限区间](../YesMetaZFC/Model/SetTheory/Supertasks/GammaWindow.lean) 的 `interval_l` | 可数参照列的共同覆盖子集可以精确实现任一含全部单点的向下封闭族。给定编辑位置和起点时，可实现的编号集构成[完整区间](Clamps/Supertasks/GammaWindow.zh.md)。 |
| **上多孔性的统一置换判据** | [有限集合表](../YesMetaZFC/Model/SetTheory/Supertasks/PorousFusion.lean) 的 `criterion_l`、[重排](../YesMetaZFC/Model/SetTheory/Supertasks/PorousReorder.lean) 的 `permutation_l` | Cantor 空间的向下闭族是可数个上多孔集的并，当且仅当一次统一重排使每个成员的连续段长度分别有界。见[问题 4.5 与证明](Clamps/Supertasks/UpperPorosity.zh.md)。 |
| **单侧到达界下的重排和** | [四类和集](../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalClassification.lean) 的 `classification_l`、[调和权重](../YesMetaZFC/Model/SetTheory/Supertasks/ArrivalCondensation.lean) 的 `harmonic_scale_l` | 原序收敛时，由两侧能否长期预留无界质量决定。见[重排和的分类](Clamps/Supertasks/Rearrangements.zh.md)。 |
| **Velleman 问题与固定段数的单点和集** | [有理项核心](../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Preservation.lean) 的 `velleman_l`、[Mathlib 实数版](../MathlibBridge/Velleman.lean) 的 `velleman_real_l` | 存在发散实级数，对全体保持收敛且能使某个发散级数收敛的置换，可达和恰为零。见[定义与证明](Clamps/Supertasks/Velleman.zh.md)。 |
| **直线截面的解析完全性** | [直线截面](../MathlibBridge/LineSection.lean) 的 `analytic_line_l`、[整集复杂度](../MathlibBridge/LineComplete.lean) 的 `complete_line_l` | 对 $c_0$ 中一条有理有限支撑级数，三段排列逐坐标可达整个线段，范数可达任意预设解析部分。整集可解析完全。见[固定全部隐藏坐标](Clamps/Supertasks/Line.zh.md)。 |
| **实 Hilbert 空间中解析完全的重排和集** | [通常重排](../MathlibBridge/HilbertRanges.lean) 的 `SumRange`、[实 ℓ² 总定理](../MathlibBridge/HilbertComplete.lean) 的 `non_borel_sum_range` | 原序收敛于零的级数对全部置换的范数和集可以解析完全、非 Borel。见[截面证明](Clamps/Supertasks/HilbertRange.zh.md)及[独立复验](Clamps/Supertasks/check_hilbert.py)。 |
| **固定有限上限与逐步增长上限的反转** | [轨迹跟踪](../MathlibBridge/Growing.lean) 的 `full_range_l`、[实数反转](../MathlibBridge/Riemann.lean) 的 `fixed_vs_growing_l` | 同一实级数对所有固定有限上限仅有和零，任何趋于无穷的正上限都可实现全体实数。见[量词与时表](Clamps/Supertasks/Growing.zh.md)。 |
| **共同保和的无界数阈值** | [共同保和](../MathlibBridge/CommonSums.lean) 的 `transport_iff_l`、[最小基数](../MathlibBridge/Bounding.lean) 的 `common_trichotomy_l` | 逐步正上限趋于无穷但相对项数的亏损无界时，保持同一指定重排和的最小反例族大小恰为 $\mathfrak b$。见[三个分支](Clamps/Supertasks/CommonSums.zh.md)。 |
| **同一目标的四种读出要求与反向问题** | [有限组和共同子列](../MathlibBridge/ProductCard.lean) 的 `four_levels_l` 与 `product_gap_l`、[预选排列族](../MathlibBridge/Dual.lean) 的 `dual_l` | 上述中间情形，有限组任意晚的共同回访临界值为 $\mathfrak d$，共同子列临界值为 $\mathfrak b$。在同一个合适的自由顺序下，预选排列族的最小大小交换这两个值。见[四层量词](Clamps/Supertasks/Products.zh.md)。 |
| **双信封的有限反转与无限配对** | [整数例子](../MathlibBridge/UnitGain.lean) 的 `reversal_l`、[路径判据](../MathlibBridge/FlowTable.lean) 的 `graph_series_l`、[圣彼得堡混合](../MathlibBridge/Petersburg.lean) 的 `petersburg_l` | 每个[有限截断](Clamps/Supertasks/Envelopes.zh.md)交换均差为零，每个固定金额最终给出局部收益一。一般[配对网络](Clamps/Supertasks/EnvelopePaths.zh.md)能否满足非负目标可用一条路径检验。 |
| **同一组概率原子的通用重排** | [任意目标](../MathlibBridge/Universal.lean) 的 `universal_l`、[段数分界](../MathlibBridge/LargeBlocks.lean) 的 `one_two_three_l`、[固定双信封模型](../MathlibBridge/Tagged.lean) 的 `all_targets_l` | 仅改变[固定原子的列举顺序](Clamps/Supertasks/Tagged.zh.md)即可实现一切项趋零发散实级数的 $\Lambda$ 和集。谈的是有序和，未赋予净差一个无条件期望。 |

---

## 3. 内模型、可容许集合计算、OD/HOD 与 EM 不可分辨元

详见 [内模型导览](../YesMetaZFC/SetTheory/InnerModel/README.md) 与 [EM 项模型与不可分辨集导览](../YesMetaZFC/Model/SetTheory/EM/README.md)。

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **Jensen $J$ 层级与可构造公理 $V=L$** | [Jensen/Constructibility](../YesMetaZFC/SetTheory/InnerModel/Jensen/Constructibility.lean)：`l_model_kpl_l`、`l_model_kpi_l`；[ZF/Model](../YesMetaZFC/SetTheory/InnerModel/Jensen/ZF/Model.lean)：`l_model_zfl_l` | 在 $\mathrm{KPi}$（$\mathrm{KP}$ + 完整公式隶属归纳）下构造 $J_\alpha$ 并类模型 $L \models \mathrm{KP} + V=L$；在 $\mathrm{ZF}$ 下结合 Lévy 反射证明 $L \models \mathrm{ZF} + V=L$。 |
| **集合计算 DSL（`setfn!`）与 $\Delta_1$ 可计算性等价** | [Tactic/DSL/SetFn](../YesMetaZFC/Tactic/DSL/SetFn.lean)；[Readback](../YesMetaZFC/SetTheory/InnerModel/Computation/Readback.lean)：`cd_equiv_l` | 提供 C 风格 `setfn!` 宏及 $\Delta_0$/$\Sigma_1$ 双向编译（仅需 $\mathrm{KP}$）；在 $\mathrm{KPi} + V=L$ 下证明互补 $\Sigma_1$ 正规形定义的 $\Delta_1$ 关系与总 $J$-搜索布尔程序双向等价。 |
| **$J_\alpha$ 层的统一局部 $\Sigma_1$ 良序与构造推导码** | [Order/Statement](../YesMetaZFC/SetTheory/InnerModel/Order/Statement.lean)：`jh_order_model_l`；[Uniform](../YesMetaZFC/SetTheory/InnerModel/Order/Uniform.lean)：`jh_local_sigma1_l`；[ProofCode/Coverage](../YesMetaZFC/SetTheory/InnerModel/ProofCode/Coverage.lean)：`pc_coded_iff_l` | 在 $\mathrm{KPi}$ 下构造同一无参数 $\Sigma_1$/$\Delta_1$ 公式，无需假设单层可容许即在每个非空 $J_\alpha$ 层内定义全局良序初段；另提供最小构造推导码全局良序。 |
| **Mostowski 传递坍塌、$\Sigma_1$ 凝聚与 $L \models \mathrm{ZFC}+\mathrm{GCH}$** | [Condensation/Size](../YesMetaZFC/SetTheory/InnerModel/Condensation/Size.lean)：`jc_bounded_condensation_l`；[GCH/Model](../YesMetaZFC/SetTheory/InnerModel/GCH/Model.lean)：`l_model_gch_l` | 在 $\mathrm{KPi}$ 下证明任意 $\Sigma_1$ 初等子结构坍缩为唯一 $J_\beta$ 层并给出高度单射 $\beta \hookrightarrow X$；在纯 $\mathrm{ZF}$ 背景下证明 $L \models \mathrm{ZFC} + \mathrm{GCH}$。 |
| **相对 Jensen 构造、规范 $L(\mathbb{R})$ 与良序种子选择** | [Relative/TruthSyntax](../YesMetaZFC/SetTheory/InnerModel/Relative/TruthSyntax.lean)：`lr_model_l`、`lr_model_zf_l`；[WellOrderedSeed](../YesMetaZFC/SetTheory/InnerModel/Relative/WellOrderedSeed.lean)：`la_wellordered_seed_choice_l` | 在 $\mathrm{ZF}$ 下构造以 $\mathrm{TC}(\{\mathbb{R}\})$ 起步的规范内模型 $L(\mathbb{R}) \models \mathrm{ZF}$（保留全部序数与实数）；当传递起层带序数单射时证明相对构造模型满足 $\mathrm{AC}$。 |
| **集合谓词的 Jensen 层级** | [PredicateHierarchy](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateHierarchy.lean) 中的 `ja_successor_l`、`ja_limit_l` 和 [`ja_model_zfc_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateModel.lean) | KPi 下逐层闭合谓词截取，在 ZF 背景下证明集合谓词的 Jensen 并类满足 ZFC。 |
| **Dodd–Jensen 核心模型、GCH 与覆盖** | [`dj_core_zfc_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoreUniverse.lean)、[`dj_core_zfc_gch_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoreGCH.lean)、[`dj_cover_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringTheorem.lean)、[`dj_singular_successor_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoveringSuccessor.lean) | ZFC 背景给出核心模型的 ZFC 证书。再假设 `¬ Im_measurable_d Z`，得到 GCH、不可数大小界的序数集覆盖和奇异基数处的后继计算。参阅[模型与前提对照](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/README.md)。 |
| **内部 $\mathrm{OD}/\mathrm{HOD}$、参数化 $\mathrm{HOD}[A]/\mathrm{HOD}(A)$ 与力迫比较** | [HOD/Definition](../YesMetaZFC/SetTheory/InnerModel/HOD/Definition.lean)：`hod_sigma_sat_l`；[BracketChoice](../YesMetaZFC/SetTheory/InnerModel/HOD/BracketChoice.lean)：`hb_model_zfc_l`；[Models](../YesMetaZFC/SetTheory/InnerModel/HOD/Models.lean)：`hp_model_zf_l`；[Homogeneous/HOD](../YesMetaZFC/Model/Forcing/Homogeneous/HOD.lean)：`whom_hod_comparison_l` | 在 $\mathrm{ZF}$ 下完成 $\mathrm{OD}/\mathrm{HOD}$ 的 $\Sigma_2$ 定义与全局良序，证明 $\mathrm{HOD}[A] \models \mathrm{ZFC}$、$\mathrm{HOD}(A) \models \mathrm{ZF}$，以及弱齐性 $\mathrm{OD}$（或 $\mathrm{OD}[A]$）力迫下的 $\mathrm{HOD}$ 恢复比较定理。 |
| **正规测度齐化、可测基数不可分辨集与 EM 蓝图模型** | [MeasureNormalization](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/MeasureNormalization.lean)；[FiniteRamsey](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/FiniteRamsey.lean)；[EM/Indiscernibles](../YesMetaZFC/Model/SetTheory/EM/Indiscernibles.lean)；[OrdinalRealization](../YesMetaZFC/Model/SetTheory/EM/OrdinalRealization.lean)：`bp_ordinal_family_l`；[ClubComparison](../YesMetaZFC/Model/SetTheory/EM/ClubComparison.lean) | 在 $\mathrm{ZF}+\mathrm{DC}$ 下从可测基数构造正规测度；在 $\mathrm{ZF}$ 下证明全体内部有限元数二色 Ramsey 齐化、全体内部公式同时齐化的测度一不可分辨集、无选择弱 Skolem EM 蓝图商及双 club 交集上的蓝图唯一性定理。 |

---

## 4. 大基数、迭代树与泛 Baire 谓词的决定性

总入口为 `YesMetaZFC.SetTheory.LargeCardinal`。参见[带谓词的证明](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/README.md)、[无参情形](LR_AD.md) 和[大基数模块导览](../YesMetaZFC/SetTheory/LargeCardinal/README.md)。

### 4.1 可数传递壳、Woodin 基数、短扩展器与内部超幂

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **可数传递壳、全内部初等嵌入与统一化壳** | [ElementaryTrace](../YesMetaZFC/Model/SetTheory/Embedding/ElementaryTrace.lean)：`selem_hull_collapse_l`；[UniformizationHull](../YesMetaZFC/Model/SetTheory/Internal/UniformizationHull.lean)：`h_uniform_hull_l`；[SeparationHull](../YesMetaZFC/Model/SetTheory/Internal/SeparationHull.lean)：`v_separation_hull_l` | 在 $\mathrm{ZFC}$ 中从可数种子自动选择正则 $H(\chi)$，构造同时具备全部内部代码分离、收集与统一化的可数传递模型及返回初等嵌入。 |
| **Woodin 基数定义与下方可测基数无界** | [WoodinInitial](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean)；[SourceProjection](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/SourceProjection.lean)：`woodin_measurable_above_l` | 以全内部公式码定义带谓词初等嵌入与 $A$-strong Woodin 基数；在 $\mathrm{ZF}$ 中从 Woodin 定义导出 $\alpha < \kappa < \delta$ 上的非主 $\kappa$-完备超滤。 |
| **有限支撑测度族、源内相对 Łoś 与直接极限良基性** | [WoodinExtender](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinExtender.lean)：`woodin_components_l`、`woodin_wf_components_l`；[ReducedPower/Los](../YesMetaZFC/Model/SetTheory/ReducedPower/Los.lean)：`rp_los_assignment_l`；[Extender/WellFounded](../YesMetaZFC/SetTheory/LargeCardinal/Extender/WellFounded.lean)：`ep_limit_wf_l`；[DerivedLimit](../YesMetaZFC/SetTheory/LargeCardinal/Extender/DerivedLimit.lean)：`woodin_extender_l` | 在 $\mathrm{ZF}$ 中构造有限支撑协调测度族、约化幂商与定向系统直接极限；在 $\mathrm{ZF}+\mathrm{DC}$ 下由可数共同纤维排除内部下降链，证明短扩展器超幂直接极限良基并返回传递坍塌与关系因子。 |
| **通用短扩展器正规性、不可达支撑与最大强度证书** | [Extender/Overview](../YesMetaZFC/SetTheory/LargeCardinal/Extender/Overview.lean)；[WoodinExtender](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinExtender.lean)：`woodin_short_l`；[RawExactHistory](../YesMetaZFC/SetTheory/LargeCardinal/Extender/RawExactHistory.lean)：`Ex_strength_d`；[StrengthRank](../YesMetaZFC/SetTheory/LargeCardinal/Extender/StrengthRank.lean)：`Ex_strength_d.rank_l` | 在 $\mathrm{ZF}$ 中核验短扩展器的正规性、临界点种子与 $E(A) = j(A) \cap L^{<\omega}$ 识别；在 $\mathrm{ZFC}$ 中构造不可达最大强度 $L$ 的扩展器并证明强度沿初等图保持。 |

### 4.2 跨模型扩展器复制、迭代树与 nice $\omega$-树返回定理

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **跨模型扩展器施加、双映射复制与有界超幂一致性** | [CopyApplication](../YesMetaZFC/SetTheory/LargeCardinal/Extender/CopyApplication.lean)：`ep_copy_apply_l`、`ep_owned_copy_l`；[CopySuccessor](../YesMetaZFC/SetTheory/LargeCardinal/Extender/CopySuccessor.lean)：`ep_copy_successor_l`；[RankAgreement](../YesMetaZFC/SetTheory/LargeCardinal/Extender/RankAgreement.lean)：`it_ultra_rank_agree_l`；[SetCopy](../YesMetaZFC/SetTheory/LargeCardinal/Extender/SetCopy.lean)：`ep_set_copy_l` | 在 $\mathrm{ZFC}$ 中构造两侧源内部超幂及唯一初等复制映射 $\tau([a,f]) = [\sigma(a),\pi(f)]$；证明共享正则秩段时的超幂一致性及复制映射在小传递集上与 $\sigma$ 逐点一致。 |
| **嵌套源内部短扩展器与迭代树后继/极限延拓** | [`It_local_d.source_wf_l`](../YesMetaZFC/SetTheory/LargeCardinal/Extender/SourceLimit.lean)、[`it_root_l`](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/FrameUnion.lean)、[`it_fork_l`](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/Fork.lean)、[`it_wf_branch_extend_l`](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/Padding.lean) | 在嵌套施加源中为较小模型的内部短扩展器构造良基超幂与后继节点，形式化内部序数树序上的迭代树分叉与极限共尾良基枝延拓。 |
| **$P_n$ 全前驱递归、整树复制与 Neeman 定理 2.3 / 推论 2.4** | [Iteration/Descent](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/Descent.lean)：`pn_history_extend_l`、`it_pnice_no_drop_l`；[CopyTree](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/CopyTree.lean)：`Ic_row_d.copy_l`、`It_pnice_d.copyable_l`；[NiceReturn](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/NiceReturn.lean)：`it_copyable_return_l`；[Weak](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/Weak.lean)：`it_nice_weakly_iterable_l` | 由前驱历史构造 nice 树的整树复制。可复制的 $\omega$-树若有可数传递根及到真实秩段的初等图，则有共尾良基枝和同一根图的返回因子。弱可迭代性定理另给出实际 $\omega_1$ 上的获胜策略。 |

### 4.3 弹性类型、三阶段辅助闭博弈、双树决定性与 $L(A,\mathbb R)\models\mathrm{AD}$

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **后继秩层满足关系、弹性类型与局部不可分辨对** | [RankSatisfaction](../YesMetaZFC/Model/SetTheory/Reflection/RankSatisfaction.lean)：`ft_rank_satisfaction_l`；[WoodinTypeStep](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinTypeStep.lean)：`woodin_elastic_l`、`woodin_elastic_step_l`；[OneStep](../YesMetaZFC/SetTheory/LargeCardinal/Types/OneStep.lean)：`ee_one_step_l`；[LocalTypeTransportTuple](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/LocalTypeTransportTuple.lean)：`li_canonical_transport_l` | 在 $\mathrm{ZF}$ 中用 $V_{\nu+1}$ 精确表达 $V_\nu$ 全体内部公式满足关系并定义弹性类型（Neeman 3.13）；在 $\mathrm{ZFC}$ 中由 Woodin 基数构造弹性类型实例（3.22）与一步伸展（3.23），并建立局部不可分辨序数对的类型搬运。 |
| **三阶段辅助闭博弈与地面 / $\mathrm{Col}(\omega,\delta)$ 策略二择一** | [RoundNativeScope](../YesMetaZFC/SetTheory/LargeCardinal/Game/RoundNativeScope.lean)：`tg_game_l`、`Tg_game_d.determined_l`；[Corollary610](../YesMetaZFC/SetTheory/LargeCardinal/Game/Corollary610.lean)：`tg_lemma61_l`、`tg_corollary67_l`、`tg_corollary610_l` | 将集合字母表 Gale–Stewart 闭博弈决定性实例化至完整七规则辅助类型博弈，导出地面获胜策略与 $\mathrm{Col}(\omega,\delta)$ 泛型扩张获胜策略的精确二择一（Neeman 6.1, 6.7, 6.10）。 |
| **带谓词的双树决定性与实数吸收** | [滤子空间](../YesMetaZFC/SetTheory/Descriptive/FilterReading.lean)、[谓词返回](../YesMetaZFC/Model/Forcing/Ground/BaireReturn.lean)、[正负查询树](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean)、[正规尾迭代与反证](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/MeasuredCounterPayoff.lean) | 以泛 Baire 性质构造对称谓词名，两次识别 $A\cap\mathbb R^*[H]$。正规尾迭代把固定参数的最小坏码排除句送到高度超过测试壳的末模型。传回胜策，排除原反例。 |

---

## 5. 全平稳塔、可数平稳塔、实数 Sharp 与 L(ℝ) 测度树表示

详见 [平稳塔模块导览](../YesMetaZFC/SetTheory/Stationary/README.md) 与 [最大性证明 DAG（区域 R）](PMAX_DAG.md)。

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **完整 $\mathcal{P}(X)$ 全平稳塔、原始商 Łoś 与种子前驱识别** | [Stationary/FullTower](../YesMetaZFC/SetTheory/Stationary/FullTower.lean)；[FullProjection](../YesMetaZFC/SetTheory/Stationary/FullProjection.lean)；[FullTowerLos](../YesMetaZFC/SetTheory/Stationary/FullTowerLos.lean)；[FullTowerSeed](../YesMetaZFC/SetTheory/Stationary/FullTowerSeed.lean) | 在地模型内完整 $\mathcal{P}(X)$ 上建立平稳性、全上投影与支撑稠密性；对全部地面函数图取商，证明全部一阶公式的 Łoś 定理、原始商 $N \models \mathrm{ZFC}$ 以及低秩集合种子的成员等于 $J''X$。 |
| **完全 Jónsson 长链反射、固定点稠密与共同传递模型 $P$** | [Cardinals/FullyJonsson](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/FullyJonsson.lean)；[Stationary/FullFixedDense](../YesMetaZFC/SetTheory/Stationary/FullFixedDense.lean)；[FullP](../YesMetaZFC/SetTheory/Stationary/FullP.lean)：`fe_extension_p_l`；[FullPNames](../YesMetaZFC/SetTheory/Stationary/FullPNames.lean)：`fe_extension_bounded_l` | 由可测基数 $m$ 证明完全 Jónsson 点集测度为一且无界，导出 $J(m)=m$；在全塔泛型扩张内部构造高度为 $m$、覆盖地面 $V_m$ 与全部低秩泛型迹 $G \cap D$ 的传递 $\mathrm{ZFC}$ 模型 $P$ 及统一名字求值图。 |
| **单 Woodin 可数平稳塔良基性与 $\omega_1$ 塔高** | [Stationary/SingleTowerWellFounded](../YesMetaZFC/SetTheory/Stationary/SingleTowerWellFounded.lean)：`ct_quotient_wf_l`；[SingleTowerHeight](../YesMetaZFC/SetTheory/Stationary/SingleTowerHeight.lean)：`ct_height_l`；[SingleTowerReals](../YesMetaZFC/SetTheory/Stationary/SingleTowerReals.lean) | 对单个 Woodin 基数 $\delta$ 的下方可数平稳塔 $\mathbb{Q}_{<\delta}$，无需外加预饱和性输入，直接由可数列预稠密集的有界捕获排除原始商下降链，证明所有有界代表商良基、覆盖扩张全部实数且塔高恰为扩张的 $\omega_1$。 |
| **坏壳反射、SH14 双层公平调度捕获与下方塔直极限** | [Stationary/BadShellReflection](../YesMetaZFC/SetTheory/Stationary/BadShellReflection.lean)；[CaptureCondition](../YesMetaZFC/SetTheory/Stationary/CaptureCondition.lean)：`sh14_condition_l`；[CountableExtension](../YesMetaZFC/SetTheory/Stationary/CountableExtension.lean)：`fe_countable_generic_l`；[CountableRankCollapse](../YesMetaZFC/SetTheory/Stationary/CountableRankCollapse.lean)；[CountableRealUnion](../YesMetaZFC/SetTheory/Stationary/CountableRealUnion.lean)：`cr_rank_real_union_l` | 结合 Woodin 强目标坏壳反证与双层内部 $\omega$ 公平调度构造平稳捕获条件，在同一个 $P$ 内同时取得各低可数塔的真实地面泛型限制、初等因子系统、全秩传递 $\mathrm{ZFC}$ 坍塌与低塔扩张实数并等式。 |
| **共同传递模型中的对称实数并、EM 坍缩与 $B_N = A_H^\#$ 识别** | [Stationary/CountableLimitEM](../YesMetaZFC/SetTheory/Stationary/CountableLimitEM.lean)；[CountableSharpFinish](../YesMetaZFC/SetTheory/Stationary/CountableSharpFinish.lean)：`cr_sharp_finish_l`；[CountableSharpSH12](../YesMetaZFC/SetTheory/Stationary/CountableSharpSH12.lean)；[CountableSharpGoodClubInstance](../YesMetaZFC/SetTheory/Stationary/CountableSharpGoodClubInstance.lean)：`cr_good_club_exists_l` | 在 `Acc M.mem W` 等假设下，在共同外坍缩 $P[L]$ 内识别低塔实数并等于对称实数族 $A_H$，将两侧 $\lambda$ 长 EM 项模型坍缩为同一相对构造层 $L_\lambda(A_H)$，由不可分辨元 club 交集证明 $B_N = A_H^\#$ 并导出地面好壳 club。 |
| **$\mathbb{R}^\#$、任意 $A \in L(\mathbb{R})$ 及全套 HC 模板的共用测度池互补树** | [Stationary/CountableSharpInitialTrees](../YesMetaZFC/SetTheory/Stationary/CountableSharpInitialTrees.lean)：`cr_initial_signed_l`；[CountableSharpMeasuredTrees](../YesMetaZFC/SetTheory/Stationary/CountableSharpMeasuredTrees.lean)：`cr_sharp_measured_trees_l`；[CountableSharpTemplateTrees](../YesMetaZFC/SetTheory/Stationary/CountableSharpTemplateTrees.lean)：`cr_lr_template_trees_l`；[Demand/MeasureProjectionForcing](../YesMetaZFC/SetTheory/LargeCardinal/Demand/MeasureProjectionForcing.lean) | 给定递增的 Woodin 序列、首项 $\kappa$ 下方的 Woodin 基数 $\zeta<\delta<\kappa$、$\omega<\beta<\zeta$ 和序列上方满足 `Acc M.mem m` 的可测基数 $m$，结合吸收运行与下降序数测度生产，构造同时在 $\mathfrak{c}^+$ 与指定 $\beta$ 上完备的可数测度池及正负互补表示树；经带根 1-Lipschitz 规约同时覆盖任意 $A \in \mathcal{P}(\mathbb{R}) \cap L(\mathbb{R})$、非解析对角检验集与全部相对 HC 公式模板，并在小力迫扩张中保持互补覆盖（完成 Woodin 专著定理 2.13 的完整构造）。 |
| **Woodin 高度全平稳塔坍塌、小力迫吸收与不可达初段保持** | [Stationary/FullWoodin](../YesMetaZFC/SetTheory/Stationary/FullWoodin.lean)：`fe_woodin_p_l`；[FullSmallForcing](../YesMetaZFC/SetTheory/Stationary/FullSmallForcing.lean)：`ft_absorb_l`；[FullInaccessibleCut](../YesMetaZFC/SetTheory/Stationary/FullInaccessibleCut.lean)：`fe_inaccessible_cut_l`；[FullCapture](../YesMetaZFC/SetTheory/Stationary/FullCapture.lean) | 在 $\mathrm{ZFC}$ 与单个 Woodin 基数 $\delta$ 下（无需外加更高可测基数），由下方完全 Jónsson 基数无界导出全平稳塔 $\mathbb{P}_{<\delta}$ 扩张中高度为 $\check{\delta}$ 的传递 $\mathrm{ZFC}$ 模型 $U$（含全部低序数扩张子集与低秩泛型迹），并证明全塔吸收任意低秩集合偏序泛型及保持不可达秩初段。 |

---

## 6. Woodin Pmax 力迫、L(𝒫(ω₁)) ⊨ ZFC 与含 NS_ω₁ 谓词的 Π₂ 最大性

[Pmax 源码导览](../YesMetaZFC/SetTheory/Pmax/README.md) 区分准备、参数解释和泛型扩张。主命名空间为 `YesMetaZFC.SetTheory.Pmax`。证明与依赖关系见 [PMAX_MAXIMALITY.md](PMAX_MAXIMALITY.md) 与 [PMAX_DAG.md](PMAX_DAG.md)。

> **数学前提说明**：本节终端定理作用在满足 $\mathrm{ZFC}$ 且隶属关系在宿主良基（`WellFounded M.mem`）的背景模型 $\mathcal{M}$ 上；大基数前提为存在内部序数 $\Lambda < m$，使得 $\Lambda$ 是 Woodin 基数的极限且 $m$ 为可测基数（无需假定真类个 Woodin 基数）。

### 6.1 条件绝对性、$L(\mathbb{R})$ 内偏序闭性与 $HC$ 保持

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **$\mathbb{P}_{\max}$ 条件资格、可迭代性与加强序的跨背景绝对性** | [Condition/ConditionAbsolute](../YesMetaZFC/SetTheory/Pmax/Condition/ConditionAbsolute.lean)：`co_condition_absolute_l`；[IterabilityAbsolute](../YesMetaZFC/SetTheory/Pmax/Condition/IterabilityAbsolute.lean)；[OrderAbsolute](../YesMetaZFC/SetTheory/Pmax/Condition/OrderAbsolute.lean)：`co_strength_absolute_l` | 利用母模型 $\mathcal{M}$ 与内模型 $L(\mathbb{R})$ 共享同一遗传可数层 $HC$，证明 $\mathbb{P}_{\max}$ 条件码资格、$\omega_1$-可迭代性与严格加强关系在两侧双向绝对。 |
| **$L(\mathbb{R})$ 内 $\mathbb{P}_{\max}$ 偏序识别、$\omega$-闭性、可数分配性与 $HC$ 保持** | [Closure/ForcingOrderLR](../YesMetaZFC/SetTheory/Pmax/Closure/ForcingOrderLR.lean)：`co_pmax_lr_l`、`co_pmax_forcing_lr_l`；[DescendingLowerBoundLR](../YesMetaZFC/SetTheory/Pmax/Closure/DescendingLowerBoundLR.lean)；[ExtensionHC](../YesMetaZFC/SetTheory/Pmax/Closure/ExtensionHC.lean)：`co_pmax_extension_lr_l` | 证明 $L(\mathbb{R})$ 内部的 $\mathbb{P}_{\max}$ 条件集与加强图与母模型字面相同；在大基数前提下通过全长 Ulam 调度下界构造证明该偏序在 $L(\mathbb{R})$ 内 $\omega$-闭且 $\omega$-分配，从而泛型扩张不增加新实数、保持正则 $\omega_1$ 与整个 $HC$。 |

### 6.2 测度扩壳、泛型迭代提升与带参数条件准备

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **测度引导的大小壳同步坍塌与 $\omega_1^V$ 高度检验** | [Pmax/Hull](../YesMetaZFC/SetTheory/Pmax/Hull.lean)；[Hull/FamilyCollapse](../YesMetaZFC/SetTheory/Pmax/Hull/FamilyCollapse.lean)：`mh_family_collapse_l`；[NonanalyticHeight](../YesMetaZFC/SetTheory/Pmax/Hull/NonanalyticHeight.lean) | 在保留指定小片段 $H(\chi)$ 的同时沿可数测度池扩壳并做同步传递坍塌；利用可数树族中的具体余解析非解析对角集强制大捕获模型包含完整背景 $\omega_1^V$。 |
| **全长泛型迭代提升与最小坏迭代字典序反证** | [Iteration/ExternalIterability](../YesMetaZFC/SetTheory/Pmax/Iteration/ExternalIterability.lean)：`il_external_history_wf_l`；[ReflectedIterability](../YesMetaZFC/SetTheory/Pmax/Iteration/ReflectedIterability.lean)；[MinimalOriginal](../YesMetaZFC/SetTheory/Pmax/Iteration/MinimalOriginal.lean) | 将小条件模型的任意理想迭代全长提升到大捕获模型，分离原始提升与外部良基性；在辅助扩张中对数字换码的坏窗口历史做最小首次坏行与字典序缩尾反证，证明全阶段与 $\omega_1$ 末端外部良基。 |
| **迭代行的 $HC(A)$ 初等性与任意 $A \in L(\mathbb{R})$ 的准备加强** | [Parameter/HCElementarity](../YesMetaZFC/SetTheory/Pmax/Parameter/HCElementarity.lean)：`kc_hc_stage_l`；[Condition/FamilyPrepared](../YesMetaZFC/SetTheory/Pmax/Condition/FamilyPrepared.lean)：`co_family_prepared_l`；[FamilyOuterHull](../YesMetaZFC/SetTheory/Pmax/Condition/FamilyOuterHull.lean) | 通过共用测度池的正负树排斥秩与全部模板真值树证明迭代后 $A$-迹精确保持与 $HC(A)$ 初等性；结合 $\mathrm{MA}_{\omega_1}$ 与真实 $\mathrm{NS}_{\omega_1}$ 陡峭准备，在任意旧条件之下构造携带 $A$ 正确性的严格加强。 |

### 6.3 $H(\omega_2)$ 名称吸收、真实 $\mathrm{NS}_{\omega_1}$ 识别、$\psi_{\mathrm{AC}}$ 与 $\Pi_2$-最大性

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **全长名称吸收、泛型理想 $=\mathrm{NS}_{\omega_1}$ 与 $H(\omega_2)$ 覆盖** | [Closure/NameRunLR](../YesMetaZFC/SetTheory/Pmax/Closure/NameRunLR.lean)；[NameRunAbsorption](../YesMetaZFC/SetTheory/Pmax/Closure/NameRunAbsorption.lean)；[GenericIdealTrace](../YesMetaZFC/SetTheory/Pmax/Closure/GenericIdealTrace.lean)：`co_pmax_generic_ideal_lr_l` | 沿 Ulam 调度构造决定任意名称位的全长运行与稠密集，证明扩张中每个 $\omega_1$ 子集及每个 $H(\omega_2)$ 元素均由 $G$ 中某条件的末腿精确实现，且末理想并精确等于扩张自身的真实非平稳理想 $\mathrm{NS}_{\omega_1}$。 |
| **实数 Sharp 临界点控制、$\psi_{\mathrm{AC}}$ 与 $L(\mathbb{R})[G] = L(\mathcal{P}(\omega_1)) \models \mathrm{ZFC}$** | [Closure/CriticalSharpClub](../YesMetaZFC/SetTheory/Pmax/Closure/CriticalSharpClub.lean)；[CriticalPairedAxiom](../YesMetaZFC/SetTheory/Pmax/Closure/CriticalPairedAxiom.lean)：`co_pmax_canonical_lr_l`；[PowersetExtension](../YesMetaZFC/SetTheory/Pmax/Closure/PowersetExtension.lean)：`co_pmax_powerset_lr_l`；[ExtensionChoice](../YesMetaZFC/SetTheory/Pmax/Closure/ExtensionChoice.lean)：`co_pmax_zfc_lr_l` | 利用原根实数 sharp 控制临界点俱乐部并通过配对迭代证得规范函数公理 $\psi_{\mathrm{AC}}$ 及单射 $\mathcal{P}(\omega_1) \hookrightarrow \omega_2$；从 $\mathcal{P}(\omega_1)$ 与 $\mathrm{NS}_{\omega_1}$ 恢复泛型滤子 $G$，证得名字商等于 $L(\mathcal{P}(\omega_1))$ 且满足完整 $\mathrm{ZFC}$。 |
| **小力迫见证反射、逐锥见证稠密性与局部 $\Pi_2$-最大性** | [Condition/WitnessForceReflection](../YesMetaZFC/SetTheory/Pmax/Condition/WitnessForceReflection.lean)；[WitnessGround](../YesMetaZFC/SetTheory/Pmax/Condition/WitnessGround.lean)；[Closure/WitnessDenseLR](../YesMetaZFC/SetTheory/Pmax/Closure/WitnessDenseLR.lean)：`cl_witness_dense_lr_l`；[WitnessMaximality](../YesMetaZFC/SetTheory/Pmax/Closure/WitnessMaximality.lean)：`co_pmax_max_forced_l`；[WitnessForced](../YesMetaZFC/SetTheory/Pmax/Closure/WitnessForced.lean)：`co_pmax_max_l`、`co_pmax_max_local_l` | 对任意 $A_0 \in \mathcal{P}(\mathbb{R}) \cap L(\mathbb{R})$ 及秩低于 Woodin 极限 $\Lambda$ 的偏序 $(B, R)$，若某非零条件在互补树解释下迫使有界矩阵（保持旧 $\mathrm{NS}_{\omega_1}$ 与 $A$ 迹），则经可数反射与地面二次准备在 $L(\mathbb{R})$ 的 $\mathbb{P}_{\max}$ 中形成稠密见证集，使每个泛型扩张 $L(\mathbb{R})[G]$ 均相对于自身 $\mathrm{NS}_{\omega_1}$ 与 $j(A_0)$ 满足对应的 $\Pi_2$ 句子（$\forall x \in H(\omega_2)\,\exists y \in H(\omega_2)\,\psi(x,y)$）。 |

---

## 7. Woodin Ω 逻辑、集合论复宇宙与复复宇宙

详见 [Woodin $\Omega$-逻辑导览](../YesMetaZFC/Model/SetTheory/OmegaLogic/README.md) 与 [集合论复宇宙导览](../YesMetaZFC/Model/SetTheory/Multiverse/README.md)。

### 7.1 Woodin $\Omega$-逻辑的秩层语义、非紧致性与集合力迫不变性

总入口为 [YesMetaZFC/Model/SetTheory/OmegaLogic.lean](../YesMetaZFC/Model/SetTheory/OmegaLogic.lean)（命名空间 `YesMetaZFC.SetTheory.OmegaLogic`）：

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **累积秩层满足与布尔力迫 $\Omega$-后承** | [OmegaLogic/Rank](../YesMetaZFC/Model/SetTheory/OmegaLogic/Rank.lean)：`Ol_rank_d`、`Ol_sentence_d`、`ol_rank_codes_l`；[Forcing](../YesMetaZFC/Model/SetTheory/OmegaLogic/Forcing.lean)：`Ol_valid_d`、`ol_force_truth_l` | 在任意 $\mathrm{ZF}$ 模型内部定义非空秩层 $V_\alpha$ 对内部公式码理论/句码的全称满足，并以内部完备布尔代数顶元对规范地参数名称的力迫定义 $T \models_\Omega a$。 |
| **正则开区间完备化与可数地模型实际泛型判据** | [OmegaLogic/Generic](../YesMetaZFC/Model/SetTheory/OmegaLogic/Generic.lean)：`Ol_generic_d`、`ol_valid_generic_l`、`ol_generic_valid_l` | 在外部可数的 $\mathrm{ZF}$ 地模型上，将任意集合偏序的条件力迫化归为其正则开完备布尔代数主区间顶元的力迫，证明 `Ol_valid_d` 与实际泛型扩张保持秩层蕴涵双向等价。 |
| **$\Omega$-后承的内部非紧致性定理** | [OmegaLogic/Eventual](../YesMetaZFC/Model/SetTheory/OmegaLogic/Eventual.lean)：`ol_event_theory_l`；[LimitSentence](../YesMetaZFC/Model/SetTheory/OmegaLogic/LimitSentence.lean)：`ol_limit_code_l`；[Noncompactness](../YesMetaZFC/Model/SetTheory/OmegaLogic/Noncompactness.lean)：`Ol_noncompact_d`、`ol_noncompact_l` | 仅需地模型满足纯 **$\mathrm{ZF}$**（无需选择公理或外部可数性/良基性），构造在 $V_{\omega+\omega}$ 中成立的内部理论 $T$ 与极限层五指令闭句 $a$，证明 $T \models_\Omega a$，而 $T$ 的每个内部有限子集 $S$ 均在平凡二元布尔力迫中由后继层反驳（$S \not\models_\Omega a$）。 |
| **$\Omega$-有效性的向上集合力迫保持** | [OmegaLogic/Preservation](../YesMetaZFC/Model/SetTheory/OmegaLogic/Preservation.lean)：`ol_valid_forces_l`、`ol_valid_extension_l` | 在任意 **$\mathrm{ZF}$** 地模型中，结合无新序数定理、两步扩张合成同构与可数初等反射，证明地模型的 $\Omega$-后承由任意集合偏序的每个正条件迫使，并在每个实际泛型扩张中保持成立。 |
| **不可达秩初段中的小力迫反例读取** | [OmegaLogic/Counterexample](../YesMetaZFC/Model/SetTheory/OmegaLogic/Counterexample.lean)：`Ol_counterexample_d`；[SmallExtension](../YesMetaZFC/Model/SetTheory/OmegaLogic/SmallExtension.lean)：`ol_small_extension_l`；[RankCounterexample](../YesMetaZFC/Model/SetTheory/OmegaLogic/RankCounterexample.lean)：`ol_local_counterexample_l`、`ol_local_counterexample_up_l` | 在 $\mathrm{ZFC}$ 下将小偏序上的泛型反例编码为强不可达初段 $V_\kappa$ 内的有界 $\Delta_0$ 相对化公式 `ol_cut_body_m`，支持跨全平稳塔初等嵌入与传递坍塌双向搬运。 |
| **真类 Woodin 基数下的 $\Omega$-集合力迫不变性定理** | [OmegaLogic/ForcingTheorem](../YesMetaZFC/Model/SetTheory/OmegaLogic/ForcingTheorem.lean)：`ol_from_forces_l`、`ol_forcing_l` | 在任意满足 **$\mathrm{ZFC}$ + 内部存在真类个 Woodin 基数**（`Wd_proper_d`）的模型中，结合全平稳塔吸收小偏序泛型（`ft_absorb_l`）与 Woodin 高度全塔传递坍塌（`fe_woodin_p_l`），证明正条件迫使的 $\Omega$-后承已在地模型成立，从而任意集合泛型扩张与地模型对同一 $\Omega$-后承给出同一判定。 |

### 7.2 脱殊复宇宙、Gitman–Hamkins 复宇宙八公理、类塌缩反证与复复宇宙

总入口为 [YesMetaZFC/Model/SetTheory/Multiverse.lean](../YesMetaZFC/Model/SetTheory/Multiverse.lean)（命名空间 `YesMetaZFC.SetTheory.Multiverse`）：

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **Woodin 脱殊复宇宙最小性与 $\mathrm{CH}$ 双侧一步分裂** | [Multiverse/Generic](../YesMetaZFC/Model/SetTheory/Multiverse/Generic.lean)：`Gm_reach_d`、`gm_least_l`、`Gm_truth_d`、`gm_ch_split_l`、`gm_countable_ground_l`、`gm_uncountable_ground_l` | 定义由地模型经一步集合力迫（`Gm_step_d`）与地面回退生成的最小同构闭族；证明任意可数 $\mathrm{ZFC}$ 地模型一步分裂出 $\mathrm{CH}$ 与 $\neg\mathrm{CH}$ 世界，并分别给出可数地模型与不可数小图地模型实例。 |
| **Gitman–Hamkins 复宇宙八公理、反射原则、$L$-吸收与复复宇宙公理** | [Multiverse/Code](../YesMetaZFC/Model/SetTheory/Multiverse/Code.lean)；[Observation](../YesMetaZFC/Model/SetTheory/Multiverse/Observation.lean)；[Forcing](../YesMetaZFC/Model/SetTheory/Multiverse/Forcing.lean)；[Embedding](../YesMetaZFC/Model/SetTheory/Multiverse/Embedding.lean)；[Hamkins](../YesMetaZFC/Model/SetTheory/Multiverse/Hamkins.lean)：`Mv_axioms_d`、`Mv_reflection_d`、`Mv_absorption_d`；[Iterated](../YesMetaZFC/Model/SetTheory/Multiverse/Iterated.lean)：`Mm_axioms_d` | 在一般 $\mathrm{ZF}$ 观察背景 `Mv_bg_m` 上统一形式化集合世界码、完整内部 $\mathrm{ZFC}$ 证书、可实现性、集合力迫、保 $\mathrm{ZFC}$ 的参数可定义类力迫、可数化、$\omega$ 下降链良基幻觉、弱/强反向超幂、反向初等嵌入以及单世界整族观察的复复宇宙公理。 |
| **一致理论的可数可计算饱和模型（CCSM）与非标准 $\omega$** | [Multiverse/SaturatedModels](../YesMetaZFC/Model/SetTheory/Multiverse/SaturatedModels.lean)：`gh_power_saturated_l`、`gh_countable_hull_l`、`gh_ccsm_exists_l`；[NonstandardOmega](../YesMetaZFC/Model/SetTheory/Multiverse/NonstandardOmega.lean)：`gh_nonstandard_l` | 对任意一致纯隶属理论 $T$，由自然数尾超滤超幂加万能递归程序见证初等壳构造可数可计算饱和模型；证明任意可计算饱和 $\mathrm{KP}$ 模型的内部 $\omega$ 必在外部非标准（Gitman–Hamkins 引理 3）。 |
| **非标准观察者内部饱和性、标准系统保持与带锚点往返同构** | [Multiverse/ObserverSaturation](../YesMetaZFC/Model/SetTheory/Multiverse/ObserverSaturation.lean)：`observer_saturated_l`；[CodedStandardSystem](../YesMetaZFC/Model/SetTheory/Multiverse/CodedStandardSystem.lean)：`gh_coded_ssy_l`；[BackAndForth](../YesMetaZFC/Model/SetTheory/Multiverse/BackAndForth.lean)：`gh_pointed_iso_l`、`gh_iso_l` | 通过观察者内部真值表与递归型前缀的非标准溢出，证明非标准 $\mathrm{ZFC}$ 观察者内的任意集合结构自动在外部可计算饱和（引理 4），且任意内部 $\mathrm{KP}$ 集合结构与观察者共享同一标准系统；建立同标准系统可数饱和模型间保持指定有限初等锚点的往返同构定理（引理 6）。 |
| **可数传递秩副本与 Gitman–Hamkins 八公理逐条闭包** | [Multiverse/RankTheory](../YesMetaZFC/Model/SetTheory/Multiverse/RankTheory.lean)：`gh_countable_copy_l`；[DefinedClasses](../YesMetaZFC/Model/SetTheory/Multiverse/DefinedClasses.lean)：`gh_sg_realizability_l`；[SetForcingClosure](../YesMetaZFC/Model/SetTheory/Multiverse/SetForcingClosure.lean)：`gh_sg_forcing_l`；[ClassForcingClosure](../YesMetaZFC/Model/SetTheory/Multiverse/ClassForcingClosure.lean)：`gh_sg_class_forcing_l`；[ReverseEmbedding](../YesMetaZFC/Model/SetTheory/Multiverse/ReverseEmbedding.lean)：`gh_sg_reverse_embedding_l`；[ReverseUltrapower](../YesMetaZFC/Model/SetTheory/Multiverse/ReverseUltrapower.lean)：`gh_sg_strong_reverse_ultrapower_l`；[Mirage](../YesMetaZFC/Model/SetTheory/Multiverse/Mirage.lean)：`gh_sg_mirage_l` | 在每个成员世界内部由非标准 $\omega$ 溢出取得同构可数传递集合副本 $K$，在 $M$ 内对 $K$ 完成可定义内模型分离、集合/可定义类泛型商、可定义初等嵌入自然数迹回拉、超滤超幂常值像锚定同构及 $\omega$-超幂非标准上段依赖选择下降链，逐条证完八条公理并保持标准系统不变。 |
| **Gitman–Hamkins 复宇宙模型存在定理** | [Multiverse/Existence](../YesMetaZFC/Model/SetTheory/Multiverse/Existence.lean)：`gh_model_exists_l`；[WorldModel](../YesMetaZFC/Model/SetTheory/Multiverse/WorldModel.lean)：`Gh_family_d`、`gh_zfc_wf_l` | 在纯隶属 $\mathrm{ZFC}$ 一致（`Consistent ZFC`）的前提下，小图背景 `gh_sg_m hw` 中全体外部可数且可计算饱和的 $\mathrm{ZFC}$ 世界族 `Gh_family_d` 满足全部八条 Gitman–Hamkins 复宇宙公理 `Mv_axioms_d`。 |
| **无限制可定义类力迫破坏幂集的反证** | [Multiverse/ClassCollapse](../YesMetaZFC/Model/SetTheory/Multiverse/ClassCollapse.lean)：`mv_collapse_poset_l`；[CollapseName](../YesMetaZFC/Model/SetTheory/Multiverse/CollapseName.lean)：`mv_collapse_name_l`；[ClassForcingObstruction](../YesMetaZFC/Model/SetTheory/Multiverse/ClassForcingObstruction.lean)：`mv_collapse_bad_poset_l` | 对任意 $\mathrm{ZF}$ 世界 $M$ 构造可定义类塌缩 $\mathop{\mathrm{Col}}\nolimits(\omega, V^M)$ 及地集合限制名称；证明其任意满足有界分离的泛型扩张中地面 $\omega$ 的像必无幂集，严格证伪杨睿之定义 1.1(4) 漏掉保 $\mathrm{ZFC}$ 限制时的字面版第一层复宇宙与复复宇宙。 |
| **保 $\mathrm{ZFC}$ 复复宇宙的自观察模型存在定理** | [Multiverse/ObserverAxioms](../YesMetaZFC/Model/SetTheory/Multiverse/ObserverAxioms.lean)：`mv_observer_read_l`；[IteratedFamily](../YesMetaZFC/Model/SetTheory/Multiverse/IteratedFamily.lean)：`gh_sg_fixed_l`；[ObserverTheory](../YesMetaZFC/Model/SetTheory/Multiverse/ObserverTheory.lean)：`gh_observer_theory_l`；[IteratedExistence](../YesMetaZFC/Model/SetTheory/Multiverse/IteratedExistence.lean)：`mm_sg_observed_l`、`mm_model_exists_l` | 将八条复宇宙公理编译为一阶观察证书 `Mv_observer_formula_d`，取包含全族参数对角像的点化饱和观察者 $N$；证明固定标准系统子族 `C = Gh_fixed_d B N` 满足 `Mv_axioms_d` 且由 $N \in C$ 经有限理论片段非标准溢出整族观察，从而单元素族 $\{C\}$ 满足复复宇宙公理 `Mm_axioms_d`。 |

---

## 8. 纯 ZF 描述集合论与无限博弈

总入口为 [YesMetaZFC/SetTheory/Descriptive.lean](../YesMetaZFC/SetTheory/Descriptive.lean)。除闭博弈决定性显式使用对象理论 $\mathrm{ZFC}$ 外，以下描述集合论核心结论均在**纯 $\mathrm{ZF}$**（不假设选择公理或 $\mathrm{AC}_\omega$，不假定 $\omega_1$ 正则或外部良基）下于任意模型内部完成形式化：

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **Baire 空间 $\omega^\omega$ 与 Cantor 空间 $2^\omega$ 的完备性与紧致性** | [Topology/Completion](../YesMetaZFC/SetTheory/Descriptive/Topology/Completion.lean)：`baire_cantor_complete_compact_l`、`ds_ultrametric_l`、`ds_metric_complete_l`、`cantor_compact_l`、`cantor_power_l` | 在 $\mathrm{ZF}$ 中构造可数开闭柱集基、前缀超度量与唯一 Cauchy 极限；证明 Hausdorff 分离、无孤立点、Cantor 空间紧致性、与 $\mathcal{P}(\omega)$ 的双射，以及闭集与规范无死节点前缀树树体的等价（后者仅需 $\mathrm{KP}$）。 |
| **良基 Borel 树码、超限 Borel 层级与标准可数秩** | [`baire_cantor_borel_l`](../YesMetaZFC/SetTheory/Descriptive/Borel/Universe.lean)、[`bden_exists_unique_l`](../YesMetaZFC/SetTheory/Descriptive/Borel/Relabel.lean)、[`bsr_exists_l`](../YesMetaZFC/SetTheory/Descriptive/Borel/RankRelative.lean)、[`dst_borel_rank_l`](../YesMetaZFC/SetTheory/Descriptive/Topology/BorelRank.lean) | 在 $\mathrm{ZF}$ 中以内部良基带标签树定义 Borel 码，支持柱集、补、有码可数并与子空间限制；构造超限层级 $\Sigma^0_\alpha / \Pi^0_\alpha$，证明每个有码 Borel 集具有唯一内部可数标准秩（补集保秩，子空间限制不增秩）。 |
| **解析集正规形、Borel 分离与 Suslin 定理（$\Delta^1_1 = \mathrm{Borel}$）** | [`an_tree_iff_l`](../YesMetaZFC/SetTheory/Descriptive/Analytic/Suslin.lean)、[`an_separation_l`](../YesMetaZFC/SetTheory/Descriptive/Analytic/Suslin.lean)、[`suslin_l`](../YesMetaZFC/SetTheory/Descriptive/Analytic/Suslin.lean)、[`suslin_relative_l`](../YesMetaZFC/SetTheory/Descriptive/Projective/Strict.lean)、[`dst_suslin_l`](../YesMetaZFC/SetTheory/Descriptive/Topology/Projective.lean) | 在 $\mathrm{ZF}$ 中证明解析集（Borel 关系的 Baire 投影）的闭集/闭树投影正规形；沿同步乘积树构造不交解析集的显式 Borel 分离码，证明无选择 **Suslin 定理**及其解析子空间相对化版本。 |
| **解析集与有码 Borel 集的完美集定理** | [Perfect/Branches](../YesMetaZFC/SetTheory/Descriptive/Perfect/Branches.lean)；[Topology/Analytic](../YesMetaZFC/SetTheory/Descriptive/Topology/Analytic.lean)：`an_perfect_l`、`borel_perfect_l`、`dst_perfect_l` | 在纯 $\mathrm{ZF}$ 中通过解析树的分裂导集超限迭代与稳定核规范二分融合，证明每个内部解析集或内部有码 Borel 集要么内部可数，要么包含非空、闭且无孤立点的完美子集。 |
| **粗体射影层级 $\Sigma^1_n, \Pi^1_n, \Delta^1_n$、通用集与严格增长** | [`dst_projective_l`](../YesMetaZFC/SetTheory/Descriptive/Topology/Projective.lean)、[`universal_ps_l`](../YesMetaZFC/SetTheory/Descriptive/Projective/Strict.lean)、[`projective_strict_l`](../YesMetaZFC/SetTheory/Descriptive/Projective/Strict.lean)、[`pd_strict_l`](../YesMetaZFC/SetTheory/Descriptive/Projective/Strict.lean) | 沿模型自身的 $\omega$（含非标准层号）构造完整射影编码与连续逆像；在 $\mathrm{ZF}$ 中构造各正射影层的通用集，并用对角法证明每层非自对偶及严格增长（$\Sigma^1_n \setminus \Pi^1_n \neq \emptyset$，$\Delta^1_n \subsetneq \Delta^1_{n+1}$）。 |
| **任意集合字母表上的 Gale–Stewart 闭博弈决定性** | [Game/ClosedDeterminacy](../YesMetaZFC/SetTheory/Descriptive/Game/ClosedDeterminacy.lean)：`cg_closed_det_l`；[GameShift](../YesMetaZFC/SetTheory/Descriptive/Game/GameShift.lean)：`gm_shift_follows_l` | 在 $\mathrm{ZFC}$ 中对任意非空集合字母表与固定玩家时序构造模型内部的实际获胜策略，证明闭博弈决定性（策略拼接仅用 $\mathrm{ZF}$，仅两处选择步骤显式消费对象 $\mathrm{AC}$）。 |

---

## 9. 纯隶属语言 ZFC 的 Rosser 独立句专题

纯隶属语言 ZFC 理论记为 $\mathrm{ZFC} = \texttt{PureModel.theory}$，具体构造的纯闭句为 $R = \texttt{PureRosser.sentence}$：

$$
\mathop{\mathrm{Con}}\nolimits(\mathrm{ZFC}) \Longrightarrow (\mathrm{ZFC} \nvdash R) \land (\mathrm{ZFC} \nvdash \neg R).
$$

$R$ 仅包含隶属关系 $\in$、等号 $=$ 与一阶逻辑符号，是带支撑定义语言中 Rosser 句子的纯语言消元翻译。

| 成果 | 声明与源码入口 |
| --- | --- |
| 具体纯闭句 $R$ 的构造及普通 Hilbert 推导核中的不动点定理 | [PureRosser](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureRosser.lean)：`sentence`、`fixed_point` |
| 任意 ZFC 模型上纯句子与源 Rosser 句子的真值对应 | [PureRosserComplete](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureRosserComplete.lean)：`PureRosser.agreement` |
| 纯隶属语言 ZFC 一致前提下的双侧不可证性 | [PureRosserComplete](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureRosserComplete.lean)：`PureRosser.independent` |
| 三参数纯 $\Delta_0$ 矩阵 $\neg\exists p \in w\,(p \in A \land \forall q \in p\,q \notin B)$ 及推导等价表示 | [PureRosserDelta0](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureRosserDelta0.lean)：`matrix_delta0`、`parameters_exists`、`parameters_unique`、`representation_derives` |
| 证明 $R$ 本身非 $\Delta_0$ 公式，且在 ZFC 一致性下不存在与之等价的无参数闭 $\Delta_0$ 句子 | [PureRosserDelta0](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureRosserDelta0.lean)：`sentence_not_delta0`、`no_closed_delta0_equivalent` |

---

## 10. 可证明性条件 D1–D3、Löb 定理与第二不完备定理

### 10.1 带支撑定义的工作理论 $T = \texttt{intrinsic\_zfc\_theory}$

记可证明性谓词 $\Box\varphi$ 为 `ReducedProvability.provable φ`（基于 `ReducedNaturalProofPresentation.presentation.graph` 与完整 AST 编码 `IntrinsicQuotation`）：

| 成果 | 声明与源码入口 |
| --- | --- |
| **D1（必然化规则）**：若 $T \vdash \varphi$，则 $T \vdash \Box\varphi$ | [ReducedProvability](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProvability.lean)：`necessitation`（通用框架见 [Provability](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/Provability.lean)） |
| **D2（分配律）**：$T \vdash \Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$ | [ReducedDerivability](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedDerivability.lean)：`ReducedProvability.distribution`；合并内部证明轨迹见 [ReducedProofComposition](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProofComposition.lean)：`modus_ponens` |
| **D3（正内省律）**：$T \vdash \Box\varphi \to \Box\Box\varphi$ | [ReducedIntrospection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedIntrospection.lean)：`ReducedProvability.introspection`（通过内部强归纳反射完整证明验证矩阵） |
| **具体 Löb 不动点**：$T \vdash \psi \leftrightarrow (\Box\psi \to \varphi)$ | [ReducedLoeb](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedLoeb.lean)：`loebSentence_m`、`loeb_fixed_point_m` |
| **内部 Löb 公理与元层 Löb 规则**：$T \vdash \Box(\Box\varphi \to \varphi) \to \Box\varphi$；若 $T \vdash \Box\varphi \to \varphi$ 则 $T \vdash \varphi$ | [ReducedLoeb](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedLoeb.lean)：`loeb_axiom_m`、`loeb_m`（抽象逻辑推导见 [Loeb](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/Loeb.lean)） |
| **对象一致性句子与 $\Pi_1$ 分类**：$\mathrm{Con}(T) := \neg\Box\bot$ | [ReducedProvability](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProvability.lean)：`consistency`、`consistency_pi1` |
| **内部第二不完备公式与第二不完备定理**：$T \vdash \mathrm{Con}(T) \to \neg\Box\mathrm{Con}(T)$；若 $T$ 一致，则 $T \nvdash \mathrm{Con}(T)$ | [ReducedSecondIncompleteness](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedSecondIncompleteness.lean)：`second_incompleteness_internal_m`、`second_incompleteness_m` |

### 10.2 纯隶属语言 $Z = \texttt{PureModel.theory}$

设 $e$ 为纯隶属语言句子向支撑语言的嵌入，$\tau$ 为定义消元翻译。定义纯隶属语言中的可证明性算子为 $\Box_Z\varphi := \tau(\Box_T e(\varphi))$：

| 成果 | 声明与源码入口 |
| --- | --- |
| 纯句子在支撑理论与纯 ZFC 间的双向可证等价：$T \vdash e(\varphi) \iff Z \vdash \varphi$ | [PureSentenceTransfer](../YesMetaZFC/Model/ZFC/Pure/PureSentenceTransfer.lean)：`derives_iff_m`、`translate_embed_m` |
| 纯语言可证明性的精确表示（$Z \vdash \varphi$ 当且仅当检查器接受证书）及 D1–D3 | [PureProvability](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureProvability.lean)：`checked_iff_m`、`necessitation_m`、`distribution_m`、`introspection_m` |
| 纯隶属语言中的 Löb 不动点、内部 Löb 公式与元层 Löb 规则 | [PureLoeb](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureLoeb.lean)：`loeb_fixed_point_m`、`loeb_axiom_m`、`loeb_m` |
| 纯隶属语言内部第二不完备公式：$Z \vdash \mathrm{Con}_Z \to \neg\Box_Z\mathrm{Con}_Z$ | [PureSecondIncompleteness](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureSecondIncompleteness.lean)：`second_incompleteness_internal_m` |
| **纯隶属语言哥德尔第二不完备定理**：若 $Z$ 一致，则 $Z \nvdash \mathrm{Con}_Z$（其中 $\mathrm{Con}_Z = \neg\Box_Z\bot$） | [PureSecondIncompleteness](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureSecondIncompleteness.lean)：`second_incompleteness_m`、`consistency_translation_m` |

---

## 11. Tarski 真不可定义性定理专题

本库在四个递进层次上形式化了 Tarski 真不可定义性定理（通用对角逻辑核心见 [Tarski.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/Tarski.lean)）：

### 11.1 支撑理论中的无参数版本（[ReducedTarski.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedTarski.lean)）
令 $T = \texttt{intrinsic\_zfc\_theory}$，对任意无额外自由参数的一元候选真谓词 $P(x)$：
- **说谎者不动点与直接反驳**（无需一致性前提）：显式构造反例闭句 $L_P$，证明 $T \vdash L_P \leftrightarrow \neg P(\ulcorner L_P \urcorner)$（`liarSentence_m`、`liar_fixed_point_m`）以及 $T \vdash \neg(P(\ulcorner L_P \urcorner) \leftrightarrow L_P)$（`liar_refutes_m`）。
- **句法与语义不可定义性**：若 $T$ 一致，则不存在使所有真值等价式均可证的一元公式 $P$（`biconditional_unprovable_m`、`undefinable_syntax_m`）；在任意模型 $\mathcal{M} \models T$ 中，不存在对全部宿主闭句均正确的无参数真谓词（`undefinable_semantics_m`）。

### 11.2 支撑理论中带任意有限参数的逐赋值版本（[ReducedTarskiParameters.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedTarskiParameters.lean)）
命名空间为 `ReducedTarski.Parameters`。允许候选真谓词 $P(x, \bar{z})$ 携带任意有限个自由参数 $\bar{z}$：
- 构造开放反例公式 $L_P(\bar{z})$（其 AST 编码 $\ulcorner L_P \urcorner$ 独立于参数取值），无条件证明 $T \vdash L_P(\bar{z}) \leftrightarrow \neg P(\ulcorner L_P \urcorner, \bar{z})$（`liar_fixed_point_m`）及全称反驳式 $T \vdash \forall \bar{z}\,\neg(P(\ulcorner L_P \urcorner, \bar{z}) \leftrightarrow L_P(\bar{z}))$（`liar_refutes_closed_m`）。
- **逐赋值语义排除**（`liar_fails_at_m`、`undefinable_at_m`、`undefinable_parameters_m`）：在任意模型 $\mathcal{M} \models T$ 及**任意给定的一组模型参数赋值 $\bar{a}$** 下，不存在候选公式 $P(x, \bar{z})$ 能对同一自由变量上下文中的所有开放公式 $\varphi(\bar{z})$ 满足 $P(\ulcorner \varphi \urcorner, \bar{a}) \leftrightarrow \varphi(\bar{a})$（参数 $\bar{a}$ 可以是任意模型元素，无需由闭项或标准数码命名）。

### 11.3 纯隶属语言 ZFC 中保留源编码的版本（[PureTarskiSource.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureTarskiSource.lean)）
对纯隶属语言中的任意候选谓词 $P(x, \bar{z})$，将其嵌入支撑语言生成反例 $S_P$，再翻译回纯反例 $L_P = \tau(S_P)$：
- 在 `PureModel.theory` 中证明 `liar_fixed_point_m`、`liar_refutes_closed_m`、句法不可定义性 `undefinable_syntax_m` 以及任意纯 ZFC 模型和任意参数赋值下的语义不可定义性 `undefinable_parameters_m`、`undefinable_source_at_m`。

### 11.4 纯隶属语言 ZFC 中使用纯公式自身 AST 编码的版本（[PureFixedPoint.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureFixedPoint.lean)、[PureTarski.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureTarski.lean)）
[PureQuotation.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureQuotation.lean) 与 [PureQuotationFaithful.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureQuotationFaithful.lean) 直接对**纯隶属语言公式自身的完整 AST** 建立单射自然数编码。在此编码下：

| 成果 | 声明（位于 `PureFixedPoint` / `PureTarski`） |
| --- | --- |
| **纯公式自身编码的带参数不动点引理**：对任意纯候选 $P(x,\bar{z})$ 构造纯公式 $L(\bar{z})$，使 $\mathrm{ZFC} \vdash L(\bar{z}) \leftrightarrow P(\ulcorner L \urcorner, \bar{z})$（其中 $\ulcorner L \urcorner$ 是最终纯公式 $L$ 自身的 AST 码） | `PureFixedPoint.fixed_point_m` |
| 纯语言自身编码的说谎者不动点与无条件反驳式 | `liarFormula_m`、`liar_fixed_point_m`、`liar_refutes_m`、`liar_refutes_closed_m` |
| 纯 ZFC 一致性下排除全部可证纯真值等价式 | `biconditional_unprovable_m`、`undefinable_syntax_m` |
| **任意纯 ZFC 模型、任意有限参数赋值下排除纯真值谓词**（量化同一自由上下文的全部纯开放公式 $\varphi(\bar{z})$） | `liar_fails_at_m`、`undefinable_at_m`、`undefinable_parameters_m` |

---

## 12. 内部数码、证明轨迹反射、算术子库与底层基础核验

### 12.1 模型内部数码与证明检查器轨迹反射（用于无假设证明 D3 正内省律）

以下模块对模型内部的任意自然数（含外部非标准自然数）建立数码项命名、算术求值与证明树验证轨迹的内部正反射，从而在无需任何外部反射假设的前提下证明 $T \vdash \Box\varphi \to \Box\Box\varphi$：

| 成果 | 核心声明与源码入口 |
| --- | --- |
| 内部数码关系图的总性、唯一性、闭项语法合法性及与标准 AST 编码的一致性 | [PureSourceNumeralTotality](../YesMetaZFC/Model/ZFC/Pure/PureSourceNumeralTotality.lean)：`totalUnique_derives`、`standard_iff`；[InternalNumeralQuotation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralQuotation.lean)：`wellFormed_derives`、`quotation_exists_unique` |
| 完整 AST 的非标准自由代入、点实例化一致性及整个内部 $\omega$ 上的数码代入总性 | [PureSourceSubstitution](../YesMetaZFC/Model/ZFC/Pure/PureSourceSubstitution.lean)：`formula_substitution`；[PureSourcePointInstantiation](../YesMetaZFC/Model/ZFC/Pure/PureSourcePointInstantiation.lean)：`unary_point`；[InternalNumeralSubstitution](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralSubstitution.lean)：`total_derives` |
| 非标准结论码上的六类证明节点装配、MP、存在量词引入与任意有限数码参数特化 | [ReducedProofComposition](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProofComposition.lean)：`codeProof_of_node`、`modus_ponens_code`；[ReducedProofLogicalConstruction](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProofLogicalConstruction.lean)：`logical_rule`；[InternalNumeralProof](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralProof.lean)：`exists_introduction`；[InternalNumeralSpecialization](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralSpecialization.lean)：`specialize_finite`；[InternalNumeralTransform](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralTransform.lean)；[InternalNumeralParameters](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralParameters.lean) |
| 内部数码属于 $\omega$、零测试、相等/不等、严格/非严格序关系的正负内部反射 | [InternalNumeralArithmeticReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralArithmeticReflection.lean)：`natural_derives`；[InternalNumeralZeroReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralZeroReflection.lean)：`zero`、`nonzero`；[InternalNumeralEqualityRules](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralEqualityRules.lean)：`equal`；[InternalNumeralEqualityReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralEqualityReflection.lean)：`unequal_derives`；[InternalNumeralOrderReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralOrderReflection.lean)：`order_derives` |
| 内部自然数加、乘、幂、Gödel 配对、复合编码项与既定 AST Quotation 的数码求值反射 | [InternalArithmeticEvaluation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalArithmeticEvaluation.lean)：`arithmetic_evaluation_derives`；[InternalPairingEvaluation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalPairingEvaluation.lean)：`pairing_evaluation_derives`；[InternalCodingEvaluation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalCodingEvaluation.lean)；[InternalQuotationEvaluation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalQuotationEvaluation.lean)：`quotation_evaluation` |
| 复合项原子、布尔联结词与任意内部自然数界下有界量词的正负反射 | [InternalAtomicReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalAtomicReflection.lean)：`atomic_reflection`；[InternalBooleanReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalBooleanReflection.lean)：`boolean_reflection`；[InternalBoundedTerms](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalBoundedTerms.lean)：`bounded_term_reflection` |
| 数码递归轨迹、投影图、一般语法图、4 种语法变换、公理模式查询与证明行查询的内部正反射 | [InternalVerificationTrace](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalVerificationTrace.lean)；[InternalNumeralTraceReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralTraceReflection.lean)；[InternalNumeralTraceDecision](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralTraceDecision.lean)；[InternalProjectionReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalProjectionReflection.lean)；[InternalSyntaxReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalSyntaxReflection.lean)；[InternalTransformReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalTransformReflection.lean)；[InternalSchemaGraphs](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalSchemaGraphs.lean)；[InternalPacketReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalPacketReflection.lean)；[InternalSchemaQueries](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalSchemaQueries.lean)；[InternalProofRowReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalProofRowReflection.lean)；[InternalCheckedStepReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalCheckedStepReflection.lean) |
| 任意内部已检查证明树轨迹、验证矩阵与完整证明矩阵的数码正反射 | [InternalProofTraceReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalProofTraceReflection.lean)：`proof_trace_positive_derives`；[InternalVerificationReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalVerificationReflection.lean)：`verification_reflection`、`proof_matrix_reflection` |

### 12.2 算术子库、定义消元与底层基础核验索引

| 基础成果 | 核心源码入口 | 配套技术文档 |
| --- | --- | --- |
| 算术理论 $\mathrm{Q}$ / $\mathrm{PA}$ / $\mathrm{Z}_2$、Gödel $\beta$ 编码与原始递归表示总性 | [Logic/Arithmetic](../YesMetaZFC/Logic/Arithmetic.lean)、[Model/Arithmetic](../YesMetaZFC/Model/Arithmetic.lean) | [ARITHMETIC_STATUS.md](ARITHMETIC_STATUS.md) |
| 非标准 $\mathrm{PA}$ 强溢流/欠留、Tennenbaum 加乘不可计算定理、Friedman 真初段自嵌入定理与 Scott 集完备化实现定理 | [PA/Overspill](../YesMetaZFC/Model/Arithmetic/PA/Overspill.lean) · [Tennenbaum](../YesMetaZFC/Model/Arithmetic/PA/Tennenbaum.lean) · [TennenbaumMul](../YesMetaZFC/Model/Arithmetic/PA/TennenbaumMul.lean) · [Friedman](../YesMetaZFC/Model/Arithmetic/PA/Friedman.lean) · [Scott](../YesMetaZFC/Model/Arithmetic/PA/Scott.lean) | [算术接口](ARITHMETIC_STATUS.md) |
| 最小同数域 RCA₀ 扩张与 RCA₀ 对 IΣ₁ 的一阶保守性（含任意附加纯数理论） | [DeltaMinimality](../YesMetaZFC/Model/Arithmetic/RCA0/DeltaMinimality.lean) · [Conservativity](../YesMetaZFC/Model/Arithmetic/RCA0/Conservativity.lean) | [算术接口](ARITHMETIC_STATUS.md) |
| ACA₀ 的最小可定义集扩张与对 PA 的一阶保守性（含任意附加算术理论） | [Minimality](../YesMetaZFC/Model/Arithmetic/ACA0/Minimality.lean) · [Conservativity](../YesMetaZFC/Model/Arithmetic/ACA0/Conservativity.lean) | [算术接口](ARITHMETIC_STATUS.md) |
| ACA₀ 推出弱 König 引理，路径覆盖模型内的每个长度 | [WeakKoenig](../YesMetaZFC/Model/Arithmetic/ACA0/WeakKoenig.lean) | [算术接口](ARITHMETIC_STATUS.md) |
| 弱 König 引理独立于 RCA₀，递归 ω 模型含无限递归树且无相应路径 | [WKLSeparation](../YesMetaZFC/Model/Arithmetic/RCA0/WKLSeparation.lean) · [KleeneTree](../YesMetaZFC/Logic/Arithmetic/Recursive/KleeneTree.lean) | [算术接口](ARITHMETIC_STATUS.md) |
| RCA₀ 的 ω 模型恰为图灵理想，WKL₀ 的 ω 模型恰为 Scott 集；可数情形刻画可数非标准 PA 模型的标准系统 | [OmegaClassification](../YesMetaZFC/Model/Arithmetic/RCA0/OmegaClassification.lean) · [StandardSystem](../YesMetaZFC/Model/Arithmetic/RCA0/StandardSystem.lean) | [算术接口](ARITHMETIC_STATUS.md) |
| ACA₀ 的 ω 模型恰为对图灵跳跃封闭的图灵理想，跳跃相对可枚举完备且严格提高图灵度 | [ACA₀ 模型分类](../YesMetaZFC/Model/Arithmetic/ACA0/OmegaClassification.lean) · [相对跳跃](../YesMetaZFC/Logic/Arithmetic/Recursive/Jump.lean) | [算术接口](ARITHMETIC_STATUS.md) |
| RCA₀ 加单射值域与 ACA₀ 在任意数域上模型等价，且 Hilbert 推导等价。单射值域闭句在 WKL₀ 上两侧独立，可数反模型遗漏空集的跳跃。 | [模型与推导等价](../YesMetaZFC/Model/Arithmetic/ACA0/RangeComprehension.lean) · [独立性与反模型](../YesMetaZFC/Model/Arithmetic/RCA0/ACASeparation.lean) | [算术接口](ARITHMETIC_STATUS.md) |
| 自然数证明证书的编解码往返与一阶可推导性表示 | [ZFC/NatEncode](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/NatEncode.lean)、[ZFC/NatDecode](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/NatDecode.lean) | [NAT_DECODING.md](NAT_DECODING.md) |
| 完整 AST Quotation 的证明表示与支撑理论 Rosser 实例 | [ReducedProofPresentation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProofPresentation.lean)、[ReducedNaturalProofPresentation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedNaturalProofPresentation.lean)、[ReducedRosser](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedRosser.lean) | [NAT_DECODING.md](NAT_DECODING.md) |
| 有限公理基中 64 个函数与 46 个关系的纯隶属语言阶段定义消元 | [PureCompletedStage](../YesMetaZFC/Model/ZFC/Pure/PureCompletedStage.lean) | [ELIMINATION.md](ELIMINATION.md) |
| 119 条有限公理基及无限参数支撑理论的模型语义核验 | [PureSupportModels](../YesMetaZFC/Model/ZFC/Pure/PureSupportModels.lean)：`support_models` | [UNIFIED_VERIFICATION.md](UNIFIED_VERIFICATION.md) |
| 纯隶属语言 ZFC 模型向规范支撑扩张的提升、翻译保持与约化 | [PureZFCModels](../YesMetaZFC/Model/ZFC/Pure/PureZFCModels.lean)：`models`、`translated_models`、`expands`、`reduction` | [UNIFIED_VERIFICATION.md](UNIFIED_VERIFICATION.md) |
| 模型内部全部自然数证明码的检查器关系图语义对应 | [PureSourceLocalTests](../YesMetaZFC/Model/ZFC/Pure/PureSourceLocalTests.lean)：`proof_agreement` | [UNIFIED_VERIFICATION.md](UNIFIED_VERIFICATION.md) |
