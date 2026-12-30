# YesMetaZFC

[中文](README.md) | [English](README.en.md)

**面向现代公理集合论与元数学的形式化研究平台（Lean 4）。**

YesMetaZFC 在 Lean 4 中从零构建一阶逻辑、公理集合论与元数学的形式化理论体系，围绕**对象语言语法、形式推导核、通用模型论语义、内模型与力迫法、大基数与决定性、平稳塔与 $\mathbb{P}_{\max}$、$\Omega$-逻辑与集合论复宇宙**提供完整、自包含的可复用基础设施。主库包含 **6,000 多个 Lean 4 模块（约 90 万行，含注释和空行）**，仅依赖工具链自带的 `Lean` 与 `Std` 标准库，**无任何第三方包依赖、零 `sorryAx`、零自定义数学公理**。

> **通用语义与公理边界约定**：
> - **任意模型语义**：除显式标注外部良基前提（如 $\mathbb{P}_{\max}$ 外部可迭代性终端定理中的 `WellFounded M.mem`）外，仓库中的模型语义定理均对**任意**满足相应公理的一阶隶属结构成立——不要求模型的隶属关系在 Lean 元层良基，也不假定模型内部的自然数集 $\omega$ 在外部标准。序数、有限性、可数性、良序与幂集始终在所选模型内部解释。
> - **可信依赖边界**：一般定理仅依赖 Lean 标准内核公理（`propext`、`Quot.sound`、`Classical.choice`），且宿主 `Prop` 经典推理与对象理论是否假定选择公理严格分离；构造性 Zermelo 模型（`Model.Zermelo.z_consistent`）进一步不依赖排中律、选择或外延性。详见 [UNIFIED_VERIFICATION.md](markdown/UNIFIED_VERIFICATION.md)。

---

## 核心成果总览

完整的定理入口、形式化假设边界与底层引理索引见 **[形式化成果总表（TROPHIES.md）](markdown/TROPHIES.md)**。

### 1. 公理集合论一致性与纯隶属语言元数学

除构造性 Zermelo 模型外，以下元数学定理均在**纯隶属语言**（仅含 $\in$、$=$ 与一阶逻辑符号）的 ZFC 理论 `PureModel.theory` 及标准一阶 Hilbert 推导核 `Derives` 上完成形式化：

| 成果 | 核心入口 | 前提与范围说明 |
| --- | --- | --- |
| **构造性 Zermelo（$\mathrm{Z}$）树模型与零公理一致性** | [Zermelo/Model](YesMetaZFC/Model/Zermelo/Model.lean)：`models_z`、`z_consistent` | 以小分支树与双重否定稳定语义验证完整一阶 Zermelo 集合论，无需排中律、选择公理、函数/命题外延性或模型存在假设即可证明 `Z` 一致。 |
| **原生小图模型与 ZFC 无条件一致性** | [SmallGraph/ZFC](YesMetaZFC/Model/SmallGraph/ZFC.lean)：`sg_models_zfc`、`zfc_consistent` | 在 Lean 元层通过良基有根小图模双模拟取商，显式构造满足完整 ZFC 公理与公理模式的模型，无条件证明 `PureModel.theory` 一致。 |
| **完备布尔代数上的布尔值 ZFC 模型** | [Boolean/ZFC](YesMetaZFC/Model/Boolean/ZFC.lean)：`bv_models_zfc`、`zfc_consistent` | 对任意完备布尔代数构造小图名称宇宙，核验全部 ZFC 公理与带有限参数的分离/收集模式，并由布尔值可靠性给出另一条 ZFC 一致性证明。 |
| **Rosser 不完备定理（双侧独立句）** | [PureRosserComplete](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureRosserComplete.lean)：`PureRosser.independent` | 在纯隶属语言 ZFC 一致的前提下，显式构造具体纯闭句 $R$，证明 $\mathrm{ZFC} \nvdash R$ 且 $\mathrm{ZFC} \nvdash \neg R$（并证 $R$ 无闭 $\Delta_0$ 等价式）。 |
| **可证明性条件 D1–D3 与 Löb 定理** | [PureProvability](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureProvability.lean)：`necessitation_m`、`distribution_m`、`introspection_m`；[PureLoeb](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureLoeb.lean)：`loeb_axiom_m`、`loeb_m` | 通过模型内部（含非标准自然数）证明检查器轨迹的正反射，无需一致性或标准模型假设证明 D1–D3、对象内部 Löb 公理及元层 Löb 规则。 |
| **哥德尔第二不完备定理** | [PureSecondIncompleteness](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureSecondIncompleteness.lean)：`PureProvability.second_incompleteness_m` | 若纯隶属语言 ZFC 一致，则它不能证明由可证明性谓词表达的自身一致性句子 $\mathrm{Con}_{\mathrm{ZFC}}$。 |
| **带参数自指不动点与 Tarski 真不可定义性** | [PureFixedPoint](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureFixedPoint.lean)：`fixed_point_m`；[PureTarski](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureTarski.lean)：`undefinable_syntax_m`、`undefinable_parameters_m` | 直接对最终纯公式自身的完整 AST 编码构造带任意有限参数的不动点；证明句法版（假定一致）与语义版（覆盖任意 ZFC 模型与任意参数赋值）真不可定义性。 |

---

### 2. 力迫法、CH / AC 独立性、超限 Proper 迭代与 $\mathrm{MA}_{\omega_1}$

详见 [力迫模块导览](YesMetaZFC/Model/Forcing/README.md)、[功能目录与阅读顺序](YesMetaZFC/Model/Forcing/INDEX.md)、[支撑迭代专题](YesMetaZFC/Model/Forcing/ITERATION.md) 以及 [理想与陡峭理想导览](YesMetaZFC/SetTheory/Ideal/README.md)。

- **任意地模型的泛型商。** 对允许外部非良基与非标准 $\omega$ 的地模型，在同一 universe 构造带条件双模拟的名称商，证明 `forcing_truth_l` 及相应的 ZF、ZFC 保持定理（`preserves_zf_l`、`preserves_zfc_l`）。在 ZF 下，若每个非零条件都迫使见证存在且唯一，[`unique_maximum_l`](YesMetaZFC/Model/Forcing/Maximum/Unique.lean) 给出唯一的规范名称。一般最大值原理 [`maximum_l`](YesMetaZFC/Model/Forcing/Maximum/Bounded.lean) 使用 ZFC。
- **连续统假设（CH）与选择公理（AC）在一阶推导核中的无条件独立性**：
  - **CH 独立于 ZFC**：结合小图模型的可数初等子模型、参数化 Cohen 力迫 $\mathrm{Add}(\omega, \omega_2)$（得 $\mathrm{ZFC} + \neg\mathrm{CH}$）与可数部分函数闭坍缩（得 $\mathrm{ZFC} + \mathrm{CH}$），在 `Derives` 核中无额外假设证明 **$\mathrm{ZFC} \nvdash \mathrm{CH}$ 且 $\mathrm{ZFC} \nvdash \neg\mathrm{CH}$**（[Continuum/Independence](YesMetaZFC/Model/Forcing/Applications/Continuum/Independence.lean)：`ch_independent_l`）。
  - **AC 独立于 ZF**：证明 Cohen 实数行族 $A$ 的相对内模型 $\mathrm{HOD}(A) \models \mathrm{ZF} + \neg\mathrm{AC}$，结合小图 $\mathrm{ZFC}$ 模型在推导核中无额外假设证明 **$\mathrm{ZF} \nvdash \mathrm{AC}$ 且 $\mathrm{ZF} \nvdash \neg\mathrm{AC}$**（[Cohen/NoChoice](YesMetaZFC/Model/Forcing/Applications/Cohen/NoChoice.lean)：`ac_independent_l`）。
- **两步同构与任意内部长度超限支撑迭代**：
  - 完成两步泛型分解与单次/分步双重扩张摊平同构 $\mathcal{M}[G * H] \cong \mathcal{M}[G][H]$（`two_step_iso_l`）。
  - 在 $\mathrm{ZF}$ 内按任意内部序数长度超限递归构造**有限支撑**与**可数支撑**力迫迭代系统（`row_iteration_l`）。
  - 证明**有限支撑迭代保持 CCC**（`row_iteration_ccc_exists_l`）；建立全内部初等提升 $N[G] \prec H(\chi)[G]$ 与极限主前缀融合，证明**可数支撑迭代全阶段保持 Properness**（`row_iteration_proper_l`）与**可数闭性质**（`row_iteration_closed_l`），导出旧集合可数覆盖、$\omega_1$ 保持与 $\omega$-共尾性保持。
- **非平稳理想、陡峭理想（Precipitous Ideals）与 Martin 公理 $\mathrm{MA}_{\omega_1}$**：
  - 在 ZF 中，对正则不可数 $\kappa$ 证明给定闭无界集列的对角交仍为闭无界集，并构造真理想 $\mathrm{NS}_\kappa$。在 ZFC 中证明其完备性和正规性（Fodor 引理，[`ns_normal_l`](YesMetaZFC/SetTheory/Ideal/Nonstationary.lean)）、Proper 与可数闭力迫保持 $\omega_1$ 上的平稳集、陡峭性与泛型超幂内部良基的等价（`id_precipitous_iff_ultrapower_wf_l`），以及 $\omega$-c.c. 力迫保持陡峭性（`ccc_ns_precipitous_l`）。
  - 构造二步偏序 $\mathop{\mathrm{Coll}}\nolimits(\omega_1, <\eta) * \dot{R}$（有限支撑 $\omega$-c.c. 簿记迭代），证明扩张满足 **$\mathrm{MA}_{\omega_1}$** 且 $2^\omega = \omega_2 = \eta$（[LevyMAExtension](YesMetaZFC/SetTheory/Pmax/Condition/LevyMAExtension.lean)：`co_levy_ma_extension_l`）；当 $\eta$ 为 Woodin 基数时，由半适当反射证明扩张的**真实 $\mathrm{NS}_{\omega_1}$ 为陡峭理想**（[PreparationPrecipitous](YesMetaZFC/SetTheory/Pmax/Condition/PreparationPrecipitous.lean)：`co_lcoll_precipitous_l`）。

---

### 3. 内模型 $J/L$、可容许计算 DSL、$\mathrm{OD}/\mathrm{HOD}$ 与 EM 蓝图

详见 [内模型进度与接口导览](YesMetaZFC/SetTheory/InnerModel/README.md) 与 [EM 项模型与不可分辨集导览](YesMetaZFC/Model/SetTheory/EM/README.md)。

| 研究方向 | 已形式化的核心结论 |
| --- | --- |
| **Jensen $J$ 层级与 $L \models \mathrm{ZFC}+\mathrm{GCH}$** | 在 $\mathrm{KPi}$（$\mathrm{KP}$ + 完整公式隶属归纳）下构造 rudimentary 闭包、$J_\alpha$ 层级与并类 $L \models \mathrm{KP} + V=L$；仅需背景满足纯 $\mathrm{ZF}$，证明同一内模型 $L$ 满足完整的 **$\mathrm{ZFC} + \mathrm{GCH}$**（[GCH/Model](YesMetaZFC/SetTheory/InnerModel/GCH/Model.lean)：`l_model_gch_l`）。 |
| **谓词 Jensen 层级与 Dodd–Jensen 核心模型** | 在 ZF 中证明[集合谓词的 Jensen 并类](YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateModel.lean)满足 ZFC。在 ZFC 中证明 [Dodd–Jensen 核心模型](YesMetaZFC/SetTheory/InnerModel/DoddJensen/README.md)满足 ZFC。若没有含可测基数的内模型，还得到核心模型的 GCH、序数集覆盖及奇异基数处的正确后继计算。 |
| **统一局部 $\Sigma_1$ 良序与 $\Sigma_1$ 凝聚** | 构造单一无参数 $\Sigma_1/\Delta_1$ 公式，无需假设单层可容许即在每个非空 $J_\alpha$ 层内定义全局良序初段（`jh_order_model_l`）；证明任意 $\Sigma_1$ 初等子结构坍缩为唯一 $J_\beta$ 层并给出高度单射界（`jc_bounded_condensation_l`）。 |
| **可容许集合计算与 `setfn!` DSL** | 提供 C 风格 `setfn!` 宏编写集合程序，支持 $\Delta_0$ 判定与 $\Sigma_1$ 见证验证的双向编译；在 $\mathrm{KPi} + V=L$ 下证明 $\Delta_1$ 可定义关系与总 $J$-搜索布尔程序等价（`cd_equiv_l`）。 |
| **相对 Jensen 构造与规范 $L(\mathbb{R})$** | 在 $\mathrm{ZF}$ 下以 $\mathrm{TC}(\{\mathbb{R}\})$ 起步构造相对 Jensen 并类，证明规范内模型 $L(\mathbb{R}) \models \mathrm{ZF}$ 并保留全部序数与实数（`lr_model_zf_l`），以及良序起层下的选择公理（`la_wellordered_seed_choice_l`）。 |
| **$\mathrm{OD}/\mathrm{HOD}$、参数化变体与力迫比较** | 在 $\mathrm{ZF}$ 下建立 $\mathrm{OD}/\mathrm{HOD}$ 的 $\Sigma_2$ 定义与最小序数码良序，证明 $\mathrm{HOD}[A] \models \mathrm{ZFC}$ 且 $\mathrm{HOD}(A) \models \mathrm{ZF}$；证明弱齐性 $\mathrm{OD}$（或 $\mathrm{OD}[A]$）力迫满足 $\mathrm{HOD}^{\mathcal{M}[U]} \subseteq e[\mathrm{HOD}^{\mathcal{M}}]$（`whom_hod_comparison_l`）。 |
| **无选择弱 Skolem EM 项模型与不可分辨集** | 在 $\mathrm{ZF}+\mathrm{DC}$ 下正规化可测基数超滤；在 $\mathrm{ZF}$ 下完成全体内部有限元数 Ramsey 齐化（[FiniteRamsey](YesMetaZFC/SetTheory/LargeCardinal/Cardinals/FiniteRamsey.lean)）、全公式同时齐化的不可分辨序数集、任意序数初段上的 EM 蓝图商（`bp_ordinal_family_l`）及双 club 交集蓝图唯一性（[EM.lean](YesMetaZFC/Model/SetTheory/EM.lean)）。 |

---

### 4. 大基数、迭代树与 $L(A,\mathbb R)$ 的决定性

[形式推导 `wd_ub_lar_ad_plus_dc_d`](YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LRealPlus.lean) · [谓词返回与证明大纲](YesMetaZFC/SetTheory/LargeCardinal/Determinacy/README.md) · [大基数模块导览](YesMetaZFC/SetTheory/LargeCardinal/README.md)

> 在 $\mathrm{ZFC}$ 中，若有严格递增的 $\omega$ 个 Woodin 基数和一个高于它们的可测基数，则对每个泛 Baire 集 $A\in\Gamma^\infty$，都有 $L(A,\mathbb R)\models\mathrm{AD}^+ + \mathrm{DC}$。模型论版本 `wd_gamma_lar_ad_plus_dc_l` 允许外部非良基模型。取 $A=\varnothing$ 得 `wd_lr_ad_plus_dc_d`。

**完整依赖选择。** 对任意 $A\subseteq\mathbb R$，[`lar_dc_internal_d`](YesMetaZFC/SetTheory/InnerModel/Relative/LarDC.lean) 在 ZF 中证明 $L(A,\mathbb R)$ 内的 $\mathrm{DC}_{\mathbb R}$ 与完整 DC 等价。仅用 ZFC 就能对所有实数集参数推出 [`lar_dc_d`](YesMetaZFC/SetTheory/InnerModel/Relative/LarDC.lean) 所述的完整 DC。[`dcr_iff_lar_dc_d`](YesMetaZFC/SetTheory/InnerModel/Relative/LarDCExact.lean) 还刻画了所需的背景条件。

$$
\mathrm{ZF}\vdash\quad \mathrm{DC}_{\mathbb R}
\ \longleftrightarrow\ \forall A\subseteq\mathbb R\ \bigl(L(A,\mathbb R)\models\mathrm{DC}\bigr).
$$

[单阶段推论](YesMetaZFC/SetTheory/LargeCardinal/Determinacy/BoundedPlus.lean) 还给出一个与 $A$ 无关的 Woodin 坐标 $\delta$。只要 $A$ 的一对树在地面上给出互补投影，且 $\operatorname{Col}(\omega,\delta)$ 迫使它们覆盖全部实数，同一结论就成立。

[AD⁺ 的三项条件](YesMetaZFC/SetTheory/Descriptive/Game/ADPlusCriteria.lean) 为实数依赖选择、每个实数集都有 $\infty$-Borel 码，以及非零序数 $\gamma<\Theta$ 上的连续原像博弈决定性。强化沿用[原 AD 证明](YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean)。
1. **短扩展器与内部超幂**：从 Woodin 基数导出下方可测基数无界性、有限支撑短扩展器系统、内部约化幂 Łoś 定理及 $\mathrm{ZF}+\mathrm{DC}$ 下直接极限的良基性（`ep_limit_wf_l`、`woodin_extender_l`）。
2. **迭代树复制与返回。** 构造跨模型两步复制与 $P_n$ 全前驱历史。对 nice 树，由 [`It_pnice_d.copyable_l`](YesMetaZFC/SetTheory/LargeCardinal/Iteration/CopyTree.lean) 得到可复制性。给定可数传递根到真实秩段的初等图，[`it_copyable_return_l`](YesMetaZFC/SetTheory/LargeCardinal/Iteration/NiceReturn.lean) 给出共尾良基枝及返回因子（Neeman 定理 2.3）。$\omega_1$-弱可迭代性见 [`it_nice_weakly_iterable_l`](YesMetaZFC/SetTheory/LargeCardinal/Iteration/Weak.lean)（推论 2.4）。
3. **弹性类型、三阶段辅助闭博弈与双树决定性**：在 $V_{\nu+1}$ 内编码 $V_\nu$ 满足关系并证明弹性类型一步伸展（Neeman 3.22–3.23）；将集合字母表闭博弈决定性实例化至七规则类型博弈，导出 $\mathrm{Col}(\omega,\delta)$ 下的双树决定性与胜策秩（`td_determinacy_l`）。
4. **泛 Baire 谓词与实数吸收**。用滤子空间上的连续读取构造对称名字，在查询树吸收和正规测度尾迭代中识别同一谓词迹 $A\cap\mathbb R^*[H]$。末模型越过测试壳的高度后，胜策经实数编码传回，排除原反例。
5. **固定收益的 AD⁺ 见证**。按[第二条路线](markdown/LAR_AD_PLUS_BASIS.md)选出带双向查询的反例，为它及其补集分别构造半尺度。将两张比较表与 $A$ 编进同一个参数，在上方模型取得所需的码和胜策，再下传排除反例。
6. **完整 DC。** 给定实参数后，以最小的可用序数码确定后继。把有限的实参数历史编码为实数，就能应用实数依赖选择。[ZF 中的等价证明](YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LarPlus.lean) 从第 5 步的 AD⁺ 推出联合结论。

---

### 5. 双平稳塔、实数 Sharp（$\mathbb{R}^\#$）与 $L(\mathbb{R})$ 测度树表示

详见 [平稳塔模块导览](YesMetaZFC/SetTheory/Stationary/README.md) 与 [最大性证明 DAG（区域 R）](markdown/PMAX_DAG.md)。

- **完整 $\mathcal{P}(X)$ 全平稳塔与共同传递模型 $P$**：建立全平稳上投影、原始地面函数商的完整 Łoś 定理与 $N \models \mathrm{ZFC}$；由可测基数 $m$ 的完全 Jónsson 长链反射（[FullyJonsson](YesMetaZFC/SetTheory/LargeCardinal/Cardinals/FullyJonsson.lean)）证明 $J(m)=m$，在扩张内构造高度为 $m$、覆盖地面 $V_m$ 与有界泛型初段的传递 $\mathrm{ZFC}$ 模型 $P$ 及低秩名字求值图（[FullP](YesMetaZFC/SetTheory/Stationary/FullP.lean)：`fe_extension_p_l`、[`fe_extension_bounded_l`](YesMetaZFC/SetTheory/Stationary/FullPNames.lean)）。
- **单 Woodin 可数平稳塔与双层公平调度捕获**：无需外加预饱和性假设，直接证明单 Woodin 下方可数塔 $\mathbb{Q}_{<\delta}$ 的有界代表商整体良基（[SingleTowerWellFounded](YesMetaZFC/SetTheory/Stationary/SingleTowerWellFounded.lean)：`ct_quotient_wf_l`）、覆盖扩张全部实数且塔高等于 $\omega_1$（[`ct_height_l`](YesMetaZFC/SetTheory/Stationary/SingleTowerHeight.lean)）；由坏壳反射与 SH14 双层公平调度（[CaptureCondition](YesMetaZFC/SetTheory/Stationary/CaptureCondition.lean)：`sh14_condition_l`）在同一个 $P$ 内同时捕获各低塔泛型限制，构造初等因子直极限与全秩传递坍塌。
- **实数 sharp 与测度树。** [`cr_sharp_finish_l`](YesMetaZFC/SetTheory/Stationary/CountableSharpFinish.lean) 在共同外坍缩中用 EM 坍塌和 club 比较识别 $B_N=A_H^\#$，需要地面秩段的可达性 `Acc M.mem W`。给定递增的 Woodin 序列、首项下方的两个 Woodin 坐标和序列上方的可测基数 $m$，[`cr_sharp_measured_trees_l`](YesMetaZFC/SetTheory/Stationary/CountableSharpMeasuredTrees.lean) 还要求 `Acc M.mem m`。在相应的完备度界下，[`cr_lr_template_trees_l`](YesMetaZFC/SetTheory/Stationary/CountableSharpTemplateTrees.lean) 用同一可数测度池给出 $L(\mathbb R)$ 中实数集及相对 $HC$ 模板的正负树表示。[小力迫下的互补性](YesMetaZFC/SetTheory/LargeCardinal/Demand/MeasureProjectionForcing.lean) 另由测度池的完备度控制。

---

### 6. Woodin $\mathbb{P}_{\max}$ 力迫、$L(\mathcal{P}(\omega_1)) \models \mathrm{ZFC}$ 与 $\Pi_2$-最大性

主定理入口：[`co_pmax_max_l` / `co_pmax_max_local_l`](YesMetaZFC/SetTheory/Pmax/Closure/WitnessForced.lean)、[`co_pmax_max_forced_l`](YesMetaZFC/SetTheory/Pmax/Closure/WitnessMaximality.lean)、[`co_pmax_zfc_lr_l`](YesMetaZFC/SetTheory/Pmax/Closure/ExtensionChoice.lean) · 详见 [PMAX_MAXIMALITY.md](markdown/PMAX_MAXIMALITY.md) 与 [PMAX_DAG.md](markdown/PMAX_DAG.md)

> **定理（局部大基数下的 $\mathbb{P}_{\max}$ 结构与 $\Pi_2$-最大性）**：设 $\mathcal{M}$ 是外部良基（`WellFounded M.mem`）的 $\mathrm{ZFC}$ 模型，$\Lambda < m$ 为 $\mathcal{M}$ 内部序数，其中 $\Lambda$ 是 Woodin 基数的极限，$m$ 是可测基数。则规范内模型 $L(\mathbb{R})$ 上的 $\mathbb{P}_{\max}$ 偏序满足：
> 1. **闭性、无新实数与完整 $\mathrm{ZFC}$**：$\mathbb{P}_{\max}$ 在 $L(\mathbb{R})$ 内 $\omega$-闭且 $\omega$-分配；任意泛型扩张 $E = L(\mathbb{R})[G]$ 保持 $\omega$、正则 $\omega_1$、完整 Baire 空间与整个遗传可数层 $HC$，成立规范函数公理 $\psi_{\mathrm{AC}}$（给出单射 $\mathcal{P}(\omega_1) \hookrightarrow \omega_2$），满足 $E = L(\mathcal{P}(\omega_1))$ 且 **$E \models \mathrm{ZFC}$**。
> 2. **$H(\omega_2)$ 综合与真实 $\mathrm{NS}_{\omega_1}$ 识别**：$E$ 中每个 $\omega_1$ 子集与每个 $H(\omega_2)$ 对象均由 $G$ 中条件的泛型末腿实现，且条件末理想之并精确等于 $E$ 自身的真实非平稳理想 $\mathrm{NS}_{\omega_1}$。
> 3. **含任意 $A \in L(\mathbb{R})$ 与 $\mathrm{NS}_{\omega_1}$ 谓词的 $\Pi_2$-最大性**：对任意实数集参数 $A_0 \in \mathcal{P}(\mathbb{R}) \cap L(\mathbb{R})$ 及秩低于 $\Lambda$ 的力迫偏序，若某非零条件在互补树解释下迫使扩展语言 $\{ \in, \mathrm{NS}_{\omega_1}, A^H \}$ 中的有界见证矩阵，则每个 $L(\mathbb{R})[G]$ 均相对于自身真实 $\mathrm{NS}_{\omega_1}$ 与 $j(A_0)$ 满足对应的 $\Pi_2$ 句子 $\forall x \in H(\omega_2)\,\exists y \in H(\omega_2)\,\psi(x,y)$。

核心形式化模块包括：跨背景条件与加强序绝对性（`ConditionAbsolute`、`OrderAbsolute`）、测度引导的大小壳同步坍塌与非解析对角高度检验（`Pmax/Hull`）、泛型迭代全长提升与最小坏迭代字典序反证（`Pmax/Iteration`）、迭代行 $HC(A)$ 初等性（`HCElementarity`）、全长 Ulam 名称吸收与理想迹识别（[GenericIdealTrace](YesMetaZFC/SetTheory/Pmax/Closure/GenericIdealTrace.lean)）、实数 sharp 临界点俱乐部与配对调度（[CriticalPairedAxiom](YesMetaZFC/SetTheory/Pmax/Closure/CriticalPairedAxiom.lean)），以及小力迫可数反射与地面二次准备（`WitnessForceReflection`、`WitnessDenseLR`）。

---

### 7. Woodin $\Omega$-逻辑、Gitman–Hamkins 复宇宙与复复宇宙

详见 [Woodin $\Omega$-逻辑导览](YesMetaZFC/Model/SetTheory/OmegaLogic/README.md) 与 [集合论复宇宙导览](YesMetaZFC/Model/SetTheory/Multiverse/README.md)。

- **Woodin $\Omega$-逻辑：布尔力迫后承、内部非紧致性与集合力迫不变性**（[YesMetaZFC/Model/SetTheory/OmegaLogic.lean](YesMetaZFC/Model/SetTheory/OmegaLogic.lean)）：
  - **秩层满足与泛型判据**：在任意 $\mathrm{ZF}$ 模型内部定义累积层 $V_\alpha$ 对公式码理论的全称满足 `Ol_rank_d` 与布尔力迫 $\Omega$-后承 `Ol_valid_d`，并通过主正则开区间完备化证明可数地模型上与实际泛型扩张判据的双向等价（`ol_valid_generic_l`、`ol_generic_valid_l`）。
  - **内部非紧致性与向上力迫保持**：仅需地模型满足纯 **$\mathrm{ZF}$**（无需选择公理或外部可数性/良基性），构造在 $V_{\omega+\omega}$ 成立的最终后继理论与五指令极限层闭句，证明 **$\Omega$-后承的内部非紧致性定理**（[Noncompactness](YesMetaZFC/Model/SetTheory/OmegaLogic/Noncompactness.lean)：`ol_noncompact_l`），并由二步合成扩张同构证明 $\Omega$-有效性在任意集合力迫下向上保持（[Preservation](YesMetaZFC/Model/SetTheory/OmegaLogic/Preservation.lean)：`ol_valid_forces_l`、`ol_valid_extension_l`）。
  - **真类 Woodin 基数下的 $\Omega$-力迫不变性定理**：在满足 $\mathrm{ZFC}$ 且内部存在真类个 Woodin 基数的任意模型中，结合全平稳塔吸收低秩偏序泛型（`ft_absorb_l`）、Woodin 高度全塔传递坍塌（[FullWoodin](YesMetaZFC/SetTheory/Stationary/FullWoodin.lean)：`fe_woodin_p_l`）与不可达初段反例反射，证明**任意集合泛型扩张与地模型对同一 $\Omega$-后承给出完全一致的判定**（[ForcingTheorem](YesMetaZFC/Model/SetTheory/OmegaLogic/ForcingTheorem.lean)：`ol_from_forces_l`、`ol_forcing_l`）。
- **脱殊复宇宙、Gitman–Hamkins 复宇宙八公理、类塌缩反证与复复宇宙**（[YesMetaZFC/Model/SetTheory/Multiverse.lean](YesMetaZFC/Model/SetTheory/Multiverse.lean)）：
  - **脱殊复宇宙与 Gitman–Hamkins 模型存在定理**：形式化地模型生成的脱殊复宇宙与 $\mathrm{CH}$ 双侧一步分裂（`gm_ch_split_l`），以及一般 $\mathrm{ZF}$ 观察背景上的 **Gitman–Hamkins 八条复宇宙公理** `Mv_axioms_d`（含可实现性、集合力迫、保 $\mathrm{ZFC}$ 可定义类力迫、可数化、$\omega$ 下降链良基幻觉、弱/强反向超幂与反向初等嵌入）。在 `Consistent ZFC` 前提下，通过尾超滤超幂可数初等壳、非标准 $\omega$ 下降链型、观察者内部真值表饱和性、可数传递副本与固定标准系统带参往返同构，严格证明小图背景中的外部可数可计算饱和 $\mathrm{ZFC}$ 世界族满足全部八条公理（[Multiverse/Existence](YesMetaZFC/Model/SetTheory/Multiverse/Existence.lean)：`gh_model_exists_l`）。
  - **无限制类力迫反证与复复宇宙自观察模型**：对任意 $\mathrm{ZF}$ 世界 $M$ 显式构造可定义类塌缩 $\mathop{\mathrm{Col}}\nolimits(\omega, V^M)$，证明漏掉“保 $\mathrm{ZFC}$”限制的字面版类力迫公理（杨睿之定义 1.1(4)）在任意满足有界分离的扩张中破坏 $\mathcal{P}(\omega)$（[ClassForcingObstruction](YesMetaZFC/Model/SetTheory/Multiverse/ClassForcingObstruction.lean)：`mv_collapse_bad_poset_l`），因而字面版复宇宙与复复宇宙均无模型；补齐保 $\mathrm{ZFC}$ 限制后，将八条公理编译为一阶观察证书，通过点化饱和观察者 $N$ 与有限理论片段的非标准溢出证明固定标准系统子族 `Gh_fixed_d B N` 由 $N$ 自身整族观察，构造出**复复宇宙模型**（[IteratedExistence](YesMetaZFC/Model/SetTheory/Multiverse/IteratedExistence.lean)：`mm_model_exists_l`）。

---

### 8. 纯 $\mathrm{ZF}$ 描述集合论、算术与反推数学子库及轻量推导策略

- **纯 $\mathrm{ZF}$ 描述集合论与无限博弈**（[YesMetaZFC/SetTheory/Descriptive.lean](YesMetaZFC/SetTheory/Descriptive.lean)）：除闭博弈决定性使用对象 $\mathrm{ZFC}$ 外，其余核心理论全部在**无选择纯 $\mathrm{ZF}$**（不假定 $\mathrm{AC}_\omega$ 或 $\omega_1$ 正则）下于任意模型内部形式化：
  - **Baire 与 Cantor 空间**：可数开闭柱集基、前缀超度量完备性、Hausdorff 分离、无孤立点、Cantor 空间紧致性及闭集与无死节点前缀树树体的等价（`baire_cantor_complete_compact_l`）。
  - **Borel 码与标准可数秩**：良基带标签树码、唯一求值、超限层级 $\Sigma^0_\alpha / \Pi^0_\alpha$ 与有码集合的唯一内部可数标准秩（`bsr_exists_l`）。
  - **Suslin 定理与完美集定理**：不交解析集的显式 Borel 分离码、**Suslin 定理 $\Delta^1_1 = \mathrm{Borel}$**（含相对子空间版本，`suslin_l`），以及解析集与有码 Borel 集的**无选择完美集定理**（`an_perfect_l`、`borel_perfect_l`）。
  - **射影层级与闭博弈决定性**：沿内部 $\omega$（含非标准层号）的 $\Sigma^1_n, \Pi^1_n, \Delta^1_n$ 编码、通用集与对角严格增长定理（`projective_strict_l`）；$\mathrm{ZFC}$ 下任意集合字母表的 Gale–Stewart 闭博弈决定性（`cg_closed_det_l`）。
- **算术、非标准模型与二阶反推数学子库**：提供 $\mathrm{Q}$、$\mathrm{I}\Sigma_1$、$\mathrm{PA}$、$\mathrm{RCA}_0$、$\mathrm{WKL}_0$、$\mathrm{ACA}_0$ 与 $\mathrm{Z}_2$ 的公理体系、Gödel $\beta$ 编码与原始递归表示总性；证明 $\mathrm{RCA}_0 / \mathrm{I}\Sigma_1$ 与 $\mathrm{ACA}_0 / \mathrm{PA}$ 相对一阶保守性、$\mathrm{WKL}_0$ 与单射值域公理独立性、$\omega$ 模型的图灵理想 / Scott 集 / 图灵跳跃理想刻画，以及可数非标准 $\mathrm{PA}$ 模型的 **Tennenbaum 加乘不可计算定理**、**Friedman 真初段自嵌入定理**与 **Scott 集标准系统实现定理**（入口：`YesMetaZFC.Logic.Arithmetic`、`YesMetaZFC.Model.Arithmetic`，见 [ARITHMETIC_STATUS.md](markdown/ARITHMETIC_STATUS.md)）。
- **[数学 DSL 与证明策略](YesMetaZFC/Tactic/README.md)**　定义与定理用 `defₛ`、`theoremₛ` 复用同节参数，用 `haveₛ` 从已有证据推出局部结论，用 `letₛ` 组合模型内的集合与多段映射，用 `obtainₛ` 显式命名见证和证据。公式、具名谓词、集合程序与证明策略由 `YesMetaZFC.Tactic` 汇合。
- **[交换图与跨模型传输](YesMetaZFC/Tactic/README.md#交换图与逐点追踪)**　`chaseₛ [diag]` 用图表和已知点边证明复合、交换与函数图相等。`transferₛ along [g, f]` 先沿 `f` 再沿 `g` 搬运公式。`envₛ` 构造赋值，`rowₛ` 核对逐列证据。
- **轻量推导策略**　`YesMetaZFC.Tactic` 提供[定理参数配平](YesMetaZFC/Tactic/Balance.lean)（`balance`）、一阶命题演算 Hilbert 推导（`derive_prop`）、自由变量闭合核验、理论包含与有限公理基装配（原独立搜索证明器拆分说明见 [PROVER_SPLIT.md](markdown/PROVER_SPLIT.md)）。

---

## 浅反射原型战术

**浅反射专供在下游项目中使用 YesMetaZFC 的 AI agent 桥接 Lean 原生证明。** 对支持的 mathlib 定理或下游自证定理，给出定理名即可推断集合与函数图的读法、参数和所需公理，得到一阶模型中的证明和相应的形式推导。

在下游项目[接入可选的 MathlibBridge 包](MathlibBridge/README.md#安装与构建)后，可以这样取得双射的内部逆图。

```lean
import YesMetaZFCMathlib

shallowₛ Function.bijective_iff_has_inverse within KP
#check bijective_iff_has_inverse_model_l
#check bijective_iff_has_inverse_derives_m
```

用 `#shallowₛ` 预览解释，用 `reflectₛ` 处理已有模型中的局部目标。原型只在能证明见证可在模型中实现时接受存在结论。详见[浅反射战术区](YesMetaZFC/Tactic/Shallow/README.md)与[可运行示例](MathlibBridge/Examples.lean)。主库仍可独立构建，无需安装 mathlib。

## 文档与架构导航

[主库源码地图](YesMetaZFC/README.md) 按任务列出导入入口和专题导览。[`markdown/`](markdown/) 收录数学大纲、证明边界与工程说明。

| 你想了解或进行的工作 | 推荐阅读入口 |
| --- | --- |
| 查阅全部已形式化核心定理、源码位置与精确数学前提 | [TROPHIES.md](markdown/TROPHIES.md) |
| 了解通用模型论底座、Zermelo 树模型、小图模型、布尔值模型与内部满足关系 | [Model/README.md](YesMetaZFC/Model/README.md) · [Internal/README.md](YesMetaZFC/Model/SetTheory/Internal/README.md) |
| 了解力迫法、CH/AC 独立性、Proper 力迫、超限支撑迭代与非平稳/陡峭理想 | [Forcing/README.md](YesMetaZFC/Model/Forcing/README.md) · [ITERATION.md](YesMetaZFC/Model/Forcing/ITERATION.md) · [Ideal/README.md](YesMetaZFC/SetTheory/Ideal/README.md) |
| 了解 Jensen $J/L$、`setfn!` DSL、$\mathrm{OD}/\mathrm{HOD}$、力迫比较与 EM 不可分辨集 | [InnerModel/README.md](YesMetaZFC/SetTheory/InnerModel/README.md) · [EM/README.md](YesMetaZFC/Model/SetTheory/EM/README.md) |
| 了解 Woodin 基数、迭代树与泛 Baire 集 $A$ 的 $L(A,\mathbb R)\models\mathrm{AD}^+ + \mathrm{DC}$ | [大基数导览](YesMetaZFC/SetTheory/LargeCardinal/README.md) · [带谓词的证明](YesMetaZFC/SetTheory/LargeCardinal/Determinacy/README.md) · [无参情形](markdown/LR_AD.md) |
| 了解全平稳塔、可数平稳塔、实数 Sharp（$\mathbb{R}^\#$）与 $L(\mathbb{R})$ 测度树生产 | [Stationary/README.md](YesMetaZFC/SetTheory/Stationary/README.md) · [PMAX_REPRESENTATION.md](markdown/PMAX_REPRESENTATION.md) |
| 了解 Woodin $\mathbb{P}_{\max}$、$\mathrm{MA}_{\omega_1}$ 准备、$L(\mathcal{P}(\omega_1)) \models \mathrm{ZFC}$ 与 $\Pi_2$-最大性 | [Pmax 源码导览](YesMetaZFC/SetTheory/Pmax/README.md) · [PMAX_MAXIMALITY.md](markdown/PMAX_MAXIMALITY.md) · [PMAX_DAG.md](markdown/PMAX_DAG.md) · [PMAX_CLOSURE.md](markdown/PMAX_CLOSURE.md) |
| 了解 Woodin $\Omega$-逻辑、脱殊复宇宙、Gitman–Hamkins 复宇宙与复复宇宙 | [OmegaLogic/README.md](YesMetaZFC/Model/SetTheory/OmegaLogic/README.md) · [Multiverse/README.md](YesMetaZFC/Model/SetTheory/Multiverse/README.md) |
| 了解自然数证明证书、AST 自指编码（Quotation）、定义消元与可信公理审计 | [NAT_DECODING.md](markdown/NAT_DECODING.md) · [ELIMINATION.md](markdown/ELIMINATION.md) · [UNIFIED_VERIFICATION.md](markdown/UNIFIED_VERIFICATION.md) |
| 查阅前沿集合论纸面研究记录（ZFL 切消下降、长扩张子 TeleKernel） | [ZFL_DESCENT.md](markdown/ZFL_DESCENT.md) · [TELE_EXTENDER_KERNEL.md](markdown/TELE_EXTENDER_KERNEL.md) |
| 了解公共证明接口复用、性能诊断与命名/工程规范 | [ENGINEERING.md](markdown/ENGINEERING.md) · [AGENTS.md](markdown/AGENTS.md) · [ProofNaming.md](markdown/ProofNaming.md) |

---

## 环境配置、构建与缓存

本项目固定使用 **Lean 4.37.1** 工具链（见 [lean-toolchain](lean-toolchain)）。

### 1. 获取预编译缓存（推荐）

CI 仅为 Linux x86-64 和 ARM64 发布与提交匹配的编译缓存。在这两种架构上安装 Lean 工具链与 Python 3.11+ 后，可在项目根目录下载缓存。

```bash
# 下载编辑与证明开发所需的 olean 缓存
python scripts/lean_cache.py get

# 如需同时包含原生对象文件与静态/动态库：
python scripts/lean_cache.py get --kind full
```

关于支持平台、离线恢复与校验机制的详细说明见 [CACHE.md](markdown/CACHE.md)，环境恢复指南见 [RESTORE.md](markdown/RESTORE.md)。

### 2. 本地构建与全源检查

```bash
# 构建默认入口（任何 warning 均会报错失败）
lake --wfail build

# 构建主包的所有模块（需要 Python 3.11+）
python scripts/lean_cache.py build
# 同一轮构建中复用有序导入前缀，适合成组修改的模块
python scripts/lean_cache.py build --reuse --scope YesMetaZFC.SetTheory.Pmax.Iteration
```

全源构建覆盖 `YesMetaZFC.lean` 和 `YesMetaZFC/` 下的所有 Lean 源码，包括 Pmax 等未由根入口导入的模块。`temp/` 下的 `HerbrandCollection` 是独立 Lake 工程，构建命令见[环境恢复指南](markdown/RESTORE.md#独立工程)。

普通构建自动加载检索层共享库。批量编译可省略 `--scope` 覆盖全源，见[导入复用说明](markdown/RESTORE.md#导入复用)。全源构建也可用 `bash scripts/check-all.sh`。

如需同时编译并验证原生目标与库，可运行 `bash scripts/check-all.sh --native`（或 `python scripts/lean_cache.py build --native`）。

---

## 许可证

本项目的原创代码与随附文档采用 [Apache License 2.0](LICENSE) 许可，署名信息见 [NOTICE](NOTICE)。第三方材料如有单独声明，仍遵循其原有许可证。
