# 集合论复宇宙：脱殊复宇宙、Gitman–Hamkins 公理与复复宇宙

[返回模型论总览](../../README.md) · [返回内部模型总览](../Internal/README.md) · [返回力迫导览](../../Forcing/README.md)

本目录（公开汇总入口 [Multiverse.lean](../Multiverse.lean)，命名空间 `YesMetaZFC.SetTheory.Multiverse`）完整形式化现代集合论复宇宙（Multiverse）的三大层次：
1. **Woodin 脱殊复宇宙（Generic Multiverse）**：由给定地模型经集合力迫扩张与地面回退生成的最小同构封闭世界族，以及同一复宇宙中连续统假设 $\mathrm{CH}$ 的双侧一步分裂；
2. **Gitman–Hamkins 复宇宙公理与可计算饱和模型存在定理**：完整形式化 Gitman–Hamkins 定义 1 的八条公理（及 Hamkins 第 9 节的反射原则与 $L$-吸收原则），并在 $\mathrm{ZFC}$ 一致前提下严格构造由外部可数、可计算饱和 $\mathrm{ZFC}$ 模型组成的复宇宙模型；
3. **类塌缩反证与复复宇宙（Multi-multiverse）模型存在定理**：形式化杨睿之《多宇宙观幻觉》中的第一层复宇宙与复复宇宙公理，用可定义类塌缩 $\mathop{\mathrm{Col}}\nolimits(\omega, V^M)$ 严格反证原文漏掉“保 $\mathrm{ZFC}$”条件时的字面版公理无模型，进而证明补齐保 $\mathrm{ZFC}$ 条件后，固定标准系统的可数可计算饱和世界族构成**自观察的复复宇宙模型**。

---

## 核心定理速查

[从有限见证到全局读数](../../../../markdown/Clamps/FiniteToGlobal.zh.md) 说明 [WindowSchedule](WindowSchedule.lean) 的单条消息判据、[WindowPool](WindowPool.lean) 的内部收集障碍和 [WindowType](WindowType.lean) 的同型有限表。[可读范围分类](../../../../markdown/Clamps/Spectra.zh.md) 说明 [ReadSpectrum](ReadSpectrum.lean) 的同模型同型实现与 [PairIdeal](PairIdeal.lean) 的可数模型双列分类。

| 结论 | 源码入口与核心声明 | 数学前提与范围说明 |
| --- | --- | --- |
| **脱殊复宇宙最小性与 $\mathrm{CH}$ 双侧分裂** | [Generic.lean](Generic.lean)：`Gm_reach_d`、`gm_least_l`、`gm_ch_split_l`、`gm_countable_ground_l`、`gm_uncountable_ground_l` | 定义地模型生成的脱殊复宇宙及复宇宙真值 `Gm_truth_d`；证明任意可数 $\mathrm{ZFC}$ 地模型一步分裂出满足 $\mathrm{CH}$ 与 $\neg\mathrm{CH}$ 的两个成员世界，并分别给出可数地模型与不可数小图地模型实例。 |
| **一致纯隶属理论的可数可计算饱和模型存在性** | [SaturatedModels.lean](SaturatedModels.lean)：`gh_ccsm_exists_l`、`gh_countable_hull_l`、`gh_power_saturated_l` | 对任意一致的纯隶属一阶理论 $T$，先由自然数尾超滤超幂实现全部可数一元型，再对万能部分递归程序登记见证取可数初等壳，得到可数可计算饱和模型（CCSM）。 |
| **Gitman–Hamkins 复宇宙模型存在定理** | [Existence.lean](Existence.lean)：`gh_model_exists_l`；公理定义见 [Hamkins.lean](Hamkins.lean)：`Mv_axioms_d` | 若纯隶属 $\mathrm{ZFC}$ 一致（`Consistent ZFC`），则良基小图背景 `gh_sg_m hw` 中全体外部可数且可计算饱和的 $\mathrm{ZFC}$ 世界族 `Gh_family_d` 满足 Gitman–Hamkins 的全部八条复宇宙公理。 |
| **无限制可定义类力迫的幂集破坏反证** | [ClassForcingObstruction.lean](ClassForcingObstruction.lean)：`mv_collapse_bad_poset_l` | 对任意 $\mathrm{ZF}$ 世界 $M$，显式构造可定义类塌缩偏序 $\mathop{\mathrm{Col}}\nolimits(\omega, V^M)$；证明其任意泛型扩张若满足有界分离（`Sep0_schema_d`），则地面 $\omega$ 的像必无幂集，故不加 `preserves_d` 限制的字面版类力迫复宇宙（及复复宇宙）不存在模型。 |
| **保 $\mathrm{ZFC}$ 复复宇宙的自观察模型存在定理** | [IteratedExistence.lean](IteratedExistence.lean)：`mm_model_exists_l`、`mm_sg_observed_l`；公理定义见 [Iterated.lean](Iterated.lean)：`Mm_axioms_d` | 在内外两层均采用完整 Gitman–Hamkins 八条公理（类力迫限定保 $\mathrm{ZFC}$）的前提下，构造含全族参数对角像的点化饱和观察者 $N$，证明与 $N$ 共享同一标准系统的子族 `C = Gh_fixed_d B N` 由 $N \in C$ 自身整族观察，单元素族 $\{C\}$ 满足复复宇宙公理。 |

---

## 架构分层与模块索引

### 1. 观察背景、世界编码与复宇宙公理体系

为同时支持“外层背景观察世界”与“成员世界内部再观察其他世界或整族复宇宙”，世界统一表示为观察背景 `B : Mv_bg_m`（满足 $\mathrm{ZF}$ 且固定内部自然数对象 `B.omega`）中的集合结构码 `Mv_code_m`：

| 模块 | 核心内容与接口 |
| --- | --- |
| [Generic.lean](Generic.lean) | 无编码的抽象脱殊复宇宙 `Gm_world_m`、一步集合力迫关系 `Gm_step_d`、双向同构可达闭包 `Gm_reach_d` 与 $\mathrm{CH}$ 分裂 `gm_ch_split_l`。 |
| [Code.lean](Code.lean) | 集合结构码 `Mv_code_m`、完整内部 $\mathrm{ZFC}$ 证书 `zfc_d`（覆盖非标准长度内部公式的分离与收集模式）、带参数可定义类/关系（`defines_d` / `defines_rel_d`）、跨层读取 `reads_d`、可数性 `countable_d` 及 $\omega$/全宇宙下降链（`ill_omega_d` / `ill_founded_d`）。 |
| [Observation.lean](Observation.lean) | 观察背景 `Mv_bg_m`、切入成员世界内部的背景变换 `inside_l`、可定义内模型/结构可实现性 `realizes_d`（集合码须通过原世界自身全部内部公理检验）、同构成员资格 `member_d` 与跨世界观察 `observes_d`。 |
| [Forcing.lean](Forcing.lean) & [SetForcingClosure.lean](SetForcingClosure.lean) | 编码集合力迫扩张 `Mv_set_extension_d`（在 `mv_set_iso_l` / `gm_coded_step_l` 中证明与标准内部名称商同构）及带参数可定义类偏序 `Mv_poset_m`、类泛型 `generic_d`、遗传集合支撑类名称求值 `valuation_d` 与保 $\mathrm{ZFC}$ 条件 `preserves_d`。 |
| [Embedding.lean](Embedding.lean) | 内部超滤超幂商呈现 `ultrapower_d`、常值函数像 `constant_image_d`、可定义初等嵌入 `embedding_d` 与反向嵌入前驱 `predecessor_d`。 |
| [Hamkins.lean](Hamkins.lean) & [Iterated.lean](Iterated.lean) | Gitman–Hamkins 八公理 `Mv_axioms_d`（类力迫一项要求 `P.preserves_d`）、第 9 节初等秩段反射 `Mv_reflection_d` 与 $L$-吸收原则 `Mv_absorption_d`，以及整族观察谓词 `Mm_observes_d` 与复复宇宙公理 `Mm_axioms_d`。 |

### 2. 可计算饱和性、非标准 $\omega$、内部真值表与往返同构

Gitman–Hamkins 构造的技术核心是将“外部可数可计算饱和性”转化为“相同标准系统 + 相同带参理论 $\implies$ 隶属同构”，并证明非标准 $\mathrm{ZFC}$ 观察者内部的**任意**非空集合结构自动在外部可计算饱和：

| 模块 | 核心内容与接口 |
| --- | --- |
| [Saturation.lean](Saturation.lean)、[SaturatedModels.lean](SaturatedModels.lean) | 递归一元型实现谓词 `Mv_saturated_d`；自然数尾超滤超幂的可数饱和性 `gh_power_saturated_l`；对万能递归枚举器 `Gh_accept_d` 封闭的可数初等壳 `gh_countable_hull_l` 与 CCSM 存在性 `gh_ccsm_exists_l`。 |
| [EffectiveCodes.lean](EffectiveCodes.lean) & [NonstandardOmega.lean](NonstandardOmega.lean) | 语法编码的原始递归性与严格增长界；用原始递归公式列编码任意标准长度的隶属下降链，证明**任意可计算饱和 $\mathrm{KP}$ 模型的内部 $\omega$ 必在外部非标准**（`gh_nonstandard_l`，Gitman–Hamkins 引理 3）。 |
| [TruthTable.lean](TruthTable.lean)、[TruthCorrect.lean](TruthCorrect.lean) | 在观察者内部沿标准自然数解码列构造外部 AST 公式的一阶满足谓词 `True_d`，证明有限赋值推入与全公式外部真值精确对应 `truth_read_l`。 |
| [ObserverSaturation.lean](ObserverSaturation.lean) | 将原始递归函数图嵌入任意 $\mathrm{ZFC}$ 观察者（`primitive_graph_l`）；对递归型的有限前缀可满足性做非标准溢出，证明**非标准 $\mathrm{ZFC}$ 观察者内部的每个集合结构都在外部可计算饱和**（`observer_saturated_l`，Gitman–Hamkins 引理 4）。 |
| [TypeSyntax.lean](TypeSyntax.lean)、[StandardSystem.lean](StandardSystem.lean)、[CodedStandardSystem.lean](CodedStandardSystem.lean)、[BackAndForth.lean](BackAndForth.lean) | 标准数码集合迹定义的标准系统 `Mv_ssy_d`；证明饱和模型的完备带参型属于其标准系统（`gh_type_ssy_l`），非标准观察者内的任意 $\mathrm{KP}$ 集合结构与观察者共享同一标准系统（`gh_coded_ssy_l`）；建立带有限初等匹配锚点的往返同构定理 **`gh_pointed_iso_l` / `gh_iso_l`**（Gitman–Hamkins 引理 6）。 |

**用标准截面读取定义。** [FiniteTests](FiniteTests.lean) 以一张内部有限表命中固定参数下的全部非空可定义子集。[TestBinding](TestBinding.lean) 和 [IndexedTests](IndexedTests.lean) 用原公式编码构造内部索引，标准编号中的单元素行恰好列出全部可定义的候选。[ExtensionTrace](ExtensionTrace.lean) 从内部有限子集回拉得到标准系统保持判准。对旧预测器的应用见[无穷深处的新东西从哪里开始](../../../../markdown/LAVER_NOVELTY.md)。

### 3. 小图背景呈现与 Gitman–Hamkins 八条公理的逐项闭包

在小图宇宙背景 `gh_sg_m hw` 上，首先为每个成员世界 $M$ 在其自身内部构造与其外部同构的可数传递集合副本 $K$（[RankTheory.lean](RankTheory.lean)：`gh_countable_copy_l`），再将一切力迫、超幂与嵌入运算先在 $M$ 内部的 $K$ 上完成，从而天然继承可数性、观察者饱和性与同一标准系统：

| 公理 / 设施 | 对应模块与核心定理 |
| --- | --- |
| **背景关系收集与可数编码** | [Ambient.lean](Ambient.lean)：`gh_sg_rel_l`、`gh_sg_bij_l`、`gh_sg_encode_l`；[NativeTransport.lean](NativeTransport.lean)；[WorldModel.lean](WorldModel.lean)：良基背景公式反编译导出完整内部 $\mathrm{ZFC}$ 证书 `gh_zfc_wf_l` 及非空性 `gh_family_inhabited_l`。 |
| **可数性公理（Countability）** | [RankTheory.lean](RankTheory.lean)：利用非标准 $\omega$ 溢出取得满足全部标准 $\mathrm{ZFC}$ 公理的秩层 $V_\alpha$，取可数初等传递坍塌并由标准系统一致得同构副本 `gh_countable_copy_l`；[DefinedClasses.lean](DefinedClasses.lean)：`gh_sg_countability_l`。 |
| **可实现性公理（Realizability）** | [DefinedClasses.lean](DefinedClasses.lean)：将 $M$ 中的参数可定义类与二元关系拉回内部副本 $K$ 分离成集合结构，由观察者饱和性与标准系统保持证得 `gh_sg_realizes_closed_l`、`gh_sg_realizability_l`。 |
| **集合力迫与保 $\mathrm{ZFC}$ 类力迫** | [SetForcingClosure.lean](SetForcingClosure.lean)：在 $M$ 内枚举 $K$ 的稠密集族构造泛型商并传回 $M$（`gh_sg_forcing_l`）；[ClassGeneric.lean](ClassGeneric.lean)、[ClassNames.lean](ClassNames.lean)、[ClassForcingClosure.lean](ClassForcingClosure.lean)：枚举可定义稠密类构造类泛型及局部支撑求值图，由 `preserves_d` 得 **`gh_sg_class_forcing_l`**。 |
| **反向初等嵌入（Reverse Embedding）** | [ReverseEmbedding.lean](ReverseEmbedding.lean)：沿可定义初等嵌入回拉自然数迹证明目标世界与原世界共享标准系统，由带锚点往返同构 `gh_pointed_iso_l` 将目标识别回原世界并对齐参数（`gh_sg_reverse_embedding_l`）。 |
| **弱/强反向超幂与良基幻觉** | [UltrapowerCopy.lean](UltrapowerCopy.lean)、[UltrafilterExtension.lean](UltrafilterExtension.lean)、[ReverseUltrapower.lean](ReverseUltrapower.lean)：在观察者内取集合函数超幂商并固定超滤常值像往返同构（`gh_sg_strong_reverse_ultrapower_l`、`gh_sg_reverse_ultrapower_l`）；[Mirage.lean](Mirage.lean)：在 $\omega$-超幂的非标准上段中用依赖选择取下降链证得 **`gh_sg_mirage_l`**。 |

### 4. 类塌缩障碍与复复宇宙的自观察模型

| 模块 | 核心内容与接口 |
| --- | --- |
| [ClassDefinition.lean](ClassDefinition.lean)、[ClassCollapse.lean](ClassCollapse.lean)、[CollapseName.lean](CollapseName.lean)、[ClassForcingObstruction.lean](ClassForcingObstruction.lean) | 构造把全体地集合压到 $\omega$ 上的可定义类偏序 `mv_collapse_poset_l` 及任意地集合 $A$ 上限制图的地名称 `mv_collapse_name_l`；在 **`mv_collapse_bad_poset_l`** 中用候选幂集名称的地支撑与局部求值图做有界 Cantor 对角化，证明扩张中 $j(\omega)$ 无幂集。 |
| [ObserverForcingSyntax.lean](ObserverForcingSyntax.lean)、[ObserverAxioms.lean](ObserverAxioms.lean)、[ObserverSetForcing.lean](ObserverSetForcing.lean) | 将可定义类力迫、保 $\mathrm{ZFC}$ 条件、集合力迫、超幂、反向嵌入、可数化与良基幻觉全部编译为观察背景中的纯一阶公式证书 `Mv_observer_formula_d`，并在 `mv_observer_read_l` 中还原为完整的 `Mv_axioms_d`。 |
| [IteratedFamily.lean](IteratedFamily.lean) & [IteratedObserver.lean](IteratedObserver.lean) | 证明固定标准系统子族 `Gh_fixed_d B A` 满足全部八条复宇宙公理（`gh_sg_fixed_l`）；在小图背景的 $\mathcal{P}(\omega) \times \mathcal{P}(\omega \times \omega)$ 上分离代表集参数 $p$ 并核验完整一阶观察证书 `gh_sg_observer_certificate_l`。 |
| [IteratedObserver.lean](IteratedObserver.lean)、[ObserverTheory.lean](ObserverTheory.lean)、[IteratedExistence.lean](IteratedExistence.lean) | 在小图宇宙的尾超幂中取包含 $(p, \omega)$ 对角像的可数可计算饱和初等壳 $N$（`gh_sg_pointed_observer_l`）；利用有限合取句初等反射与观察者内非标准长度溢出（`gh_observer_theory_l`）实现 `Gh_fixed_d B N` 中任意世界的完整理论并通过往返同构识别，最终在 **`mm_model_exists_l`** 中证得单元素复复宇宙模型存在。 |
