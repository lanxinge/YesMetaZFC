# 形式化成果总表（Trophies & Theorem Index）

本表完整登记仓库中已形式化证明的核心定理、关键基础设施接口及其前提边界。

- **语言与推导约定**：
  - **纯隶属语言 ZFC** 指 `PureModel.theory`（语言仅含隶属关系 $\in$、等号 $=$ 与一阶逻辑符号），形式推导使用标准一阶 Hilbert 推导核 `Derives`。
  - **带支撑定义的 ZFC** 指 `intrinsic_zfc_theory`（在纯语言上作保守函数/关系定义扩张的中间工作理论），通过消元翻译 $\tau$ 与纯隶属语言双向连接。
  - **模型语义约定**：除特别注明外，所有模型语义定理均对**任意**满足相应公理的一阶隶属结构成立，允许模型的隶属关系在外部（Lean 元层）非良基，也允许模型内部的自然数集 $\omega$ 在外部非标准。
- **章节导航**：
  1. [ZFC 一致性、独立性与元数学旗舰成果](#1-zfc-一致性独立性与元数学旗舰成果)
  2. [力迫法、超限支撑迭代与 Proper 力迫设施](#2-力迫法超限支撑迭代与-proper-力迫设施)
  3. [内模型、可容许递归与 OD/HOD](#3-内模型可容许递归与-odhod)
  4. [大基数、迭代树、类型博弈与 L(ℝ) ⊨ AD](#4-大基数迭代树类型博弈与-lℝ--ad)
  5. [纯隶属语言 ZFC 的 Rosser 独立句专题](#5-纯隶属语言-zfc-的-rosser-独立句专题)
  6. [可证明性条件 D1–D3、Löb 定理与第二不完备定理](#6-可证明性条件-d1d3löb-定理与第二不完备定理)
  7. [Tarski 真不可定义性定理专题](#7-tarski-真不可定义性定理专题)
  8. [内部数码、证明轨迹反射与底层基础核验](#8-内部数码证明轨迹反射与底层基础核验)

---

## 1. ZFC 一致性、独立性与元数学旗舰成果

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **原生小图 ZFC 模型与一致性** | [SmallGraph/ZFC](../YesMetaZFC/Model/SmallGraph/ZFC.lean)：`sg_models_zfc`、`zfc_consistent` | 在 Lean 元层通过良基有根小图模双模拟取商，显式构造满足完整 ZFC 公理与模式的模型；无任何模型存在或一致性假设。 |
| **完备布尔代数上的布尔值 ZFC 模型** | [Boolean/ZFC](../YesMetaZFC/Model/Boolean/ZFC.lean)：`bv_models_zfc`、`zfc_consistent` | 对任意完备布尔代数构造小名称宇宙并核验完整 ZFC 及所有有限参数模式；由命题布尔代数与 Hilbert 六规则布尔值可靠性导出 ZFC 一致性。 |
| **任意地模型的内部名称泛型商** | [Forcing/InternalChoice](../YesMetaZFC/Model/Forcing/Extension/Choice.lean)：`preserves_zfc_l`；[InternalTruth](../YesMetaZFC/Model/Forcing/Truth/Truth.lean)：`forcing_truth_l` | 允许外部非良基地模型与非标准 $\omega$；在模型内部定义带条件双模拟与商隶属关系，证明完整力迫真值定理、基础公理及全部 ZFC 公理模式保持。 |
| **$\mathrm{ZFC}+\mathrm{CH}$ 力迫模型** | [Forcing/CH](../YesMetaZFC/Model/Forcing/Applications/Continuum/CH.lean)：`ch_forcing_l`、`ch_extension_l`、`ch_model_l` | 任意地模型的可数部分函数闭坍缩扩张满足 $\mathrm{ZFC}+\mathrm{CH}$；结合小图模型的可数初等子模型给出无前提的具体 $\mathrm{ZFC}+\mathrm{CH}$ 模型。 |
| **参数化 Cohen 添加与 $\mathrm{ZFC}+\neg\mathrm{CH}$ 模型** | [Forcing/CohenAdd](../YesMetaZFC/Model/Forcing/Applications/Cohen/Add.lean)：`cohen_extension_l`；[NotCH](../YesMetaZFC/Model/Forcing/Applications/Continuum/NotCH.lean)：`not_ch_extension_l`、`not_ch_model_l` | 在任意地模型中添加 $\kappa$ 个互异新实数并由 CCC 保持所有旧无限基数；取 $\kappa = \omega_2$ 给出满足 $\mathrm{ZFC}+\neg\mathrm{CH}$ 的泛型扩张与具体模型。 |
| **连续统假设（CH）在 ZFC 中的独立性** | [Forcing/CHIndependence](../YesMetaZFC/Model/Forcing/Applications/Continuum/Independence.lean)：`ch_independent_l`、`ch_consistency_l`、`ch_extensions_l` | 在纯隶属语言 `Derives` 推导核中无额外假设地证明 $\mathrm{ZFC} \nvdash \mathrm{CH}$ 且 $\mathrm{ZFC} \nvdash \neg\mathrm{CH}$，并同时给出两侧扩充理论的一致性。 |
| **选择公理（AC）在 ZF 中的独立性** | [Forcing/NoChoice](../YesMetaZFC/Model/Forcing/Applications/Cohen/NoChoice.lean)：`ac_independent_l`、`zf_not_ac_model_l` | Cohen 行族的 $\mathrm{HOD}(A)$ 满足 $\mathrm{ZF}+\neg\mathrm{AC}$。结合原生小图 $\mathrm{ZFC}$ 模型，经 `sound_l` 在 Project 推导核中证明 $\mathrm{ZF}\nvdash\mathrm{AC}$ 且 $\mathrm{ZF}\nvdash\neg\mathrm{AC}$。 |
| **可构造宇宙 $L$ 满足 $\mathrm{ZFC}+\mathrm{GCH}$** | [GCH/Model](../YesMetaZFC/SetTheory/InnerModel/GCH/Model.lean)：`l_model_gch_l` | 仅需背景模型满足 $\mathrm{ZF}$，证明其内部 Jensen 可构造宇宙 $L$ 满足完整的 $\mathrm{ZFC}+\mathrm{GCH}$。 |
| **真类 Woodin 基数下 $L(\mathbb{R}) \models \mathrm{AD}$** | [Determinacy/LReal](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean)：`wd_lr_ad_l` | 任意满足 $\mathrm{ZFC}$ 且内部有真类个 Woodin 基数的模型，其规范相对可构造内模型 $L(\mathbb{R})$ 满足决定性公理（AD）。 |
| **Rosser 双侧独立句** | [PureRosserComplete](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureRosserComplete.lean)：`PureRosser.independent` | 以纯隶属语言 ZFC 一致为前提，构造具体纯闭句 $R$ 使得 $\mathrm{ZFC} \nvdash R$ 且 $\mathrm{ZFC} \nvdash \neg R$。 |
| **可证明性条件 D1–D3 与 Löb 定理** | [PureProvability](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureProvability.lean)：`necessitation_m`、`distribution_m`、`introspection_m`；[PureLoeb](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureLoeb.lean)：`loeb_axiom_m`、`loeb_m` | 对任意纯闭句证明 D1–D3、对象理论内部 Löb 公理及元层 Löb 规则；无需假设一致性或标准模型。 |
| **哥德尔第二不完备定理** | [PureSecondIncompleteness](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureSecondIncompleteness.lean)：`PureProvability.second_incompleteness_m` | 若纯隶属语言 ZFC 一致，则它不能证明对应的对象一致性句子 $\mathrm{Con}_{\mathrm{ZFC}}$。 |
| **纯公式自身编码的带参数不动点与 Tarski 真不可定义性** | [PureFixedPoint](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureFixedPoint.lean)：`fixed_point_m`；[PureTarski](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureTarski.lean)：`undefinable_syntax_m`、`undefinable_parameters_m` | 使用最终纯公式自身的完整 AST 编码构造带任意有限参数的不动点；证明句法版（假定一致）与语义版（任意 ZFC 模型与参数赋值）Tarski 真不可定义性。 |

> **可信依赖边界**：全库生产声明经原始依赖审计，不含任何自定义句法闭合性公理或 `sorryAx`，公理并集仅为 Lean 标准内核公理 `propext`、`Quot.sound` 与 `Classical.choice`。详见 [UNIFIED_VERIFICATION.md](UNIFIED_VERIFICATION.md#当前-lean-公理边界)。

---

## 2. 力迫法、超限支撑迭代与 Proper 力迫设施

详见 [力迫模块导览](../YesMetaZFC/Model/Forcing/README.md) 与 [超限支撑迭代专题说明](../YesMetaZFC/Model/Forcing/ITERATION.md)。

### 2.1 内部名称、规范代表与两步力迫

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **内部混合、最大值原理与全局公理力迫** | [Forcing/InternalMaximum](../YesMetaZFC/Model/Forcing/Maximum/Bounded.lean)：`maximum_l`；[InternalCountermodel](../YesMetaZFC/Model/Forcing/Reflection/Criterion.lean)：`forces_zf_l`、`forces_zfc_l` | 在任意地模型中通过单一混合名称实现全部正条件上的存在量词力迫（Maximum Principle）；$\mathrm{ZF}$ 与 $\mathrm{ZFC}$ 的全部公理和模式分别在自身理论强度下由顶条件全局迫使。 |
| **ZF 强度的全局泛型力迫判据** | [Forcing/InternalGenericCriterion](../YesMetaZFC/Model/Forcing/Reflection/Criterion.lean)：`forces_of_generics_l`；[TwoStepNameForcing](../YesMetaZFC/Model/Forcing/TwoStep/Names/Forcing.lean)：`curry_forces_name_l` | 在 $\mathrm{ZF}$ 下同时反射模型公式与名称参数，将“对所有泛型滤子成立”转化为全局力迫证书；已用于规范配对与二步名称性验证。 |
| **内部累积层级与全局等价类的规范名称** | [SetTheory/CumulativeRank](../YesMetaZFC/SetTheory/CumulativeRank.lean)：`ZF.v_cover_l`；[CumulativeSelection](../YesMetaZFC/SetTheory/CumulativeSelection.lean)：`ZF.v_min_exists_l`；[InternalNameNormal](../YesMetaZFC/Model/Forcing/Maximum/Normal.lean)：`norm_name_exists_l` | 在 $\mathrm{ZF}$ 内构造覆盖全宇宙的累积层级 $V_\alpha$，从最早出现层的候选集中取得全局力迫等号类的唯一规范名称（带幂等证书）。 |
| **ZF 唯一见证混合与确定性 Cohen 后继** | [Forcing/InternalUniqueMaximum](../YesMetaZFC/Model/Forcing/Maximum/Unique.lean)：`unique_maximum_l`；[CohenNames](../YesMetaZFC/Model/Forcing/Applications/Cohen/Names.lean)：`cohen_names_l`；[IterationCohen](../YesMetaZFC/Model/Forcing/Applications/Cohen/Successor.lean)：`row_cohen_unique_l` | 对满足存在唯一性的公式，在 $\mathrm{ZF}$ 内通过有界局部见证池混合出唯一规范名称；使完整 Cohen 名称三元组与坐标后继偏序由一阶公式唯一确定。 |
| **两步泛型分解与阶段完全嵌入** | [Forcing/TwoStepComposition](../YesMetaZFC/Model/Forcing/TwoStep/Generic/Composition.lean)：`two_step_compose_l`；[TwoStepEmbedding](../YesMetaZFC/Model/Forcing/TwoStep/Embedding.lean)：`two_step_embed_l` | 实现两阶段泛型滤子的双向分解与精确恢复；由顶名称构造阶段完全嵌入图，并证明极大反链保持、恒等嵌入与复合律。 |
| **全局参数化 Cohen 后继步** | [Forcing/CohenIteration](../YesMetaZFC/Model/Forcing/Applications/Cohen/TwoStep.lean)：`cohen_step_l` | 对任意添加量名称一次性装配全局条件集、序关系、顶名称与阶段完全嵌入；每个泛型解释均具备 CCC、基数保持与指定基数的新实数族。 |
| **阶段名称搬运、原子保持与扩张嵌入** | [Forcing/StageNames](../YesMetaZFC/Model/Forcing/Stage/Names.lean)：`stage_nmap_l`、`stage_nmap_comp_l`、`stage_nmap_id_l`；[StageAtomic](../YesMetaZFC/Model/Forcing/Stage/Atomic/Basic.lean)：`nmap_eq_l`、`nmap_mem_force_l`；[StageExtension](../YesMetaZFC/Model/Forcing/Stage/Extension.lean)：`stage_extension_l` | 在 $\mathrm{ZF}$ 内证明沿完全嵌入搬运名称的递归图存在唯一性与严格复合律；证明完全嵌入双向保持等号与隶属力迫，自动回拉泛型并构造扩张间的隶属满覆盖单射。 |
| **二步名称转换、双重求值与关系规范化** | [TwoStepNameInterpretation](../YesMetaZFC/Model/Forcing/TwoStep/Names/Interpretation.lean)：`two_step_name_l`、`curry_val_entry_l`；[TwoStepValuation](../YesMetaZFC/Model/Forcing/TwoStep/Names/Valuation.lean)：`two_step_valuation_l`；[InternalOrderCongruence](../YesMetaZFC/Model/Forcing/Truth/OrderCongruence.lean)：`forces_order_l` | 在 $\mathrm{ZF}$ 内构造二步名称向第一阶段扩张内第二阶段名称的唯一转换及双重求值递归；证明删除第二阶段关系域外条目不改变任何公式的力迫。 |
| **单次二步扩张与分步双重扩张同构** | [Forcing/TwoStepIsomorphism](../YesMetaZFC/Model/Forcing/TwoStep/Names/Isomorphism.lean)：`two_step_iso_l`；[TwoStepFlatValue](../YesMetaZFC/Model/Forcing/TwoStep/Flatten/Value.lean)：`flat_value_l` | 在 $\mathrm{ZF}$ 内通过三层条目递归将任意第二阶段名称摊平为二步名称并还原求值，构造单次二步扩张 $\mathcal{M}[G * H]$ 与分步扩张 $\mathcal{M}[G][H]$ 的隶属同构双射。 |

### 2.2 任意内部长度支撑迭代、CCC 保持与可数闭保持

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **支撑迭代的坐标后继与跨阶段投影拼接** | [Forcing/IterationStage](../YesMetaZFC/Model/Forcing/Iteration/Stage/Basic.lean)：`row_zero_l`、`row_successor_l`；[IterationProjection](../YesMetaZFC/Model/Forcing/Iteration/Condition/Projection.lean)：`Row_link_d`、`row_link_comp_l`；[IterationSplice](../YesMetaZFC/Model/Forcing/Iteration/Condition/Splice.lean)：`row_splice_supp_l` | 以部分函数统一表示零阶段与任意名称后继，保持旧条件完全嵌入、公共顶与精确前缀；构造单调限制投影与保留原尾部的加强拼接（有限/可数支撑拼接仅需 $\mathrm{ZF}$）。 |
| **模型内阶段序列的有限/可数支撑极限** | [Forcing/IterationLimit](../YesMetaZFC/Model/Forcing/Iteration/Limit/Basic.lean)：`row_limit_l`、`row_system_limit_l`；[IterationSystemSuccessor](../YesMetaZFC/Model/Forcing/Iteration/Stage/SystemSuccessor.lean)：`row_system_successor_l` | 从模型内部阶段序列构造有限或可数支撑极限偏序、各旧阶段的完全嵌入与保留尾部的条件加强；极限写回序列后可继续追加名称后继。 |
| **后继与极限偏序的确定性唯一构造** | [Forcing/InternalNameHull](../YesMetaZFC/Model/Forcing/Maximum/UniqueRules.lean)：`name_hull_exists_l`；[IterationNext](../YesMetaZFC/Model/Forcing/Iteration/Stage/Next.lean)：`row_next_unique_l`；[IterationLimitSyntax](../YesMetaZFC/Model/Forcing/Iteration/Limit/Syntax.lean)：`row_limit_unique_l` | 给定具体名称输入后，最小混合闭名称库、二步偏序、坐标后继与支撑极限对象均由一阶公式唯一确定。 |
| **任意内部序数长度的完整支撑迭代** | [Forcing/IterationRecursion](../YesMetaZFC/Model/Forcing/Iteration/Recursion/Basic.lean)：`row_iteration_l`、`row_iteration_unique_l`、`row_iteration_step_l`、`cohen_iteration_l` | 给定可读取全部历史的一阶后继规则，在 $\mathrm{ZF}$ 内按超限递归构造任意内部序数长度的有限/可数支撑迭代系统，证明字面唯一性、前缀方程及参数化 Cohen 实例。 |
| **有限支撑直接并与 CCC 迭代保持** | [Forcing/IterationDirectUnion](../YesMetaZFC/Model/Forcing/Iteration/FiniteSupport/DirectUnion.lean)：`row_limit_union_l`；[IterationRecursionCCC](../YesMetaZFC/Model/Forcing/Iteration/FiniteSupport/RecursionCCC.lean)：`row_iteration_ccc_exists_l`；[CohenIterationCCC](../YesMetaZFC/Model/Forcing/Applications/Cohen/FiniteSupport.lean)：`cohen_iteration_ccc_l` | 在 $\mathrm{ZF}$ 内刻画非空阶段系统的有限支撑直接并；在 $\mathrm{ZFC}$ 内证明二步与有限支撑极限的 CCC 保持，由内部超限归纳装配全阶段 CCC（含参数化 Cohen 迭代实例）。 |
| **可数闭二步与坐标后继保持** | [TwoStepClosed](../YesMetaZFC/Model/Forcing/TwoStep/Closed.lean)：`two_step_chain_bound_l`、`two_step_closed_l`；[IterationClosedSuccessor](../YesMetaZFC/Model/Forcing/Iteration/Closed/Successor.lean)：`row_next_chain_bound_l`、`row_next_closed_l` | 对模型内部的下降条件链构造公共下界，并原样保留已压住整条链的指定前缀；从被迫可数闭性与名称链导出后继阶段的可数闭性。 |
| **完整可数支撑迭代的可数闭保持** | [IterationClosedInduction](../YesMetaZFC/Model/Forcing/Iteration/Closed/Induction.lean)：`row_cl_induction_l`、`row_iteration_closed_l`、`row_iteration_closed_exists_l` | 通过链支撑并的有界/共尾分情况分析与相容前缀融合构造任意极限阶段下界，由一阶公式超限归纳证明全阶段可数闭性与完整区间保持。 |
| **参数化可数闭坍缩迭代与序列反射** | [CollapseIteration](../YesMetaZFC/Model/Forcing/Collapse/Iteration.lean)：`collapse_two_step_closed_l`、`row_collapse_closed_l`、`collapse_iteration_closed_l`、`collapse_iteration_preserves_l` | 由两组集合参数与内部长度直接构造可数支撑坍缩迭代；各阶段泛型扩张均满足 $\mathrm{ZFC}$，且不增加新实数、旧目标上的 $\omega$-函数或旧集合的新可数子集。 |

### 2.3 内部反射、初等子模型与 Proper 迭代保持

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **Lévy 有限公式反射** | [SetTheory/LevyReflection](../YesMetaZFC/Model/SetTheory/LevyReflection.lean)：`ZF.lr_finite_l`、`ZF.lr_reflect_l` | 在纯 $\mathrm{ZF}$ 中构造包含任意给定集合的累积层 $V_\alpha$，同时对层内全部参数赋值反射给定的有限公式族（无需额外反射公理或选择公理）。 |
| **内部集合结构编码与递归满足关系** | [SetTheory/Internal](../YesMetaZFC/Model/SetTheory/Internal.lean)：`smdl_satisfaction_l`、`source_satisfaction_l`、`scode_numbering_l` | 在 $\mathrm{ZF}$ 内构造集合结构码、全体内部有限指令公式码、到内部 $\omega$ 的规范单射编号及完整递归真值表，并支持宿主 AST 公式的自动编译。 |
| **内部 Skolem 闭包与可数初等子模型** | [SetTheory/Internal/Skolem](../YesMetaZFC/Model/SetTheory/Reflection/RankSkolem.lean)：`ssk_hull_l`；[ElementaryHull](../YesMetaZFC/Model/SetTheory/Embedding/ElementaryTrace.lean)：`selem_hull_l`；[TarskiVaught](../YesMetaZFC/Model/SetTheory/Internal/TarskiVaught.lean)：`selem_iff_tv_l` | 在 $\mathrm{ZF}$ 下证明内部 Tarski–Vaught 判据；在 $\mathrm{ZFC}$ 下构造包含任意内部可数种子的可数初等子模型（保持全体内部公式码与完整内部赋值）。 |
| **可定义类上的内部依赖选择** | [ClassChoice](../YesMetaZFC/Model/SetTheory/ClassChoice.lean)：`class_indexed_choice_l` | 在 $\mathrm{ZFC}$ 中利用反射见证闭包构造秩界，再结合集合选择与内部 $\omega$ 归纳生成类关系上的 $\omega$-选择序列（无需全局选择公理）。 |
| **内部主条件、CCC 与可数闭的 Properness** | [Forcing/InternalProper](../YesMetaZFC/Model/Forcing/Proper/Basic.lean)：`ccc_proper_l`、`proper_mstr_l`；[InternalClosedProper](../YesMetaZFC/Model/Forcing/Closed/Proper.lean)：`closed_proper_l`；[CohenProper](../YesMetaZFC/Model/Forcing/Applications/Cohen/Proper.lean)：`cohen_names_proper_l` | 构造可数主条件 club，证明任意 CCC 偏序与任意可数闭预序均满足 Properness，并为参数化 Cohen 名称与坍缩规则提供全局 Properness 证书。 |
| **全内部 $N[G] \prec X[G]$ 初等提升** | [Forcing/InternalGenericElementaryHull](../YesMetaZFC/Model/Forcing/Proper/Generic/ElementaryHull.lean)：`ng_elementary_hull_l` | 从 Properness 与可数种子自动构造传递集 $X$、内部可数初等子模型 $N \prec X$ 及主加强 $q$，使每个接受 $q$ 的泛型滤子 $G$ 满足全内部初等提升 $N[G] \prec X[G]$。 |
| **$H(\chi)$ 对应、二步主条件分解与统一阶段模型** | [InternalHereditaryHull](../YesMetaZFC/Model/Forcing/Proper/Hereditary/Hull.lean)：`ng_hchi_hull_l`；[TwoStepMasterExtension](../YesMetaZFC/Model/Forcing/TwoStep/Proper/Extension.lean)：`two_step_master_extension_l`；[TwoStepMasterDecomposition](../YesMetaZFC/Model/Forcing/TwoStep/Proper/Decomposition.lean)：`two_step_master_iff_l`、`two_step_master_decompose_l`；[InternalGenericFamily](../YesMetaZFC/Model/Forcing/Proper/Family/Basic.lean)：`ng_family_hull_l` | 建立 $H(\chi)$ 双向泛型对应，证明二步 $N$-主条件当且仅当首坐标为主条件且迫使第二坐标为 $N[G]$-主条件；构造同一个内部可数模型 $N$ 同时支持其所有成员阶段的 $N[G] \prec H(\chi)[G]$ 提升。 |
| **商名称投影、固定前缀见证与稠密选择** | [IterationProjectionName](../YesMetaZFC/Model/Forcing/Iteration/Names/ProjectionName.lean)：`row_project_name_l`；[IterationQuotientTransfer](../YesMetaZFC/Model/Forcing/Iteration/Names/QuotientTransfer.lean)：`row_quot_transfer_l`；[InternalNamePool](../YesMetaZFC/Model/Forcing/Maximum/UniqueRules.lean)：`name_pool_mix_l`；[IterationWitness](../YesMetaZFC/Model/Forcing/Iteration/Names/Witness.lean)：`row_next_witness_l`；[IterationDenseName](../YesMetaZFC/Model/Forcing/Iteration/Names/DenseName.lean)：`row_dense_name_l` | 在 $\mathrm{ZF}$ 内构造前缀商名称与尾部加强复合；在保持指定主前缀字面不变的前提下，构造随泛型变化的后继商条件主加强及进入 $N$ 内稠密集的加强名称。 |
| **相邻后继与有限区间的 Proper 迭代引理** | [IterationProperSuccessor](../YesMetaZFC/Model/Forcing/Iteration/Proper/Successor.lean)：`row_step_proper_name_l`；[IterationSuccessorGeneric](../YesMetaZFC/Model/Forcing/Iteration/Proper/SuccessorGeneric.lean)：`row_step_pil_l`；[IterationProperLemma](../YesMetaZFC/Model/Forcing/Iteration/Proper/Lemma.lean)：`row_pil_id_l`、`row_pil_comp_l`；[IterationProperDense](../YesMetaZFC/Model/Forcing/Iteration/Proper/Dense.lean)：`row_pil_dense_l`；[IterationProperFamily](../YesMetaZFC/Model/Forcing/Iteration/Proper/Model/Family.lean)：`row_pr_family_l`；[IterationProperRule](../YesMetaZFC/Model/Forcing/Iteration/Proper/Model/Rule.lean)：`row_iteration_pr_prepare_l`；[IterationProperNatural](../YesMetaZFC/Model/Forcing/Iteration/Proper/Natural.lean)：`row_pil_nat_l` | 建立相邻后继的内部迭代引理 `Row_pil_d`、区间复合律与稠密加强；收集全部辅助名称构造共同初等子模型 $N$，并由内部 $\omega$ 归纳导出全部内部有限区间的迭代引理。 |
| **可数支撑前缀融合与极限主融合** | [Forcing/IterationFusion](../YesMetaZFC/Model/Forcing/Iteration/Fusion/Basic.lean)：`row_fusion_l`；[IterationFusionRestriction](../YesMetaZFC/Model/Forcing/Iteration/Fusion/Restriction.lean)：`row_fusion_reconstruct_l`；[IterationModelSequence](../YesMetaZFC/Model/Forcing/Iteration/Proper/Model/Sequence.lean)：`row_model_sequence_l`；[IterationPrefixStep](../YesMetaZFC/Model/Forcing/Iteration/Proper/Prefix/Step.lean)：`row_cut_step_l`；[IterationPrefixLimit](../YesMetaZFC/Model/Forcing/Iteration/Proper/Prefix/Limit.lean)：`row_cut_fusion_l`；[IterationThreadOmega](../YesMetaZFC/Model/Forcing/Iteration/Proper/Thread/Omega.lean)：`row_pr_omega_thread_l`；[IterationThreadCoherence](../YesMetaZFC/Model/Forcing/Iteration/Proper/Thread/Coherence.lean)：`row_pr_coherent_l`；[IterationThreadComparison](../YesMetaZFC/Model/Forcing/Iteration/Proper/Thread/Comparison.lean)：`row_pr_bound_l`；[IterationThreadMaster](../YesMetaZFC/Model/Forcing/Iteration/Proper/Thread/Master.lean)：`row_pr_master_fusion_l`；[IterationProperOmega](../YesMetaZFC/Model/Forcing/Iteration/Proper/Omega.lean)：`row_pr_omega_l` | 证明内部可数共尾前缀族具有唯一的并条件（fusion）；构造共尾于 $\sup(N \cap \beta)$ 的阶段列与 $N$ 内稠密集枚举，证明 $N$ 中条件的支撑位于该上确界以下；生成相容主前缀序列，保持早期名称比较并融合出极限主条件。 |
| **任意内部长度的完整区间迭代引理与全阶段 Proper 保持** | [IterationProperInduction](../YesMetaZFC/Model/Forcing/Iteration/Proper/Induction.lean)：`row_pr_induction_l`、`row_iteration_pr_l`、`row_iteration_pr_exists_l`；[IterationProper](../YesMetaZFC/Model/Forcing/Iteration/Proper/Preservation.lean)：`row_iteration_proper_l`、`row_iteration_proper_exists_l`；[CohenIterationProper](../YesMetaZFC/Model/Forcing/Applications/Cohen/CountableSupport.lean)：`cohen_iteration_pil_l`、`cohen_iteration_proper_l`；[CollapseIteration](../YesMetaZFC/Model/Forcing/Collapse/Iteration.lean)：`collapse_iteration_pil_l` | 由一阶公式超限归纳统一零、后继与任意极限阶段，对同一个初等子模型 $N$ 证明全部内部区间的 Proper 迭代引理；通过三张闭包图的交集 club 证明**可数支撑迭代全阶段保持 Properness**（含 Cohen 与闭坍缩的参数化实例）。 |
| **Proper 扩张的可数覆盖、$\omega_1$ 保持与可数共尾性保持** | [InternalProperCountable](../YesMetaZFC/Model/Forcing/Proper/Preservation/Countable.lean)：`proper_countable_l`、`proper_omega_one_l`；[InternalProperCoverValue](../YesMetaZFC/Model/Forcing/Proper/Preservation/CoverValue.lean)：`proper_countable_cover_l`、`proper_set_cover_l`；[InternalProperCofinality](../YesMetaZFC/Model/Forcing/Proper/Preservation/Cofinality.lean)：`proper_cf_omega_l`、`proper_countable_bounded_l`；[IterationProperPreservation](../YesMetaZFC/Model/Forcing/Iteration/Proper/Extension.lean)：`row_iteration_preserves_l` | 证明 Proper 扩张中旧集合的新可数子集必有地模型内部可数的旧子集覆盖（`proper_set_cover_l`），由此导出旧集合可数性反射、$\omega_1$ 保持、$\operatorname{cf}(\alpha) = \omega$ 双向保持及 $\operatorname{cf}(\alpha) > \omega$ 时的严格旧上界；已自动装配至可数支撑迭代的全部阶段。 |

---

## 3. 内模型、可容许递归与 $\mathrm{OD}/\mathrm{HOD}$

总入口为 `YesMetaZFC.SetTheory.InnerModel`；详细背景说明与待扩展任务见 [内模型导览](../YesMetaZFC/SetTheory/InnerModel/README.md)。

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **Jensen $J$ 层级与可构造公理 $V=L$** | [Jensen/Constructibility](../YesMetaZFC/SetTheory/InnerModel/Jensen/Constructibility.lean)：`l_model_kpl_l`、`l_model_kpi_l` | 在 $\mathrm{KPi}$（$\mathrm{KP}$ + 完整公式成员归纳）下构造 $J_\alpha$ 并类模型 $L$，证明其满足 $\mathrm{KP} + V=L$ 及完整公式成员归纳。 |
| **$\Delta_1$ 可定义性与 $J$-搜索可计算性等价** | [Computation/Readback](../YesMetaZFC/SetTheory/InnerModel/Computation/Readback.lean)：`cd_equiv_l` | 在 $\mathrm{KPi} + V=L$ 下证明互补 $\Sigma_1$ 正规形与总 $J$-搜索布尔程序双向编译等价；基础运算与 $\Delta_0$ 判定仅需 $\mathrm{KP}$。 |
| **$J_\alpha$ 层的统一局部 $\Sigma_1$ 良序** | [Order/Statement](../YesMetaZFC/SetTheory/InnerModel/Order/Statement.lean)：`jh_order_model_l`；[Uniform](../YesMetaZFC/SetTheory/InnerModel/Order/Uniform.lean)：`jh_local_sigma1_l` | 在 $\mathrm{KPi}$ 下构造同一无参数 $\Sigma_1$/$\Delta_1$ 良序公式，在每个非空 $J_\alpha$ 层内无需可容许性假设即可定义全局良序，且每个元素的完整前驱初段属于同层。 |
| **$\Sigma_1$ 凝聚引理及高度界** | [Condensation/Size](../YesMetaZFC/SetTheory/InnerModel/Condensation/Size.lean)：`jc_bounded_condensation_l` | 在 $\mathrm{KPi}$ 下证明任意内部大小的 $\Sigma_1$ 初等子结构坍缩为唯一 $J_\beta$ 层，返回高度单射 $\beta \to X$ 并逐点固定传递参数的子集。 |
| **$L$ 满足 $\mathrm{ZFC} + \mathrm{GCH}$** | [GCH/Model](../YesMetaZFC/SetTheory/InnerModel/GCH/Model.lean)：`l_model_gch_l` | 仅需背景满足 $\mathrm{ZF}$；幂集、后继基数 $\kappa^+$ 与等势双射均在同一内模型 $L$ 内部解释。 |
| **相对 Jensen 构造与规范 $L(\mathbb{R})$** | [Relative/LReal](../YesMetaZFC/SetTheory/InnerModel/Relative/TruthSyntax.lean)：`lr_model_l`、`lr_model_zf_l` | 仅需背景满足 $\mathrm{ZF}$；以 $\mathrm{TC}(\{\mathbb{R}\})$ 为起层的相对 Jensen 并类满足完整 $\mathrm{ZF}$，保留全部序数与全部实数（层递归与统一层界仅需 $\mathrm{KPi}$）。 |
| **内部 $\mathrm{OD}/\mathrm{HOD}$ 与 $\Sigma_2$ 定义证书** | [OD/Complexity](../YesMetaZFC/SetTheory/InnerModel/OD/Complexity.lean)、[HOD/Definition](../YesMetaZFC/SetTheory/InnerModel/HOD/Definition.lean)：`od_sigma_sat_l`、`hod_sigma_sat_l` | 在 $\mathrm{ZF}$ 下构造内部 $V_\theta$ 层满足关系、典范单序数定义码、与标准公式唯一可定义性的等价对应，以及 $\mathrm{OD}/\mathrm{HOD}$ 成员的显式 $\Sigma_2$ 公式。 |
| **参数化内模型 $\mathrm{HOD}[A]$ 与 $\mathrm{HOD}(A)$** | [HOD/BracketChoice](../YesMetaZFC/SetTheory/InnerModel/HOD/BracketChoice.lean)：`hb_model_zfc_l`；[Models](../YesMetaZFC/SetTheory/InnerModel/HOD/Models.lean)：`hp_model_zf_l` | 仅需背景满足 $\mathrm{ZF}$；固定整集参数的 $\mathrm{HOD}[A]$ 满足 $\mathrm{ZFC}$，允许 $A$ 的内部有限序列作参数的 $\mathrm{HOD}(A)$ 满足 $\mathrm{ZF}$。 |
| **弱齐性力迫下的 $\mathrm{HOD}$ 比较与 Cohen 实例** | [Homogeneous/HOD](../YesMetaZFC/Model/Forcing/Homogeneous/HOD.lean)：`whom_hod_comparison_l`、`whom_hb_comparison_l`；[Cohen/HOD](../YesMetaZFC/Model/Forcing/Applications/Cohen/HOD.lean)：`cohen_hod_comparison_l` | 在 $\mathrm{ZF}$ 下，若力迫偏序呈现属于 $\mathrm{OD}$（或 $\mathrm{OD}[A]$）且弱齐性，则泛型扩张的 $\mathrm{HOD}$（或 $\mathrm{HOD}[e(A)]$）包含于地模型相应类的嵌入像；已提供任意序数添加量的 Cohen 实例。 |

---

## 4. 大基数、迭代树、类型博弈与 $L(\mathbb{R}) \models \mathrm{AD}$

总入口为 `YesMetaZFC.SetTheory.LargeCardinal`；证明大纲见 [LR_AD.md](LR_AD.md) 与 [大基数模块导览](../YesMetaZFC/SetTheory/LargeCardinal/README.md)。

### 4.1 可数传递壳、Woodin 基数、短扩展器与内部超幂

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **可数传递壳与全内部初等嵌入** | [ElementaryHull](../YesMetaZFC/Model/SetTheory/Embedding/ElementaryTrace.lean)：`selem_hull_collapse_l` | 在 $\mathrm{ZFC}$ 中从任意传递隶属结构及可数种子构造可数初等壳与传递坍塌；坍塌和同构的全内部公式码保持仅需 $\mathrm{ZF}$。 |
| **可数传递壳的全内部码分离、收集与统一化** | [UniformizationHull](../YesMetaZFC/Model/SetTheory/Internal/UniformizationHull.lean)：`h_uniform_hull_l`；[SeparationHull](../YesMetaZFC/Model/SetTheory/Internal/SeparationHull.lean)：`v_separation_hull_l` | 在 $\mathrm{ZFC}$ 中从可数种子自动选择正则 $H(\chi)$，构造同时具备全部内部代码分离、收集与统一化的可数传递模型（极限 $V_\alpha$ 层另有分离实例）。 |
| **全内部程序的逐点解释与源内真值逆像** | [Pointwise](../YesMetaZFC/Model/SetTheory/Types/PointwiseWitness.lean)：`pe_compile_l`、`sc_pe_trace_l` | 构造新程序、旧根翻译表与源内真值集（允许非标准程序码）；常值代表与源内对角见证直接服务于源内部 Łoś 定理。 |
| **Woodin 基数与 $L(\mathbb{R}) \models \mathrm{AD}$ 的对象陈述** | [Woodin](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean)、[Relative/Determinacy](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffQuerySound.lean) | 以全内部公式码定义带谓词初等嵌入，以内部策略定义 AD，建立一阶句子与模型语义的精确对应。 |
| **Woodin 基数下可测基数无界** | [Measurable](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/SourceProjection.lean)：`woodin_measurable_above_l` | 在 $\mathrm{ZF}$ 中从 $A$-strong Woodin 定义构造 $\alpha < \kappa < \delta$ 上的非主 $\kappa$-完备超滤；真类个 Woodin 基数推出真类个可测基数。 |
| **有限支撑测度族与分量约化幂商** | [SupportConstruction](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinExtender.lean)：`woodin_components_l`；[ReducedPower/Los](../YesMetaZFC/Model/SetTheory/ReducedPower/Los.lean)：`rp_los_assignment_l` | 在 $\mathrm{ZF}$ 中构造有限支撑 $\kappa$-完备测度、协调律与分量商；在 $\mathrm{ZFC}$ 下对全背景内部函数代表族证明全部内部公式码的 Łoś 定理。 |
| **传递源内部的相对派生超滤与商** | [SourceMeasure](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/DerivedPredicate.lean)：`ed_source_model_l`；[SourceSatisfaction](../YesMetaZFC/Model/SetTheory/ReducedPower/RelationNormalize.lean)：`rs_los_assignment_l` | 在 $\mathrm{ZF}$ 中构造传递源内部子集代数、派生超滤、源代表族与商；给定传递源的全内部收集/统一化模式，在 $\mathrm{ZF}$ 中证明完整内部 Łoś 定理。 |
| **源分量的初等交换图与定向系统直接极限** | [SourceProjection](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/SourceProjection.lean)：`es_source_projection_l`；[DirectedSystem](../YesMetaZFC/Model/SetTheory/DirectedSystem/Overview.lean)：`di_limit_exists_l`、`di_elementary_limit_l`、`di_sigma_wf_l` | 从有限支撑协调律构造源内超幂、常值初等嵌入与分量过渡初等映射；在 $\mathrm{ZF}$ 中构造有限定向系统的初等直接极限，并在 $\mathrm{ZF}+\mathrm{DC}$ 下证明可数定向良基系统的极限良基性。 |
| **完备测度的良基分量与有限支撑扩展器极限** | [WellFoundedComponents](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinExtender.lean)：`woodin_wf_components_l`、`rp_wf_l`；[ExtenderSystem](../YesMetaZFC/SetTheory/LargeCardinal/Extender/Ultrapower.lean)：`ep_system_exists_l`；[ExtenderWellFounded](../YesMetaZFC/SetTheory/LargeCardinal/Extender/WellFounded.lean)：`ep_limit_wf_l`；[ExtenderDerivedLimit](../YesMetaZFC/SetTheory/LargeCardinal/Extender/DerivedLimit.lean)：`woodin_extender_l` | 在 $\mathrm{ZF}+\mathrm{DC}$ 中由可数共同纤维排除分量与整个直接极限上的内部下降链；Woodin 入口采用 $V_\delta$ 源，返回完整初等极限、传递坍塌与向原目标的关系因子。 |
| **通用短扩展器、不可达支撑与最大强度证书** | [Extender](../YesMetaZFC/SetTheory/LargeCardinal/Extender/Overview.lean)；[WoodinExtender](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinExtender.lean)：`woodin_short_l`；[WoodinStrength](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinTypeStep.lean)：`woodin_rank_strength_l`；[ExtenderExactStrength](../YesMetaZFC/SetTheory/LargeCardinal/Extender/RawExactHistory.lean)：`Ex_strength_d`；[ExtenderStrengthRank](../YesMetaZFC/SetTheory/LargeCardinal/Extender/StrengthRank.lean)：`Ex_strength_d.rank_l`；[SourceInaccessibleRank](../YesMetaZFC/Model/SetTheory/Source/RankSizeInitial.lean)：`Sc_inaccessible_d.rank_l` | 在 $\mathrm{ZF}$ 中核验短扩展器的正规性、临界点种子、可数共同纤维与 $E(A) = j(A) \cap L^{<\omega}$ 识别；在 $\mathrm{ZFC}$ 中构造不可达最大强度 $L$ 的扩展器，并证明不可达性与最大强度沿初等图及严格极限秩段截断保持。 |

### 4.2 跨模型扩展器复制、迭代树与 nice $\omega$-树返回定理

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **传递后继源保持与小传递模型的跨源编码还原** | [ExtenderSource](../YesMetaZFC/SetTheory/LargeCardinal/Extender/Trace.lean)：`Ep_source_d.successor_l`；[ExtenderCollapse](../YesMetaZFC/SetTheory/LargeCardinal/Extender/Ultrapower.lean)：`ep_collapse_l`；[ExtenderModelCode](../YesMetaZFC/SetTheory/LargeCardinal/Extender/TreeBranch.lean)：`ep_transitive_code_l`；[SourceCollapse](../YesMetaZFC/Model/SetTheory/Source/Presentation.lean)：`sc_h_collapse_l` | 在 $\mathrm{ZF}$ 中沿完整内部初等嵌入保持源模型的全部闭包性质；仅需有限 $\kappa$-幂子集的单向包含，即可由源内双射 $\kappa \to B$ 构造关系码并在目标模型内坍缩还原同一传递集 $B$。 |
| **跨模型扩展器施加、双映射复制与支撑一致性** | [ExtenderCopyApplication](../YesMetaZFC/SetTheory/LargeCardinal/Extender/CopyApplication.lean)：`ep_copy_apply_l`、`ep_owned_copy_l`；[ExtenderSuccessorApplication](../YesMetaZFC/SetTheory/LargeCardinal/Extender/SuccessorApplication.lean)：`Ex_short_d.successors_l`；[ExtenderCopySuccessor](../YesMetaZFC/SetTheory/LargeCardinal/Extender/CopySuccessor.lean)：`ep_copy_successor_l` | 在 $\mathrm{ZFC}$ 中构造两侧源内部超幂及唯一初等复制映射 $\tau([a,f]) = [\sigma(a), \pi(f)]$，保持常值交换方块；当支撑秩段带内部枚举时，证得 $k(L) = \sigma(L)$ 且在整个 $j(\kappa)+1$ 上一致。 |
| **正则秩段超幂识别、有界超幂计算与小传递集复制一致性** | [EmbeddingSetRestriction](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/EmbeddingSetImage.lean)：`ep_set_restriction_l`；[ExtenderRankImage](../YesMetaZFC/SetTheory/LargeCardinal/Extender/RankAgreement.lean)：`it_ultra_rank_l`、`it_ultra_rank_agree_l`；[ExtenderBoundedCollapse](../YesMetaZFC/SetTheory/LargeCardinal/Extender/RawOwnedCopy.lean)：`it_ultra_owned_image_l`；[ExtenderCopyBounded](../YesMetaZFC/SetTheory/LargeCardinal/Extender/CopyBounded.lean)：`ep_copy_bounded_l`；[ExtenderCopySubsets](../YesMetaZFC/SetTheory/LargeCardinal/Extender/CopySubsets.lean)：`ep_copy_subsets_l`；[ExtenderSetCopy](../YesMetaZFC/SetTheory/LargeCardinal/Extender/SetCopy.lean)：`ep_set_copy_l` | 证明 $\operatorname{Ult}(V_\alpha, E) = j(V_\alpha)$ 及两源共享正则秩段时的超幂一致性；在所属源内还原有界超幂与求值图，证得复制映射在全部有限 $L$-幂子集及整个小传递集合上与 $\sigma$ 逐点一致。 |
| **可数超幂编号、秩段限制、树枝绝对性与跨源 Skolem 调整** | [ExtenderPresentation](../YesMetaZFC/SetTheory/LargeCardinal/Extender/CopySuccessor.lean)：`ep_countable_ultra_l`、`ep_copy_countable_restriction_l`；[ExtenderRankLocal](../YesMetaZFC/SetTheory/LargeCardinal/Extender/RankLift.lean)：`It_local_d.rank_l`；[RelativeRankSegment](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/RelativeRankSegment.lean)：`Er_level_d.restriction_l`；[ExtenderTreeBranch](../YesMetaZFC/SetTheory/LargeCardinal/Extender/TreeBranch.lean)：`Ep_source_d.tree_branch_l`；[ExtenderEmbeddingCountable](../YesMetaZFC/SetTheory/LargeCardinal/Extender/EmbeddingCountable.lean)：`Ep_source_d.at_tree_l`；[ExtenderSkolemStep](../YesMetaZFC/SetTheory/LargeCardinal/Extender/SkolemStep.lean)：`ep_skolem_rank_step_l` | 在复制目标内回收原超幂 $P \in P'$ 及其可数编号；证明传递源中前缀树分支的绝对性与短扩展器枝反射；通过初等嵌入尝试树回收源内可数嵌入并取小 Skolem 壳坍缩，生成同时属于两源且保留全部节点不变量的新传递模型。 |
| **嵌套源中的内部短扩展器、层族搬运与迭代树构造** | [ExtenderSourceWellFounded](../YesMetaZFC/SetTheory/LargeCardinal/Extender/SourceLimit.lean)：`It_local_d.source_wf_l`、`ep_bounded_desc_l`；[ExtenderSourceNode](../YesMetaZFC/SetTheory/LargeCardinal/Extender/SourceNode.lean)：`It_local_d.node_l`；[ExtenderLevelTransfer](../YesMetaZFC/SetTheory/LargeCardinal/Extender/LevelTransfer.lean)：`It_local_d.source_fiber_l`；[ExtenderSourceJointFiber](../YesMetaZFC/SetTheory/LargeCardinal/Extender/SourceJointFiber.lean)：`es_source_joint_fiber_l`；[ExtenderSourceSuccessors](../YesMetaZFC/SetTheory/LargeCardinal/Extender/SourceSuccessors.lean)：`It_local_d.successors_l`；[ ExtenderSourceSubsets](../YesMetaZFC/SetTheory/LargeCardinal/Extender/SourceSubsets.lean)：`It_local_d.subsets_l`；[Iteration](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/Overview.lean)：`it_root_l`、`it_fork_l`；[IterationBranchExtend](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/Padding.lean)：`it_wf_branch_extend_l` | 在嵌套施加源中为较小所属模型的内部短扩展器构造良基超幂与后继节点； formalized 内部序数树序上的迭代树后继分叉（`it_fork_l`）与极限共尾良基枝延拓（`it_wf_branch_extend_l`）。 |
| **$P_n$ 全前驱递归、整树复制与可数 nice $\omega$-树返回定理** | [IterationDescent](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/Descent.lean)：`pn_history_extend_l`、`it_nice_no_drop_l`；[IterationAttemptRegular](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/AttemptRegular.lean)：`ja_failure_l`；[ExtenderOmegaClosed](../YesMetaZFC/SetTheory/LargeCardinal/Extender/OmegaClosed.lean)：`It_ultra_d.closed_l`；[IterationCopyTree](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/CopyTree.lean)：`Ic_row_d.copy_l`；[IterationAttemptMember](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/AttemptMember.lean)：`Ja_space_d.full_image_l`；[IterationNiceReturn](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/NiceReturn.lean)：`it_nice_failure_copy_l`、`it_ultra_read_l`、`it_nice_return_l`；[IterationWeak](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/Weak.lean)：`it_nice_weakly_iterable_l` | 若可数 nice $\omega$-树无返回原秩层的良基分支，则联合尝试树给出正则基数值下降秩；通过在可数闭模型上做 nice 整树复制并构造 $P_n$ 全前驱 $\omega$-历史，使末模型投影沿隶属严格下降从而与基础公理矛盾。由此证明 **Neeman 定理 2.3（`it_nice_return_l`）** 与 **推论 2.4（$\omega_1$-弱可迭代性 `it_nice_weakly_iterable_l`）**。 |

### 4.3 后继秩层满足关系、弹性类型与局部不可分辨对

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **后继秩层 $V_{\nu+1}$ 中的完整满足关系与规范编码读取** | [FlatPairing](../YesMetaZFC/SetTheory/FlatPairing.lean)；[RankSatisfaction](../YesMetaZFC/Model/SetTheory/Reflection/RankSatisfaction.lean)：`ft_rank_satisfaction_l`；[CanonicalSource](../YesMetaZFC/Model/SetTheory/Types/CanonicalSource.lean)：`rt_sc_num_l`；[FlatTypePredecessor](../YesMetaZFC/Model/SetTheory/Types/FlatTypePredecessor.lean)：`sc_lower_source_l`；[TupleCode](../YesMetaZFC/Model/SetTheory/Internal/TupleCode.lean)：`Sx_program_d.satisfies_l` | 在 $\mathrm{ZF}$ 中证明每个 $\nu \ge \omega$ 的 $V_\nu$ 对平坦配对与有限前缀编码封闭；用 $V_{\nu+1}$ 中的单一公式精确表达 $V_\nu$ 上全体内部有限公式的满足关系（无需假设 $V_{\nu+1} \models \mathrm{ZF}$）。 |
| **前驱类型算子、定义域查询与伸展交换律** | [TypeMinus](../YesMetaZFC/Model/SetTheory/Types/Minus.lean)：`tt_minus_rank_l`；[TypeMinusStretch](../YesMetaZFC/SetTheory/LargeCardinal/Types/MinusStretch.lean)：`Et_stretch_d.minus_l`；[FlatPredecessor](../YesMetaZFC/Model/SetTheory/Types/FlatPredecessor.lean)：`ft_predecessor_rank_l`；[ProgramReflect](../YesMetaZFC/Model/SetTheory/Types/ProgramReflect.lean)：`tt_guard_query_l`；[PredecessorCode](../YesMetaZFC/Model/SetTheory/Types/PredecessorCode.lean)：`tt_predecessor_formula_l` | 在 $\mathrm{ZF}$ 中编译内部程序的低层限制代码与定义域查询，证明 $V_{\eta+1}$ 完整类型取前驱后由同一元组在 $V_\eta$ 中实现，且前驱算子与扩展器伸展可交换。 |
| **弹性类型（Neeman 3.13）、Woodin 实例（3.22）与一步伸展（3.23）** | [WoodinTypeStep](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinTypeStep.lean)：`woodin_type_stretch_l`、`woodin_elastic_l`、`woodin_elastic_step_l`；[ElasticQuery](../YesMetaZFC/SetTheory/LargeCardinal/Types/ElasticQuery.lean)：`st_ee_build_l`；[ElasticNumericTransfer](../YesMetaZFC/SetTheory/LargeCardinal/Types/ElasticNumericTransfer.lean)：`ee_definition_l`、`ee_elastic_absolute_l`；[OneStep](../YesMetaZFC/SetTheory/LargeCardinal/Types/OneStep.lean)：`Ee_language_d.realized_l`、`ee_one_step_l` | 在 $\mathrm{ZF}$ 中用固定四查询组定义弹性类型（**Neeman 定义 3.13**）并证明传递源绝对性；在 $\mathrm{ZFC}$ 中由 Woodin 基数构造无界多个 $\kappa$ 的弹性类型实例（**3.22**）并证明保留任意有限元数与排列的一步伸展定理（**3.23**）。 |
| **局部不可分辨序数对与有限后继秩层的类型搬运** | [LocalTypeTransportTuple](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/LocalTypeTransportTuple.lean)：`li_indiscernibles_l`、`li_canonical_l`、`Li_pair_d.transport_l`、`li_canonical_transport_l` | 仅需 $\mathrm{ZF}$；固定 $V_{\delta+\omega}$ 的内部查询，构造任意下界以上满足 $\nu + \omega < \mu$ 的唯一最小局部不可分辨对 $(\nu, \mu)$，并将 $V_{\nu+k}$ 的完整 $\kappa$-型同步搬运至 $V_{\mu+k}$。 |

### 4.4 三阶段辅助闭博弈、双树决定性与 $L(\mathbb{R}) \models \mathrm{AD}$

| 成果 | 核心声明与源码入口 | 前提与范围说明 |
| --- | --- | --- |
| **坐标角色查询、重置类型、$\operatorname{dcp}$ 算子与历史图恢复** | [TypeRoles](../YesMetaZFC/Model/SetTheory/Types/Roles.lean)：`tt_roles_query_l`；[RecoverySyntax](../YesMetaZFC/SetTheory/LargeCardinal/Game/RecoverySyntax.lean)：`tg_one_graph_recovery_l`；[Reset](../YesMetaZFC/SetTheory/LargeCardinal/Game/Reset.lean)：`tg_reset_type_l`；[DropEmbedding](../YesMetaZFC/Model/SetTheory/Types/DropEmbedding.lean)：`Tt_realized_d.dcp_l`；[ReplyDescent](../YesMetaZFC/SetTheory/LargeCardinal/Game/ReplyDescent.lean)：`Tg_reply_d.read_l`；[Rigidity](../YesMetaZFC/SetTheory/LargeCardinal/Game/Rigidity.lean)：`tg_exceeds_rigid_l`；[WoodinTypeStep](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinTypeStep.lean)：`woodin_game_reset_l` | 编译坐标角色标签查询、完整节点查询与末位删除算子 $\operatorname{dcp}$；由 Woodin 基数生成 $\operatorname{dcp}$-弹性的重置类型，并实现辅助博弈单张历史图的逐步恢复（参见 [TYPE_GAME.md](TYPE_GAME.md)）。 |
| **三阶段辅助闭博弈与集合字母表上的 Gale–Stewart 定理** | [RoundNativeScope](../YesMetaZFC/SetTheory/LargeCardinal/Game/RoundNativeScope.lean)：`tg_game_l`、`Tg_game_d.payoff_l`、`Tg_game_d.determined_l`；[ClosedDeterminacy](../YesMetaZFC/SetTheory/Descriptive/Game/ClosedDeterminacy.lean)：`cg_closed_det_l` | 在 $\mathrm{ZFC}$ 中证明任意集合字母表上的 Gale–Stewart 闭博弈决定性定理（按 Neeman 4.16 构造避让策略），并实例化到完整七条规则的三阶段辅助类型博弈。 |
| **地面策略与 $\mathrm{Col}(\omega,\delta)$ 泛型策略的二择一（Neeman 6.1, 6.7, 6.10）** | [Corollary610](../YesMetaZFC/SetTheory/LargeCardinal/Game/Corollary610.lean)：`tg_lemma61_l`、`generic_no_branch_l`、`capture_threshold_l`、`tg_corollary67_l`、`tg_corollary610_l`；[ShiftedProjection](../YesMetaZFC/SetTheory/LargeCardinal/Game/ShiftedProjection.lean)：`tv_projection_l`；[GameShift](../YesMetaZFC/SetTheory/Descriptive/Game/GameShift.lean)：`gm_shift_follows_l` | 由辅助博弈决定性导出：要么地面模型存在玩家 II 获胜策略，要么每个 $\mathrm{Col}(\omega,\delta)$ 泛型扩张中存在玩家 I 获胜策略（6.1）；通过加入无约束坐标（6.7）与首手移位代换得到地面玩家 I 策略与坍缩扩张玩家 II 策略的二择一（6.10）。 |
| **单次坍缩的双树决定性、实数吸收与最终 $L(\mathbb{R}) \models \mathrm{AD}$** | [TwinTreeOutward](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean)：`td_determinacy_l`、`Td_winner_d.outward_l`、`qs_derived_det_l`；[CounterLimit](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/CounterLimit.lean)：`wd_counterexample_run_l`；[CounterHeight](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/CounterHeight.lean)：`wd_counterexample_height_l`；[CounterPayoff](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/CounterPayoff.lean)：`wd_counterexample_payoff_l`；[Determinacy/LReal](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean)：`wd_lr_ad_l` | 由两棵查询树在地面投影互斥且在 $\mathrm{Col}(\omega,\delta)$ 扩张中覆盖全体实数，证明双树决定性与固定参数派生决定性；结合实数/稠密任务吸收列、备用 Woodin 高度提升与规范策略实数下传，完成 $\mathrm{ZFC}$ + 真类个 Woodin 基数下 $L(\mathbb{R}) \models \mathrm{AD}$ 的完整证明。 |

---

## 5. 纯隶属语言 ZFC 的 Rosser 独立句专题

纯隶属语言 ZFC 理论记为 $\mathrm{ZFC} = \texttt{PureModel.theory}$，具体构造的纯闭句为 $R = \texttt{PureRosser.sentence}$：

$$
\operatorname{Con}(\mathrm{ZFC}) \Longrightarrow (\mathrm{ZFC} \nvdash R) \land (\mathrm{ZFC} \nvdash \neg R).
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

## 6. 可证明性条件 D1–D3、Löb 定理与第二不完备定理

### 6.1 带支撑定义的工作理论 $T = \texttt{intrinsic\_zfc\_theory}$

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

### 6.2 纯隶属语言 $Z = \texttt{PureModel.theory}$

设 $e$ 为纯隶属语言句子向支撑语言的嵌入，$\tau$ 为定义消元翻译。定义纯隶属语言中的可证明性算子为 $\Box_Z\varphi := \tau(\Box_T e(\varphi))$：

| 成果 | 声明与源码入口 |
| --- | --- |
| 纯句子在支撑理论与纯 ZFC 间的双向可证等价：$T \vdash e(\varphi) \iff Z \vdash \varphi$ | [PureSentenceTransfer](../YesMetaZFC/Model/ZFC/Pure/PureSentenceTransfer.lean)：`derives_iff_m`、`translate_embed_m` |
| 纯语言可证明性的精确表示（$Z \vdash \varphi$ 当且仅当检查器接受证书）及 D1–D3 | [PureProvability](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureProvability.lean)：`checked_iff_m`、`necessitation_m`、`distribution_m`、`introspection_m` |
| 纯隶属语言中的 Löb 不动点、内部 Löb 公式与元层 Löb 规则 | [PureLoeb](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureLoeb.lean)：`loeb_fixed_point_m`、`loeb_axiom_m`、`loeb_m` |
| 纯隶属语言内部第二不完备公式：$Z \vdash \mathrm{Con}_Z \to \neg\Box_Z\mathrm{Con}_Z$ | [PureSecondIncompleteness](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureSecondIncompleteness.lean)：`second_incompleteness_internal_m` |
| **纯隶属语言哥德尔第二不完备定理**：若 $Z$ 一致，则 $Z \nvdash \mathrm{Con}_Z$（其中 $\mathrm{Con}_Z = \neg\Box_Z\bot$） | [PureSecondIncompleteness](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureSecondIncompleteness.lean)：`second_incompleteness_m`、`consistency_translation_m` |

---

## 7. Tarski 真不可定义性定理专题

本库在四个递进层次上形式化了 Tarski 真不可定义性定理（通用对角逻辑核心见 [Tarski.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/Tarski.lean)）：

### 7.1 支撑理论中的无参数版本（[ReducedTarski.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedTarski.lean)）
令 $T = \texttt{intrinsic\_zfc\_theory}$，对任意无额外自由参数的一元候选真谓词 $P(x)$：
- **说谎者不动点与直接反驳**（无需一致性前提）：显式构造反例闭句 $L_P$，证明 $T \vdash L_P \leftrightarrow \neg P(\ulcorner L_P \urcorner)$（`liarSentence_m`、`liar_fixed_point_m`）以及 $T \vdash \neg(P(\ulcorner L_P \urcorner) \leftrightarrow L_P)$（`liar_refutes_m`）。
- **句法与语义不可定义性**：若 $T$ 一致，则不存在使所有真值等价式均可证的一元公式 $P$（`biconditional_unprovable_m`、`undefinable_syntax_m`）；在任意模型 $\mathcal{M} \models T$ 中，不存在对全部宿主闭句均正确的无参数真谓词（`undefinable_semantics_m`）。

### 7.2 支撑理论中带任意有限参数的逐赋值版本（[ReducedTarskiParameters.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedTarskiParameters.lean)）
命名空间为 `ReducedTarski.Parameters`。允许候选真谓词 $P(x, \bar{z})$ 携带任意有限个自由参数 $\bar{z}$：
- 构造开放反例公式 $L_P(\bar{z})$（其 AST 编码 $\ulcorner L_P \urcorner$ 独立于参数取值），无条件证明 $T \vdash L_P(\bar{z}) \leftrightarrow \neg P(\ulcorner L_P \urcorner, \bar{z})$（`liar_fixed_point_m`）及全称反驳式 $T \vdash \forall \bar{z}\,\neg(P(\ulcorner L_P \urcorner, \bar{z}) \leftrightarrow L_P(\bar{z}))$（`liar_refutes_closed_m`）。
- **逐赋值语义排除**（`liar_fails_at_m`、`undefinable_at_m`、`undefinable_parameters_m`）：在任意模型 $\mathcal{M} \models T$ 及**任意给定的一组模型参数赋值 $\bar{a}$** 下，不存在候选公式 $P(x, \bar{z})$ 能对同一自由变量上下文中的所有开放公式 $\varphi(\bar{z})$ 满足 $P(\ulcorner \varphi \urcorner, \bar{a}) \leftrightarrow \varphi(\bar{a})$（参数 $\bar{a}$ 可以是任意模型元素，无需由闭项或标准数码命名）。

### 7.3 纯隶属语言 ZFC 中保留源编码的版本（[PureTarskiSource.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureTarskiSource.lean)）
对纯隶属语言中的任意候选谓词 $P(x, \bar{z})$，将其嵌入支撑语言生成反例 $S_P$，再翻译回纯反例 $L_P = \tau(S_P)$：
- 在 `PureModel.theory` 中证明 `liar_fixed_point_m`、`liar_refutes_closed_m`、句法不可定义性 `undefinable_syntax_m` 以及任意纯 ZFC 模型和任意参数赋值下的语义不可定义性 `undefinable_parameters_m`、`undefinable_source_at_m`。

### 7.4 纯隶属语言 ZFC 中使用纯公式自身 AST 编码的版本（[PureFixedPoint.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureFixedPoint.lean)、[PureTarski.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureTarski.lean)）
[PureQuotation.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureQuotation.lean) 与 [PureQuotationFaithful.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureQuotationFaithful.lean) 直接对**纯隶属语言公式自身的完整 AST** 建立单射自然数编码。在此编码下：

| 成果 | 声明（位于 `PureFixedPoint` / `PureTarski`） |
| --- | --- |
| **纯公式自身编码的带参数不动点引理**：对任意纯候选 $P(x,\bar{z})$ 构造纯公式 $L(\bar{z})$，使 $\mathrm{ZFC} \vdash L(\bar{z}) \leftrightarrow P(\ulcorner L \urcorner, \bar{z})$（其中 $\ulcorner L \urcorner$ 是最终纯公式 $L$ 自身的 AST 码） | `PureFixedPoint.fixed_point_m` |
| 纯语言自身编码的说谎者不动点与无条件反驳式 | `liarFormula_m`、`liar_fixed_point_m`、`liar_refutes_m`、`liar_refutes_closed_m` |
| 纯 ZFC 一致性下排除全部可证纯真值等价式 | `biconditional_unprovable_m`、`undefinable_syntax_m` |
| **任意纯 ZFC 模型、任意有限参数赋值下排除纯真值谓词**（量化同一自由上下文的全部纯开放公式 $\varphi(\bar{z})$） | `liar_fails_at_m`、`undefinable_at_m`、`undefinable_parameters_m` |

---

## 8. 内部数码、证明轨迹反射与底层基础核验

### 8.1 模型内部数码与证明检查器轨迹反射（用于无假设证明 D3 正内省律）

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

### 8.2 可复用的底层基础成果与专题文档索引

| 基础成果 | 核心源码入口 | 配套技术文档 |
| --- | --- | --- |
| 自然数证明证书的编解码往返与一阶可推导性表示 | [ZFC/NatEncode](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/NatEncode.lean)、[ZFC/NatDecode](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/NatDecode.lean) | [NAT_DECODING.md](NAT_DECODING.md) |
| 完整 AST Quotation 的证明表示与支撑理论 Rosser 实例 | [ReducedProofPresentation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProofPresentation.lean)、[ReducedNaturalProofPresentation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedNaturalProofPresentation.lean)、[ReducedRosser](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedRosser.lean) | [NAT_DECODING.md](NAT_DECODING.md) |
| 有限公理基中 64 个函数与 46 个关系的纯隶属语言阶段定义消元 | [PureCompletedStage](../YesMetaZFC/Model/ZFC/Pure/PureCompletedStage.lean) | [ELIMINATION.md](ELIMINATION.md) |
| 119 条有限公理基及无限参数支撑理论的模型语义核验 | [PureSupportModels](../YesMetaZFC/Model/ZFC/Pure/PureSupportModels.lean)：`support_models` | [UNIFIED_VERIFICATION.md](UNIFIED_VERIFICATION.md) |
| 纯隶属语言 ZFC 模型向规范支撑扩张的提升、翻译保持与约化 | [PureZFCModels](../YesMetaZFC/Model/ZFC/Pure/PureZFCModels.lean)：`models`、`translated_models`、`expands`、`reduction` | [UNIFIED_VERIFICATION.md](UNIFIED_VERIFICATION.md) |
| 模型内部全部自然数证明码的检查器关系图语义对应 | [PureSourceLocalTests](../YesMetaZFC/Model/ZFC/Pure/PureSourceLocalTests.lean)：`proof_agreement` | [UNIFIED_VERIFICATION.md](UNIFIED_VERIFICATION.md) |
