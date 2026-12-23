# 证明工程与可复用基础设施指南

本文档按 **“调用方需要解决的证明任务”** 汇总仓库中的公共证明接口、自动化策略、元数学反射组件与编译性能维护方法。关于纯隶属定义消元与自然数证书/Quotation 的详细规格，请分别参阅 [ELIMINATION.md](ELIMINATION.md) 与 [NAT_DECODING.md](NAT_DECODING.md)。

---

## 1. 元数学主定理与核心组件调用速查

| 你要完成的元数学任务 | 推荐复用的接口 | 关键契约与使用说明 |
| --- | --- | --- |
| **在支撑理论中获得可证明性条件 D1–D3** | [ReducedProvability](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProvability.lean)、[ReducedDerivability](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedDerivability.lean)、[ReducedIntrospection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedIntrospection.lean) | 基于完整 AST 编码 `IntrinsicQuotation` 与内部自然数证明码；无需外部反射或标准模型假设。 |
| **复用 Löb、第二不完备或 Tarski 的抽象逻辑推导** | [Loeb](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/Loeb.lean)、[SecondIncompleteness](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/SecondIncompleteness.lean)、[Tarski](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/Tarski.lean) | 抽象逻辑层对任意签名和理论成立，仅消费显式的推导条件（D1–D3 或对角不动点等价式）。 |
| **将闭句或开放公式的推导传回纯隶属语言 ZFC** | [PureSentenceTransfer](../YesMetaZFC/Model/ZFC/Pure/PureSentenceTransfer.lean)、[PureOpenTransfer](../YesMetaZFC/Model/ZFC/Pure/PureOpenTransfer.lean) | 保持模型语义对应与自由参数环境；纯关系语言无闭项时使用开放公式完备性 `OpenCompleteness`。 |
| **直接调用纯隶属语言 ZFC 的 D1–D3、Löb 与哥德尔第二不完备定理** | [PureProvability](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureProvability.lean)、[PureLoeb](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureLoeb.lean)、[PureSecondIncompleteness](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureSecondIncompleteness.lean) | 使用支撑语言检查器的纯语言消元翻译 $\Box_Z\varphi = \tau(\Box_T e(\varphi))$。 |
| **在纯隶属语言中构造针对纯公式自身 AST 编码的不动点与 Tarski 反例** | [PureQuotation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureQuotation.lean)、[PureFixedPoint](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureFixedPoint.lean)、[PureTarski](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureTarski.lean) | 用定义有限 von Neumann 序数的纯公式 $N_n(x)$ 绑定编码输入槽，自由参数原样保留。 |

---

## 2. 公式自由变量闭合性、理论包含与有限公理基装配

### 2.1 公式与模式模板的自由变量闭合性（`derive_free_closed`）
- **自动生成闭合性引理**：在定义集合论公式缩写 `f` 后，使用 `derive_free_closed f`（实现见 [DeriveFreeClosed.lean](../YesMetaZFC/Tactic/DeriveFreeClosed.lean)）可自动生成定理 `f_freeClosed` 并注册为 `@[simp]` 规则。该命令仅将 `f` 展开一层并组合子项/子公式的已有闭合性引理，生成的证明项经 Lean 内核完整校验。
- **公式模式**　[Hierarchy/Syntax.lean](../YesMetaZFC/SetTheory/Definitional/Project/Hierarchy/Syntax.lean) 中的一元、二元和 Δ₀ 模式以有限坐标保存正文。直接组合闭模式时使用 `.code`。具名公式可用 `closedₛ` 在闭合证明下进入模式。需要作开放项替换时使用 `.code.erase`，其闭合性由 `.code.closed` 给出。模型中的模式命题使用 `.denote`。
- **全称闭包与环境回拉**：全称闭包的语义转换复用 [ModelClosure.lean](../YesMetaZFC/Model/Interpretation/ModelClosure.lean) 的 `close_of_curried`；参数代入后的环境等式复用 [RelationalEnvironment.lean](../YesMetaZFC/Model/Interpretation/RelationalEnvironment.lean) 的 `pullback_arguments` 与 `pullback_free_arguments`。

### 2.2 理论包含关系自动化（`theory_inclusion` / `derive_theory_subset`）
- [TheoryInclusion.lean](../YesMetaZFC/Tactic/TheoryInclusion.lean) 提供声明级命令 `derive_theory_subset weak ⊆ strong`（生成普通定理 `weak_subset_strong`，支持 `=> custom_name`）以及证明策略 `theory_inclusion`。
- `theory_inclusion` 沿理论集合的 `union`、`insert` 与定义别名自动搜索包含路径（带访问节点缓存），只操作理论集合容器而不展开具体公理正文。当目标类型尚未完全确定时，可使用 `show Theory.Extends strong weak from by theory_inclusion`。

### 2.3 有限公理基的模型满足性装配（`finite_basis_models`）
- [FiniteBasisModels.lean](../YesMetaZFC/Tactic/FiniteBasisModels.lean) 中的策略 `finite_basis_models [h₁, …, hₙ]` 用于自动组装形如 `Theory.Models ℳ basis.theory` 的目标。
- 该策略将调用方提供的闭句满足证据或已验证子基沿 `singleton`、`insert`、`union`、`congr` 组合（典型用例见 `PureSupportModels.support_models`）；带参数的分离公理族则通过闭模板满足性及 `FiniteAxiomBasis.models_iff` 接入。

---

## 3. 语法、类型化代入与元数学复用架构

### 3.1 语法归纳、槽位代入与 Quine 变换

| 应用场景 | 核心接口与源码入口 | 使用边界与最佳实践 |
| --- | --- | --- |
| **项与参数列的共同结构递归** | [Logic/Syntax](../YesMetaZFC/Logic/Syntax.lean)：`Arguments.listRec`（应用实例见 [HenkinEmbedding](../YesMetaZFC/Model/Henkin/Embedding.lean)、[HenkinConservativity](../YesMetaZFC/Model/Henkin/Conservativity.lean)） | 处理项与参数列性质时优先使用相互结构递归，不要维护两套独立的归纳证明。 |
| **类型化变量重命名、自由代入与局部 `@[subst_free]`** | [Substitution/Attr](../YesMetaZFC/Logic/FirstOrder/Derivation/Substitution/Attr.lean)（`@[subst_free]`）；[Substitution/Basic](../YesMetaZFC/Logic/FirstOrder/Derivation/Substitution/Basic.lean)：`renameMapped_eq_substituteMapped`、`substituteMapped_comp`、`substituteMapped_abstractFreeTop_lift`；[Substitution/Algebra](../YesMetaZFC/Logic/FirstOrder/Derivation/Substitution/Algebra.lean)：`postcompose`、`map_cons`、`freeId_apply_m`、`weakenBound_*_m`、`Term/Arguments/Formula.substituteFree_*_m`、`*instFreeTop_eq_substFree_m`、`*substFree_weakenFree_inst_m`（35 条 `@[subst_free]` 引理） | 多次弱化或重命名先用 `substituteMapped_comp` 合并映射函数，再用局部 `simp only [subst_free]` 自动归约代入与单变量 `instFreeTop`/弱化代数，避免通用 `simp` 展开导致证明项膨胀。 |
| **任意长度的存在量词见证块** | [QuantifierBlock](../YesMetaZFC/Logic/FirstOrder/Derivation/QuantifierBlock.lean)：`Arguments.substitution`、`Arguments.substitution_nil_m`、`Arguments.substitution_cons_m`、`Arguments.substitutionWith`、`Formula.existsFreePrefix`、`Derives.existsFreePrefix_intro` | `Arguments.substitution`（及 `With` 变体，均注册 `@[subst_free]`）按见证表构造参数替换；列表首元素对应最内层存在量词见证，保留外部自由参数与任意排序。 |
| **Hilbert 编译像归纳** | [Hilbert/Translation](../YesMetaZFC/Logic/FirstOrder/Hilbert/Translation.lean)：`Formula.hilbertize_induction` | 通过 5 种原始 Hilbert 构造子统一归纳派生联结词性质。 |
| **Quine 语法变换 shape 与码域合同** | [QuineEncoding/Induction](../YesMetaZFC/Logic/FirstOrder/FormalSystem/QuineEncoding/Induction.lean)：`FormulaClosure`；[TransformStructuralCorrectness](../YesMetaZFC/Logic/FirstOrder/FormalSystem/QuineEncoding/TransformStructuralCorrectness.lean)：`syntax_transform_*_shape`；[StructuralCorrectness](../YesMetaZFC/Logic/FirstOrder/FormalSystem/QuineEncoding/StructuralCorrectness.lean) | `FormulaClosure` 允许将码域条件并入归纳谓词；注意 shape 接口不能替代作用域（scope）、深度与总码域的合法性证明。 |
| **带共同守卫的合取同余** | [Metatheory/Propositional](../YesMetaZFC/Logic/FirstOrder/Metatheory/Propositional.lean)：`guarded_conj_congr_m` | 在保留原合法输入 guard 的前提下替换合取分支。 |
| **参数化 AST 码与类型化代入交换** | [ObjectCodeSubstitution](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Arithmetic/ObjectCodeSubstitution.lean)：`formula_mapped_of_depth`、`formula_substituteFree`；[InternalPredicateTransport](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalPredicateTransport.lean)：`predicate_transport` | 覆盖任意量词嵌套深度下的参数化编码代入交换与数码同余传输。 |

### 3.2 内部 Horn 图反演、分层强归纳与 D3 证明轨迹反射链

在证明 D3 正内省律（$T \vdash \Box\varphi \to \Box\Box\varphi$）及内部语法性质时，遵循以下分层复用链：
1. **Horn 图根行反演与规则装配**：先调用 [PureSourceHornElimination](../YesMetaZFC/Model/ZFC/Pure/PureSourceHornElimination.lean) 的 `rule_cases`（或带隐含中间参数界的 `rule_cases_bounds`）反演模型内部集合轨迹的根行，再用 [InternalHornReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalHornReflection.lean) 的 `horn_rule_values`（或 `horn_rule_bounded_values`）自动完成参数数码命名、复合项求值与守卫消去。
2. **按语法秩下降的内部强归纳**：[PureSourceStrongInduction](../YesMetaZFC/Model/ZFC/Pure/PureSourceStrongInduction.lean) 的 `strong_induction` 对具有最终纯阶段对应的对象公式提供有界全称强归纳；[PureSourceSyntaxRank](../YesMetaZFC/Model/ZFC/Pure/PureSourceSyntaxRank.lean) 的 `rule_ranked` 与 `rank_unique` 保证递归严格按输入语法码下降（量词下的上下文长度增长不计入递归秩）。分层 Horn 递归图直接调用 [InternalHornRanking](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalHornRanking.lean) 的 `horn_valid_positive`。
3. **正向查询与局部判定矩阵**：带存在量词的正向查询复用 [InternalPositiveFormula](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalPositiveFormula.lean) 与 [InternalPositiveQuantifiers](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalPositiveQuantifiers.lean)；有限局部规则表（如 27 类逻辑公理与 6 类推导节点查询）统一调用 [InternalLocalDecisionReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalLocalDecisionReflection.lean) 的 `localMatrix` / `localRule` / `localTest`。
4. **整棵证明树轨迹反射**：[PureSourceCheckedConstruction](../YesMetaZFC/Model/ZFC/Pure/PureSourceCheckedConstruction.lean)、[InternalCheckedReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalCheckedReflection.lean) 与 [InternalCheckedRanking](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalCheckedRanking.lean) 组合上述局部正反射与两阶段秩归纳，在 [InternalProofTraceReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalProofTraceReflection.lean)（`proof_trace_positive`）与 [InternalVerificationReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalVerificationReflection.lean)（`proof_matrix_reflection`）中直接导出完整的证明矩阵反射。

### 3.3 对角化不动点、纯语言传输与 Tarski 四层构造

- **Löb 与第二不完备的通用装配**：[Loeb.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/Loeb.lean) 的 `DerivabilityConditions_m` 封装抽象 D1–D3 并给出 `loeb_axiom_m` 与 `loeb_m`；[SecondIncompleteness.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/SecondIncompleteness.lean) 将其特化至矛盾句 $\bot$。具体理论只需提供 D1–D3 实例与 [ObjectLoebFixedPoint.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Arithmetic/ObjectLoebFixedPoint.lean) 的不动点即可（无需展开巨大的 Quotation 树）。
- **纯语言传输与开放完备性**：
  - 闭句传输使用 [PureSentenceTransfer.lean](../YesMetaZFC/Model/ZFC/Pure/PureSentenceTransfer.lean)（在抽象公式参数上使用 `translate_derives_imp_m` / `iff_m` 固定逻辑外壳，避免在实例层展开检查器）；
  - 带自由参数的开放公式传输使用 [OpenCompleteness.lean](../YesMetaZFC/Model/Henkin/OpenCompleteness.lean)（`derives_open_m`，通过全称闭合与规范重新打开避免假定纯关系语言存在闭项）及 [PureOpenTransfer.lean](../YesMetaZFC/Model/ZFC/Pure/PureOpenTransfer.lean)。
- **纯公式自身 AST 编码的不动点装配**：
  - 装配大型纯隶属公式的语义对应时，优先调用 [FormulaBinderSemantics.lean](../YesMetaZFC/Model/FirstOrder/FormulaBinderSemantics.lean) 在抽象子公式上预先核验 $\exists, \land, \neg, \leftrightarrow$ 的语义外壳与绑定弱化，**切勿对庞大具体公式使用 `change` 强行依赖内核展开定义相等**。

---

## 4. 有限序列、算术轨迹与 `ProofT` 公共引理

以下模块的声明位于 `YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT` 命名空间（文件路径位于 `Logic/FirstOrder/FormalSystem/Metatheory/ProofT/`）：

| 常见证明需求 | 公共接口与源码入口 | 使用说明 |
| --- | --- | --- |
| **由精确定义域取得行索引成员** | [FiniteSequenceConstruction](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/FiniteSequenceConstruction.lean)：`row_index_mem_of_domain` | 传入序列长度与定义域证据即可提取索引范围。 |
| **同定义域有限函数的逐点外延相等** | [FiniteSequenceExtensionality](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/FiniteSequenceExtensionality.lean)：`function_equality_of_extensional_agreement`、`function_equality_of_finite_values` | 根据函数性、相同定义域和逐点取值相等直接证明函数集合相等。 |
| **标准有限算术递推轨迹** | [ArithmeticTrace](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ArithmeticTrace.lean)：`standard_numeral_trace_value`、`standard_numeral_trace_step`（实例见 [MultiplicationTrace](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/MultiplicationTrace.lean)、[ExponentiationTrace](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ExponentiationTrace.lean)） | 统一处理加、乘、幂在标准数码上的有限递推轨迹。 |
| **序列前缀、末值与条件反演** | [NatSequenceInversion](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/NatSequenceInversion.lean)、[SequenceConditionInversion](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/SequenceConditionInversion.lean)：`sequence_trace_numeral_data`、[ProofSequenceInversion](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ProofSequenceInversion.lean) | 在归纳中同时携带前缀编码与末值，再结合有限图外延反演序列。 |
| **由同一行表同时生成公式列与证书列** | [IntrinsicCheckedSequence](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/IntrinsicCheckedSequence.lean)：`intro_of_mapped_rows` | 调用方只需提交单行条件；长度、成员与双列坐标投影由公共引理统一处理。 |
| **逻辑公理行 Quotation 与内部 $\omega$ 成员性** | [IntrinsicLogicalTranscriptSupport](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/IntrinsicLogicalTranscriptSupport.lean)：`intrinsic_zfc_quote_*`、`intrinsic_zfc_logical_certificate_mem_omega` | 传入目标上下文、正文深度与逻辑公理规则即可。 |
| **已检查证明见证的行、序列与终端投影** | [IntrinsicCheckedWitness](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/IntrinsicCheckedWitness.lean)：`witness_row_formula_mem_of_code_body`、`witness_sequences_of_code_body`、`witness_terminal_of_code_body` | 使用公开投影定理提取见证组件，不要在每个消费处手动拆解完整证书。 |
| **证明序列终端不匹配导出矛盾** | [IntrinsicProofTerminal](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/IntrinsicProofTerminal.lean)：`terminal_falsum_of_standard_sequence_mismatch`、`terminal_falsum_of_proof_sequence_row_mismatch` | 按“标准序列 $\to$ 证明行 $\to$ 行列表”分层复用。 |

---

## 轻量证明派生

各层导入、声明及构造用法见 [数学 DSL 与证明策略](../YesMetaZFC/Tactic/README.md)。上层定义和定理用 `defₛ`、`theoremₛ` 复用本节的参数类型。特殊前提保留显式类型。模型内的复合构造用 `letₛ`，需要明确列出各份证据时用 `obtainₛ`。底层先建立构造定理，避免循环依赖。

主入口为 [`YesMetaZFC.Tactic`](../YesMetaZFC/Tactic.lean)（模块划分背景见 [PROVER_SPLIT.md](PROVER_SPLIT.md)）。各策略仅负责对应的机械逻辑或结构步骤，不额外引入更强的数学假设：

| 证明任务 | 策略 / 命令入口 | 适用范围与边界 |
| --- | --- | --- |
| **对象逻辑命题演算推导** | `derive_prop`、`derive_prop_theory` | `derive_prop` 仅利用当前上下文中的局部 `Derives` 假设作命题演算；`derive_prop_theory` 额外允许实例化背景理论公理（可通过 `derive_prop.maxFuel` 与 `derive_prop.maxFacts` 调节搜索资源）。 |
| **固定点、可导性条件和一致性反驳** | [`deriveₘ`](../YesMetaZFC/Tactic/README.md#元理论中的固定点和一致性)、`deriveₘ only [hψ, hT] via D` | 组合普通推导与给出的理论包含。D1 只接收空上下文的句子推导。Rosser 证明可直接提供正、负内化引理。 |
| **多变量全称概括闭包** | `derive_close using h` | 沿自由变量上下文逐层应用全称概括（Generalization）并自动处理上下文弱化。 |
| **公式自由变量闭合性** | `derive_free_closed f` | 从子项与子公式的闭合性定理自动合成并注册 `f_freeClosed`。 |
| **理论集合包含关系** | `theory_inclusion`、`derive_theory_subset` | 沿理论的 `union`、`insert` 与别名结构自动生成包含证明。 |
| **有限公理基的模型满足性** | `finite_basis_models [h₁, …]` | 将显式给出的闭句满足性证据与已验证子基组装为整个有限基的 `Theory.Models` 证明。 |
| **受控定义约化** | `deep_rfl` | 使用 `Definitional` 专用白名单做受控展开，保持底层原子定义体的封装。 |
| **定义与定理声明** | `defₛ`、`theoremₛ`、`slotsₛ`、`exposeₛ` | [Slots](../YesMetaZFC/Tactic/Slots.lean) 按作用域和类型依赖复用参数，支持在已有存在式中指定见证。 |
| **局部结论** | `haveₛ`、`fillₛ`、`haveₛ?`、`fillₛ?` | [Forward](../YesMetaZFC/Tactic/Forward.lean) 用 `..` 从后缀恢复前缀，或用 `via` 指定证据后按类型寻找剩余前提。 |
| **引用和组合局部集合** | `let P := ⟪𝒫(X)⟫`、`letₛ H := ⟪h ∘ g ∘ f⟫` | [局部见证](../YesMetaZFC/Tactic/Witness/Let.lean) 读取已有对象，或在命题内取见证并共享重复子式。[映射复合](../YesMetaZFC/Tactic/Witness/Composition.lean) 按作用顺序核对端点与解释。 |
| **模型内构造** | `obtainₛ` | [Witness](../YesMetaZFC/Tactic/Witness.lean) 构造见证和刻画。[ProofNodes](../YesMetaZFC/Tactic/ProofNodes.lean) 按结论复用已有定理。|
| **定理参数配平** | `balance [f, g]`、`refine_balance [f, g]`、`balance? [f, g]` | [Balance](../YesMetaZFC/Tactic/Balance.lean) 随主库各模块导入。三种写法用指定引理和局部证据配平，分别要求闭合、保留具名缺口、给出直接证明。用 `f (x := a)` 消歧。 |
| **长见证链解构** | `haveₛ⟨x, hx, rest⟩ := h`、`haveₛ⟨y, hy⟩ := f via [p]` | [Forward](../YesMetaZFC/Tactic/Forward.lean) 复用 [ObtainDep](../YesMetaZFC/Tactic/ObtainDep.lean) 的消去器，按依赖顺序引入见证，末尾名字接住剩余部分。右端可用 `..` 或 `via`。 |
| **局部短改写** | `open scoped YesMetaZFC.Tactic.Slim` | [Slim](../YesMetaZFC/Tactic/Slim.lean) 在作用域内复用改写和化简结果。同一模型的有限赋值换位另开 [Slim.Exchange](../YesMetaZFC/Tactic/Slim/Exchange.lean)。 |

---

## 集合论与力迫嵌入公共引理

| 证明需求 | 公共接口与源码入口 | 参数约定与使用说明 |
| --- | --- | --- |
| **外延规约相等与空集合相等** | [Structure](../YesMetaZFC/Model/SetTheory/Structure.lean)：`Extensional.eq_of_spec_l`、`Extensional.eq_of_empty_l` | 直接由同规约 `↔ P x` 或双空条件导出 `A = B`，不必手动拼接 `eq_of_same_members` 与正反向 `Iff`。 |
| **序数良序比较、最小元与三歧性** | [Ord/Basic](../YesMetaZFC/SetTheory/Ord/Basic.lean)：`Structure.IsOrdinal.compare_eq_l`、`Structure.IsOrdinal.least_eq_l`、`KP.ordinal_trichotomy_l`、`KP.ordinal_mem_transitive_of_subset_l` | `compare_eq_l` 与 `least_eq_l`（`{α β}` / `{α A}` 隐式）直接返回 `=`；`KP.ordinal_trichotomy_l` 自动消去 `KP` 差集与交集前提；需要 `SameMembers` 作为目标时仍保留 `wellOrder.linear.compare` / `least`。 |
| **模型内 `ω` 唯一性与空集成员性** | [Ord/Natural](../YesMetaZFC/SetTheory/Ord/Natural.lean)：`Structure.IsOmega.eq_l`、`Structure.IsOmega.empty_mem_l` | 通过 `h₀.eq_l ext h₁` 替代冗长的互包含展开；在仅导入 `Ord/Basic` 而不导入 `Ord/Natural` 的上游 `Ord` 模块中应直接使用 `Extensional.eq_of_empty_l`。 |
| **成员满嵌入复合与 `KP` 序数/极限/ω 保持** | [Ground/Collapse](../YesMetaZFC/Model/Forcing/Ground/Collapse.lean)：`image_full_comp_l`、`image_omega_kp_l`、`image_ordinal_kp_iff_l`、`image_limit_kp_iff_l` | **参数顺序**：`e hi he` 在前；`image_ordinal_kp_iff_l` 与 `image_limit_kp_iff_l` 的 `{α}` 为隐式参数。两侧仅需 `KP` 即可双向传输序数与极限序数。 |
| **成员满嵌入关系条目原坐标回拉** | [Ground/CheckPool](../YesMetaZFC/Model/Forcing/Ground/CheckPool.lean)：`image_entry_pull_l` | **参数顺序**：`hM hN j inj full` 在前；原集合 `F` 不必预证为关系即可回拉 `Entry_d N a b (j F)` 的原坐标。 |
| **成员满嵌入有限列空间与公式码传输** | [Ground/TreeShift](../YesMetaZFC/Model/Forcing/Ground/TreeShift.lean)：`image_fseq_kp_l`、`image_sfm_kp_l`、`image_scode_kp_l` | 在源模型仅满足 `KP` 且不假定内部自然数标准的前提下保持有限列空间与公式码。 |

---

## 5. 构建核验、代码规范与性能诊断

### 5.1 全源构建检查
```bash
# 1. 构建默认入口（警告视为错误）
lake --wfail build

# 2. 检查主包全部模块（含默认入口未导入的模块）
python scripts/lean_cache.py build
# 或：
bash scripts/check-all.sh

# 3. 同时编译并检查全部原生对象文件、静态库与共享库
python scripts/lean_cache.py build --native
```

#### 导入复用的边界

[批量调度器](../scripts/lean_reuse.py)只在显式指定 `--reuse` 时启动。
[构建入口](../tools/LeanBatch/Build.lean)复用 Lake 的输入作业和构建目标，
把 Lean 实际解析的文件头交给调度器。标准库入口保留在原来的位置。
[前端](../tools/LeanBatch/Worker.lean)以如下方式隔离各文件。

- 只有相同工具链、包、编译选项和动态库配置才能共用进程。共享对象按路径、修改时间和字节数核对。
- `importModulesCore` 只延续公共前缀。分叉后的依赖单独加载，再用 `finalizeImport` 构造环境。
  使用实际模块数据重放后序，核对完整导入图及初始化器顺序。兄弟分支不互相导入。
- 每份文件创建自己的命令状态，并等待异步检查完成。编译失败、出现诊断或不支持的调用交给独立 Lean。
  Lake 只接收完整的 `.olean`、`.ilean`、C 文件，继续负责依赖失效和产物记录。
- 每个工作进程最多接收六个文件。累计新载入的项目对象达到 2 GiB 后结束该进程。
  此阈值按文件大小计量，实际内存还包含工具链和正文检查的开销。

该工具面向本仓库的普通数学模块。注册扩展、初始化器和具有进程级副作用的命令使用独立编译。
自定义元程序可以改变全局状态，开发此类代码时直接使用 `lake --wfail build`。
设置 `YMZFC_TRACE_REUSE=1` 可查看回退原因。升级 Lean 时同步检查前端接口与构建产物。

### 5.2 编译性能诊断与大公式优化
- **单模块耗时红线**：每个 Lean 源文件严格控制在 **2,000 行以内**；当单个模块的编译或类型检查耗时超过 **1 分钟** 时，应立即进行声明级性能剖析与热点优化。
- **声明级剖析命令**：
  ```bash
  # 先构建目标模块的上游依赖：
  lake build <ParentModule>
  # 再对目标文件运行声明级 profiler（阈值 50ms）：
  lake env lean --profile -Dprofiler.threshold=50 <Path/To/File.lean>
  ```
- **常见热点优化技巧**：
  1. **分离抽象逻辑形状与庞大具体公式**：对大公式先在抽象公式参数上证明联结词/量词保持引理（如 `FormulaBinderSemantics`），最后再代入具体句子；
  2. **避免大型隐式定义相等展开**：在大模型等式替换中先显式固定参数和目标类型（如使用 `congrArg (membership ℳ input)`）；必要时使用 `simp -implicitDefEqProofs` 避免 Lean 在低透明度下尝试化简庞大证明项；
  3. **跨阶段传输优先组合覆盖链**：使用 `CoveredExtension.trans`、`RelationalCongruence.openFormula_congr` 与 `specification_regraph`，不要逐层展开选择模型或最小不动点定义。
