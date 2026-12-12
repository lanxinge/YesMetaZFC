# 自然数证明证书、AST 编码（Quotation）与元数学自指架构

本文档说明 YesMetaZFC 中一阶证明系统的算术化（arithmetization）、完整抽象语法树（AST）的自指编码（Quotation）、模型内部证明合成与轨迹正反射（用于证明可证明性条件 D1–D3），以及 Rosser 不完备定理、Löb 定理、哥德尔第二不完备定理与 Tarski 真不可定义性定理的底层编码架构。

---

## 1. 整体架构概览

项目的元数学形式化沿两条紧密衔接的路线展开：

1. **带支撑定义的工作理论（`intrinsic_zfc_theory`）**：
   - 在含 64 个函数与 46 个关系的支撑集合论签名及 119 条有限公理基上，建立**保留完整 11 种公式构造子的单射 AST 编码**（`IntrinsicQuotation`）以及**可计算的自然数证明证书检查器**（`NatEncode` / `NatDecode` / `NatCheck`）。
   - 将整棵证明树的验证过程表示为对象理论内部的集合轨迹与算术关系图（`ReducedNaturalProofPresentation`），并在模型内部完成数码命名、项代入、Modus Ponens 合成（导出 **D2**）以及整棵证明树验证轨迹的内部强归纳正反射（导出无附加反射假设的 **D3**）。
   - 通过带有限自由参数的对角化不动点构造（`ObjectParameterDiagonal`），在此工作理论中证明 Rosser 定理、Löb 定理、哥德尔第二不完备定理与 Tarski 真不可定义性定理。
2. **纯隶属语言 ZFC（`PureModel.theory`）的消元传输与纯公式自身编码**：
   - **可证明性传输**：通过定义消元翻译 $\tau$ 与句子嵌入 $e$（见 [ELIMINATION.md](ELIMINATION.md)），将纯闭句 $\varphi$ 的可证明性定义为 $\Box_Z \varphi := \tau(\Box_T e(\varphi))$，在 `PureModel.theory` 中完整恢复 D1–D3、Löb 定理与哥德尔第二不完备定理（`PureProvability`、`PureLoeb`、`PureSecondIncompleteness`）。
   - **纯公式自身 AST 编码**：由于消元后的纯公式与源支撑公式具有不同的语法树，为了在纯隶属语言中获得**针对最终纯公式自身 AST 编码**的对角不动点与 Tarski 真不可定义性，`PureQuotation` 直接对纯公式 AST 进行编码，并利用定义有限 von Neumann 序数的纯公式 $N_n(x)$ 绑定编码输入槽，从而在不改动底层证明检查器的前提下，构造出纯公式自身编码的带参数不动点（`PureFixedPoint`）与 Tarski 反例（`PureTarski`）。

---

## 2. 宿主可计算自然数证明证书（`NatEncode` / `NatDecode`）

[ZFC/NatEncode.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/NatEncode.lean) 与 [ZFC/NatDecode.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/NatDecode.lean) 提供支撑理论 `intrinsic_zfc_theory` 上闭句证明证书的宿主可计算编解码与布尔检查器：

```lean
intrinsic_zfc_nat_encode : IntrinsicClosedProofCertificate → Nat
intrinsic_zfc_nat_decode : Nat → Option IntrinsicClosedProofCertificate
intrinsic_zfc_nat_check  : Nat → SetSentence → Bool
```

| 核心性质 | 公开定理声明 | 说明 |
| --- | --- | --- |
| **检查器可靠性** | `intrinsic_zfc_nat_check_sound` | 若 `intrinsic_zfc_nat_check c φ = true`，则存在标准一阶推导 `Derives intrinsic_zfc_theory [] φ` |
| **编解码往返恒等** | `intrinsic_zfc_nat_decode_encode` | `decode (encode cert) = some cert`，完整恢复类型化证明证书 |
| **编码单射性** | `intrinsic_zfc_nat_encode_injective` | 不同的闭证明证书映射到不同的自然数 |
| **可推导性充要刻画** | `intrinsic_zfc_derives_iff_nat_certificate` | 闭句 $\varphi$ 在 `intrinsic_zfc_theory` 中可推导，当且仅当存在自然数 $c$ 使检查器返回 `true` |

- **构造性保证**：编码函数沿证明证书结构直接递归计算，不通过经典选择公理从 `Derives` 存在命题中抽取数据；解码器覆盖 Hilbert 系统的全部 6 条核心推导规则。`decode` 返回 `none` 仅表示该自然数不是合法编码的闭证明证书，不意味着目标句子不可证。

---

## 3. 完整 AST 编码（Quotation）与有限公理基表示

| 功能模块 | 源码入口 | 设计边界与说明 |
| --- | --- | --- |
| **保留完整 AST 的 Quotation** | [IntrinsicQuotation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/IntrinsicQuotation.lean)：`quote`、`unquote_quote`、`quote_injective`、`quote_ne`；[IntrinsicQuotationEvaluation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/IntrinsicQuotationEvaluation.lean)：`quote_evaluate` | 完整保留全部 11 种一阶公式构造子（不预先编译为仅含 $\to, \neg, \forall$ 的 Hilbert 子集），并以紧凑结构树项表示，避免展开为巨大的一元后继数码链。 |
| **对象层公式语法识别与解码** | [ObjectFormulaSound](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Arithmetic/ObjectFormulaSound.lean)：`ObjectFormulaSyntax.checked_decode` | 在对象算术层识别合法公式码，覆盖全部自然数输入（含非法编码的拒绝分支）。 |
| **项、参数列与公式的双向往返** | [SyntaxDecode](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/SyntaxDecode.lean)、[SyntaxEncode](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/SyntaxEncode.lean)、[SyntaxCanonical](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/SyntaxCanonical.lean) | 解码器沿输入树及其子树列表作结构递归。正向用 `SyntaxEncode.read_m` 串联各字段的读取等式。反向从解码成功恢复每个字段，证明重新编码恰好得到原树。 |
| **固定规则表的成员证明** | [TableMem](../YesMetaZFC/Tactic/TableMem.lean) | 对已知规则行使用 `by table_mem`。策略在细化时查找行号，内核通过 `List.mem_of_getElem?` 验证该行。含任意符号参数的映射行仍由符号表往返定理和 `List.mem_map` 证明。 |
| **四种语法变换、逻辑公理与推导节点** | [ObjectSyntaxTransform](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Arithmetic/ObjectSyntaxTransform.lean)、[ObjectLogicalAxiom](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Arithmetic/ObjectLogicalAxiom.lean)、[ObjectProofNode](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Arithmetic/ObjectProofNode.lean) | 在对象理论内部表示 4 种类型化语法变换（共 28 条规则）、27 类 Hilbert 逻辑公理模式以及 6 条核心推导规则节点。 |
| **8 条固定 ZFC 公理与 2 个公理模式** | [BaseAxiomPacketSpec](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/BaseAxiomPacketSpec.lean)：`BaseAxiomPacket.presentation` | 精确表示外延、空集、配对、并集、幂集、无穷、正则、选择 8 条固定公理以及分离（Separation）和收集（Collection）两个公理模式（替换模式由分离与收集派生）。 |
| **与原理论推导等价的有限公理基** | [ReducedAxiomPacket](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedAxiomPacket.lean)：`presentation`；[ReducedAxioms](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedAxioms.lean)：`derives_iff` | 由上述 ZFC 公理像加上 119 条有限支撑公理基组成，与原无限参数支撑理论**推导等价**（`derives_iff`）。 |
| **带上下文与结论标注的证明树表示** | [ProofTreeCode](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ProofTreeCode.lean)、[ReducedProofTree](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProofTree.lean)：`derives_iff`；[ReducedProofPresentation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProofPresentation.lean)：`nodeTest`、`presentation` | 将局部节点检查组装为整棵证明树的对象关系图，证明可靠性与接受完备性。 |
| **模型内部自然数码域与 Rosser 实例** | [ReducedNaturalProofPresentation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedNaturalProofPresentation.lean)、[ReducedRosser](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedRosser.lean)、[PureRosserComplete](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureRosserComplete.lean) | 将证明表示限制到模型内部自然数域 $\omega$，完成支撑理论及纯隶属语言 ZFC 的 Rosser 独立句构造。 |

> **与早期 `QuineEncoding` 的区别**：早期 `QuineEncoding.quote` 在编码前会先做 Hilbert 化，从而把不同的派生联结词公式映射到同一编码（在分离/收集模式的公理识别中会产生冲突，见 [SchemaQuotationAudit.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaQuotationAudit.lean)）。当前主线统一使用保留完整 AST 的 `IntrinsicQuotation`。

---

## 4. 可证明性谓词、内部证明合成与 D3 轨迹正反射

在 `ReducedProvability` 中，可证明性谓词 $\Box\varphi$（`ReducedProvability.provable φ`）定义为存在通过内部自然数证明图验证的证明码，一致性句子 $\mathrm{Con}(T)$（`consistency`）定义为 $\neg\Box\bot$。

为了在不假定任何外部反射原则、也不要求模型内部自然数 $\omega$ 外部标准的前提下证明 **D1（必然化）**、**D2（MP 分配律）** 与 **D3（正内省 $\Box\varphi \to \Box\Box\varphi$）**，代码库分三层构建了内部证明合成与轨迹反射链：

### 4.1 内部数码命名、参数化代入与证明节点合成（支撑 D1 与 D2）

| 模块职责 | 核心声明与源码入口 | 技术要点与边界 |
| --- | --- | --- |
| **内部 Gödel 配对与轨迹合并** | [PureGodelPairingInversion](../YesMetaZFC/Model/ZFC/Pure/PureGodelPairingInversion.lean)：`coordinates_unique`；[PureSourceCodingInversion](../YesMetaZFC/Model/ZFC/Pure/PureSourceCodingInversion.lean)；[ObjectTraceComposition](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Arithmetic/ObjectTraceComposition.lean)；[PureSourceTraceComposition](../YesMetaZFC/Model/ZFC/Pure/PureSourceTraceComposition.lean)：`merge`、`insert`、`collect` | 所有坐标与轨迹均留在模型内部 $\omega$ 及幂集界内（允许轨迹在外部无限）；支持两条内部证明轨迹的合并与新根节点插入。 |
| **Horn 规则引入、字段投影与根行提取** | [PureSourceHornConstruction](../YesMetaZFC/Model/ZFC/Pure/PureSourceHornConstruction.lean)：`rule_intro`；[PureSourceProjection](../YesMetaZFC/Model/ZFC/Pure/PureSourceProjection.lean)：`field_node`；[ReducedProofHeaders](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProofHeaders.lean)：`root_header_code`、`root_header` | 从任意内部证明码（结论无需是外部标准 quotation）的根行提取自由变量数、结论字段与子节点连边。 |
| **内部 Modus Ponens 证明合成（D2 核心）** | [ReducedProofLocalConstruction](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProofLocalConstruction.lean)：`mpCodeOf`、`mp_local_code`；[ReducedProofComposition](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProofComposition.lean)：`codeProof_of_node`、`modus_ponens_code`、`modus_ponens` | 在模型内部将 $\varphi \to \psi$ 的证明码与 $\varphi$ 的证明码合并，通过局部语法检查并插入 MP 节点，直接导出 D2（`ReducedProvability.distribution`）。 |
| **纯翻译内部归纳与内部数码总性** | [PureSourceInduction](../YesMetaZFC/Model/ZFC/Pure/PureSourceInduction.lean)：`induction`；[PureSourceNumeralSyntax](../YesMetaZFC/Model/ZFC/Pure/PureSourceNumeralSyntax.lean)：`zero_iff`、`successor_iff`；[PureSourceNumeralTotality](../YesMetaZFC/Model/ZFC/Pure/PureSourceNumeralTotality.lean)：`total`、`functional`、`totalUnique_derives`、`standard_iff` | 对任意可分离对象公式在模型内部 $\omega$ 上作归纳；证明每个内部自然数 $n \in \omega$ 都有唯一的数码项编码，且在标准自然数上与宿主 AST 编码一致。 |
| **数码闭项合法性与参数化 AST 码实例化** | [PureSourceTermConstruction](../YesMetaZFC/Model/ZFC/Pure/PureSourceTermConstruction.lean)；[InternalNumeralQuotation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralQuotation.lean)：`quotation_exists_unique`、`wellFormed_derives`、`graph_term`；[ObjectCodeInstantiation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Arithmetic/ObjectCodeInstantiation.lean)；[PureSourceInstantiation](../YesMetaZFC/Model/ZFC/Pure/PureSourceInstantiation.lean)：`original_quote`、`formula_natural` | 证明每个内部数码在任意内部上下文深度下均为合法闭项码（`graph_term`）；支持固定标准 AST 骨架而向自由槽位填入非标准内部数码。 |
| **语法变换图、非标准数码代入总性与存在引入** | [PureSourceTransformConstruction](../YesMetaZFC/Model/ZFC/Pure/PureSourceTransformConstruction.lean)；[PureSourceSubstitution](../YesMetaZFC/Model/ZFC/Pure/PureSourceSubstitution.lean)：`formula_substitution`；[InternalNumeralSubstitution](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralSubstitution.lean)：`total_derives`；[PureSourceMappedTransform](../YesMetaZFC/Model/ZFC/Pure/PureSourceMappedTransform.lean)；[PureSourcePointInstantiation](../YesMetaZFC/Model/ZFC/Pure/PureSourcePointInstantiation.lean)：`unary_point`；[PureSourceInstantiationSyntax](../YesMetaZFC/Model/ZFC/Pure/PureSourceInstantiationSyntax.lean) | 统一模式 2（点实例化）与模式 3（自由变量代入）在固定 AST 上的输出码，证明非标准数码代入在整个内部 $\omega$ 上的总性与结果语法合法性。 |
| **内部逻辑公理、数码存在引入与多参数连续特化** | [ReducedProofCodeSemantics](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProofCodeSemantics.lean)：`CodeProof`；[ReducedProofLogicalConstruction](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProofLogicalConstruction.lean)：`logical_rule`、`exists_introduction`；[InternalNumeralProof](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralProof.lean)：`exists_introduction`；[InternalNumeralSpecialization](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralSpecialization.lean)：`specialize_values`、`specialize_finite`；[InternalNumeralTransform](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralTransform.lean)：`graph_transform`；[InternalNumeralParameters](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralParameters.lean)：`numeral_point` | 从数码实例 $\varphi(\bar{n})$ 的内部证明直接合成存在句 $\exists x\,\varphi(x)$ 的内部证明（自动消去语法与变换侧条件）；支持对已证定理连续特化任意有限个非标准内部数码参数。 |

### 4.2 内部算术求值与有界量词的正负反射

| 模块职责 | 核心声明与源码入口 | 技术要点与边界 |
| --- | --- | --- |
| **自然数成员、零测试、相等/不等与序关系的正负反射** | [InternalNumeralReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralReflection.lean)：`numeral_induction`；[InternalNumeralArithmeticReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralArithmeticReflection.lean)：`natural_derives`；[InternalNumeralZeroReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralZeroReflection.lean)：`zero`、`nonzero`；[InternalNumeralEqualityRules](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralEqualityRules.lean)：`equal`；[InternalNumeralEqualityReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralEqualityReflection.lean)：`unequal_derives`；[InternalNumeralOrderReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralOrderReflection.lean)：`order`、`weak_order`、`order_derives` | 对模型内部任意自然数 $m, n \in \omega$，将其属于 $\omega$、等于/不等于 $0$、$m = n$ / $m \neq n$ 以及 $m < n$ / $m \le n$ 的真假直接反射为对应的内部可证数码命题。 |
| **加、乘、幂、Gödel 配对、复合编码项与 Quotation 求值** | [InternalArithmeticEvaluation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalArithmeticEvaluation.lean)：`addition_evaluation`、`multiplication_evaluation`、`exponentiation_evaluation`；[InternalTermComposition](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalTermComposition.lean)：`binary_term_evaluation`；[ObjectCodeSubstitution](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Arithmetic/ObjectCodeSubstitution.lean)：`term_mapped`；[InternalPairingEvaluation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalPairingEvaluation.lean)：`pairing_evaluation_derives`；[InternalCodingEvaluation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalCodingEvaluation.lean)；[InternalQuotationEvaluation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalQuotationEvaluation.lean)：`quotation_evaluation` | 通过内部公式归纳生成“复合算术项 / Gödel 配对项 / 字段节点编码项 / 固定 AST Quotation 项等于其结果数码”的内部等式证明。 |
| **复合项原子、布尔联结词与有界量词的正负反射** | [InternalAtomicReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalAtomicReflection.lean)：`atomic_reflection`；[InternalBooleanReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalBooleanReflection.lean)：`boolean_reflection`；[InternalQuantifierReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalQuantifierReflection.lean)：`exists_values`、`forall_counterexample`；[InternalBoundedReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalBoundedReflection.lean)：`bounded_forall_reflection`；[InternalBoundedExistence](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalBoundedExistence.lean)：`bounded_exists_reflection`；[InternalBoundedTerms](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalBoundedTerms.lean)：`bounded_term_reflection`；[InternalPredicateTransport](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalPredicateTransport.lean)：`predicate_transport` | 将含已求值复合项的等式、隶属、命题联结词以及任意内部自然数界下的有界全称/存在量词的正负真值反射为内部证明（不假定内部有界区间在外部有限）。 |

### 4.3 语法图、公理查询与整棵证明树轨迹的内部正反射（支撑 D3）

| 模块职责 | 核心声明与源码入口 | 技术要点与边界 |
| --- | --- | --- |
| **数码递归轨迹与 Horn 规则根行反演** | [InternalTraceReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalTraceReflection.lean)；[InternalVerificationTrace](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalVerificationTrace.lean)：`finite_verification`；[InternalNumeralTraceReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralTraceReflection.lean)：`numeral_trace_positive_derives`；[InternalNumeralTraceDecision](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalNumeralTraceDecision.lean)：`numeral_trace_reflection`；[PureSourceHornElimination](../YesMetaZFC/Model/ZFC/Pure/PureSourceHornElimination.lean)：`rule_cases`；[InternalHornReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalHornReflection.lean)：`horn_rule_values` | 反演内部集合轨迹的根行，自动命名参数并用原子反射消去守卫，在不假设外部有限骨架的前提下完成数码递归轨迹的正负反射。 |
| **投影图、一般语法图与 4 种语法变换的内部正反射** | [InternalProjectionReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalProjectionReflection.lean)：`projection_positive_derives`；[InternalSyntaxReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalSyntaxReflection.lean)：`syntax_positive_derives`；[PureSourceLocalTests](../YesMetaZFC/Model/ZFC/Pure/PureSourceLocalTests.lean)：`codeProof_agreement`；[InternalTransformReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalTransformReflection.lean)：`transform_positive_derives` | 对投影图的 7 条规则、项/参数列/公式语法图以及 4 种语法变换的 28 条规则作分层内部强归纳，覆盖任意非标准索引、上下文与编码。 |
| **公理模式图、传输包、公理行与证明行查询的正反射** | [InternalSchemaGraphs](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalSchemaGraphs.lean)；[InternalPacketReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalPacketReflection.lean)：`packet_positive`；[InternalSchemaReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalSchemaReflection.lean)；[InternalSchemaQueries](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalSchemaQueries.lean)：`axiom_query_positive_derives`；[InternalProofQueries](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalProofQueries.lean)；[InternalProofRowReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalProofRowReflection.lean)：`logical_positive_derives`、`node_positive_derives`、`row_positive_derives` | 将分离/收集/替换模式查询、有限公理表查询、27 类逻辑公理查询及 6 类证明节点行封装查询的正真值反射为内部证明。 |
| **整棵证明树 checked 轨迹、验证矩阵反射与完整 D3** | [InternalCheckedStepReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalCheckedStepReflection.lean)；[PureSourceCheckedConstruction](../YesMetaZFC/Model/ZFC/Pure/PureSourceCheckedConstruction.lean)；[InternalCheckedReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalCheckedReflection.lean)；[InternalCheckedRanking](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalCheckedRanking.lean)：`checked_valid_positive`；[InternalProofTraceReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalProofTraceReflection.lean)：`proof_trace_positive`；[InternalVerificationReflection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/InternalVerificationReflection.lean)：`verification_reflection`、`proof_matrix_reflection`；[ReducedIntrospection](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedIntrospection.lean)：`ReducedProvability.introspection` | 按“子节点编码严格下降 $\to$ 根节点进入子节点阶段”的两阶段秩对证明树的 12 条 checked 规则作内部强归纳，将任意内部证明轨迹反射为该数码实例的内部证明，再经存在引入直接导出 **D3：$T \vdash \Box\varphi \to \Box\Box\varphi$**。 |

---

## 5. 对角化不动点、Löb、第二不完备与 Tarski 四层架构

### 5.1 Löb 定理与哥德尔第二不完备定理的编码连接
- **支撑理论版本**：[ObjectLoebFixedPoint.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Arithmetic/ObjectLoebFixedPoint.lean) 将证明关系图包装为一元反射模板 `reflectionTemplate_m`（表达 $\Box x \to \varphi$），调用通用对角化构造 `ObjectDiagonal.fixedPoint_spec` 生成不动点 $\psi$ 使 $T \vdash \psi \leftrightarrow (\Box\psi \to \varphi)$。[ReducedLoeb.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedLoeb.lean) 结合该不动点与 D1–D3 证得内部 Löb 公理与 Löb 规则；[ReducedSecondIncompleteness.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedSecondIncompleteness.lean) 将 $\varphi$ 取为矛盾句 $\bot$，证得 $T \vdash \mathrm{Con}(T) \to \neg\Box\mathrm{Con}(T)$ 及一致性下的不可证性 $T \nvdash \mathrm{Con}(T)$。
- **纯隶属语言 ZFC 版本**：[PureProvability.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureProvability.lean) 将纯句子 $\varphi$ 先经 `PureSentenceTransfer.embed_m` 嵌入支撑语言，应用 $\Box_T$ 后再经消元翻译 $\tau$ 转回纯公式 `provable_m φ`。`checked_iff_m` 证明检查器接受 $e(\varphi)$ 的证明证书当且仅当 `Derives PureModel.theory [] φ`；`source_canonical_m` 与 `source_roundtrip_m` 在任意纯 ZFC 模型上保持全部内部证明码的可证明性，从而将 D1–D3、Löb 定理（[PureLoeb.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureLoeb.lean)）与第二不完备定理（[PureSecondIncompleteness.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureSecondIncompleteness.lean)）完整迁移至 `PureModel.theory`。

### 5.2 Tarski 真不可定义性的四层编码设计
1. **支撑理论无参数版**（[ObjectTarskiFixedPoint.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Arithmetic/ObjectTarskiFixedPoint.lean)、[ReducedTarski.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedTarski.lean)）：对任意无额外自由参数的一元候选公式 $P(x)$，将其否定交给对角构造得到反例闭句 $L_P$，满足 $T \vdash L_P \leftrightarrow \neg P(\ulcorner L_P \urcorner)$。
2. **支撑理论带有限参数逐赋值版**（[ObjectParameterDiagonal.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Arithmetic/ObjectParameterDiagonal.lean)、[ReducedTarskiParameters.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedTarskiParameters.lean)）：允许候选真谓词 $P(x, \bar{z})$ 携带任意有限个自由参数 $\bar{z}$。自代入表将首槽替换为数码项编码、尾部参数槽保持恒等变量编码，构造出开放反例公式 $L_P(\bar{z})$。其 Quotation 闭项 $\ulcorner L_P \urcorner$ 仅编码公式语法，不依赖参数 $\bar{z}$ 在模型中的取值 $\bar{a}$；从而在**任意模型及每一组固定参数赋值 $\bar{a}$**（无需闭项命名）下均使真值等价式失败。
3. **纯隶属语言保留源编码版**（[PureTarskiSource.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureTarskiSource.lean)）：对纯候选公式 $P(x, \bar{z})$，保留源支撑公式的编码 `IntrinsicQuotation.quote φ`，而将候选谓词与反例中的支撑符号全部消元，排除在纯 ZFC 模型中用纯公式定义源开放公式真值的可能。
4. **纯隶属语言中针对最终纯公式自身 AST 编码的版本**（[PureQuotation.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureQuotation.lean)、[PureFixedPoint.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureFixedPoint.lean)、[PureTarski.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureTarski.lean)）：
   - **纯 AST 直接编码**：`PureQuotation` 直接遍历纯隶属语言公式的 AST（不插入消元翻译见证），并在 [PureQuotationFaithful.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureQuotationFaithful.lean) 中证明编码单射性与解码恢复。
   - **纯数码公式与绑定槽特化**：由于纯隶属语言没有常数或函数符号（无闭数码项），[PureNumeralFormula.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureNumeralFormula.lean) 用纯公式 $N_n(x)$ 唯一定义第 $n$ 个有限 von Neumann 序数。对带一个绑定编码槽的纯正文 $B(x, \bar{z})$，定义特化算子：

     $$
     \mathop{\mathrm{specialize}}\nolimits(B, n) := \exists x\,\bigl(N_n(x) \land B(x, \bar{z})\bigr).
     $$

   - **自身编码闭环**：当 $n = \ulcorner B \urcorner$ 时，$\mathop{\mathrm{specialize}}\nolimits(B, \ulcorner B \urcorner)$ 的**最终纯公式自身 AST 码**恰好由固定语法外壳给出：

     $$
     d(n) = \mathop{\mathrm{node}}\nolimits_{10}\bigl[\mathop{\mathrm{node}}\nolimits_5[\ulcorner N_n \urcorner, n]\bigr].
     $$

     [ObjectExpressionIteration.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Arithmetic/ObjectExpressionIteration.lean) 用两条固定 Horn 规则表示 $n \mapsto \ulcorner N_n \urcorner$ 的递推图，[PureDiagonalGraph.lean](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureDiagonalGraph.lean) 将该图消元为纯公式，从而在 `PureFixedPoint.fixed_point_m` 和 `PureTarski` 中直接获得**编码等于最终纯公式自身 AST 码**的带参数不动点与 Tarski 真不可定义性定理。

---

## 6. 公理模式（分离/收集/替换）的对象图表示

下表列出将分离（Separation）、收集（Collection）与替换（Replacement）公理模式编译为对象理论内部正负可证表示的模块链：

| 处理步骤 | 核心接口与源码入口 | 职责说明 |
| --- | --- | --- |
| **模式外壳与参数叶** | [SchemaEnvelope](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaEnvelope.lean) | `decode_shape_m` 从解码成功恢复输入形状。固定公理直接还原编码树，分离与收集模式保留参数数目、原始正文及正文的解码等式。 |
| **正文项与变量作用域识别** | [SchemaTerm](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaTerm.lean)、[SchemaBodyDerives](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaBodyDerives.lean)、[SchemaObjectGraph](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaObjectGraph.lean)：`Body.condition` | 验证 Project 模式正文中仅含有效束缚变量，并对合法/非法输入生成正负推导 |
| **自然数传输包解码连接** | [NatPacketLink](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/NatPacketLink.lean) | 连接 `NatPacket.decode` 与内部树表示，覆盖非法数据包与错误候选树的拒绝证明 |
| **正文束缚变量重命名** | [SchemaRenameDerives](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaRenameDerives.lean)、[SchemaObjectGraph](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaObjectGraph.lean)：`Rename.condition` | 按下方 6 种目标位置索引表重命名正文中的束缚变量 |
| **模式模板装配与全称闭合** | [SchemaTemplate](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaTemplate.lean)、[SchemaTemplateDerives](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaTemplateDerives.lean)、[SchemaClosure](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaClosure.lean) | 将重命名后的正文填入分离（1 槽）、收集（2 槽）或替换（3 槽）核心模板，并对任意参数长度 $n$ 作外层全称量词闭合 |
| **重命名表连接与核 Quotation 对齐** | [SchemaTable](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaTable.lean)、[SchemaJoinGraph](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaJoinGraph.lean)、[SchemaJoinDerives](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaJoinDerives.lean)、[KernelQuotation](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/KernelQuotation.lean)、[SchemaKernelJoin](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaKernelJoin.lean) | 将 Project 模式树编码通过正式交换定理对齐到核心 `IntrinsicQuotation` 编码 |
| **完整模式数据包的正负表示** | [SchemaPacketSpec](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaPacketSpec.lean)、[SchemaPacketDerives](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaPacketDerives.lean)、[SchemaConclusion](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SchemaConclusion.lean) | `SchemaPacket.actual_positive_number` 与 `actual_negative` 对全体自然数输入完成公理模式识别的正负可推导性证明 |

### 6.1 模式正文的束缚变量重命名索引表
设模式携带 $n$ 个参数（以下 $j$ 遍历 $0 \le j < n$），`SchemaTemplate` 的三个标签 `0, 1, 2` 分别对应分离、收集与替换核心，其正文在各槽位的束缚深度与变量映射表如下：

| 模式正文位置 | 源束缚深度 | 目标束缚深度 | 束缚变量重命名索引表 |
| --- | --- | --- | --- |
| **分离（Separation）** | $n+1$ | $n+3$ | `[0] ++ [j+3]` |
| **收集（Collection）前件** | $n+2$ | $n+3$ | `[0, 1] ++ [j+3]` |
| **收集（Collection）像集** | $n+2$ | $n+4$ | `[0, 1] ++ [j+4]` |
| **替换（Replacement）第一输出** | $n+2$ | $n+3$ | `[1, 2] ++ [j+3]` |
| **替换（Replacement）第二输出** | $n+2$ | $n+3$ | `[0, 2] ++ [j+3]` |
| **替换（Replacement）像集** | $n+2$ | $n+4$ | `[1, 0] ++ [j+4]` |

*(注：原无限参数支撑公理族的参数列规范解码与防捕获代入位于 [SyntaxCanonical](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/SyntaxCanonical.lean)、[SyntaxParameters](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/SyntaxParameters.lean)、[SupportParameterDerives](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/SupportParameterDerives.lean) 与 [SupportRealization](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/SupportRealization.lean)，作为兼容审计层保留，主线已统一采用 119 条有限公理基。)*

---

## 7. 附录：Version 1 自然数数据包（`NatPacket`）编码规范

宿主可计算证书的二进制/自然数序列化格式由 `ProofT.NatPacket` 定义：

1. **有限树结构**：底层数据树为 `Tree.node tag children`，其中节点标签 `tag` 与子节点列表长度均为自然数。下表用 `N(t; x₁, …, xₙ)` 表示标签为 `t`、子树为 `x₁, …, xₙ` 的节点，用 `L(n) = N(n;)` 表示无子树的数值叶节点。
2. **先序 Token 流**：起始 Token 为版本号 `1`，随后按先序遍历输出每个节点的 `tag`、`children.length` 及各棵子树的 Token。
3. **规范无符号 LEB128 编码**：每个 Token 编码为规范无符号 LEB128 字节序列（每字节低 7 位为数值位，最高位标记是否有后续字节，拒绝非规范前导零扩展）。
4. **字节流打包为单个自然数**：若字节序列为 $b_0, \dots, b_{k-1}$，则打包为自然数 $\sum_{i=0}^{k-1} b_i \cdot 256^i + 256^k$（最高位字节 `1` 作为长度终止哨兵）。解码必须恰好消费全部字节，任何截断、尾随多余 Token 或未知版本号均返回 `none`。

### 7.1 项与公式的树编码

上下文表示为 `L(n)`（代表 $n$ 个单一集合排序 `SetSort.set` 的变量）。函数与关系符号编号对应 `SyntaxDecode.functionSymbols`（76 个）与 `relationSymbols`（55 个）中的零基索引：

| 语法类别 | 标签与树结构 | 约束说明 |
| --- | --- | --- |
| **束缚变量项** | `N(0; L(index))` | `index` 必须严格小于当前束缚上下文长度 |
| **自由变量项** | `N(1; L(index))` | `index` 必须严格小于当前自由上下文长度 |
| **函数应用项** | `N(2; L(symbol), arg₁, …)` | 参数个数必须严格匹配签名中 `symbol` 的元数 |
| **替换参数列** | `N(0; term₁, …)` | 列表长度必须等于源自由上下文长度；各 `termᵢ` 在目标上下文中解码 |
| **公式：假 / 真** | `N(0;)` / `N(1;)` | 无参数，分别对应 $\bot$ 与 $\top$ |
| **公式：关系原子** | `N(2; L(relSymbol), arg₁, …)` | 关系编号叶节点后接匹配签名元数的项参数 |
| **公式：等号原子** | `N(3; term₁, term₂)` | 两个项相等 $t_1 = t_2$ |
| **公式：否定** | `N(4; φ)` | $\neg\varphi$ |
| **公式：二元联结词** | `N(5..8; φ, ψ)` | `5` 合取 $\land$，`6` 析取 $\lor$，`7` 蕴涵 $\to$，`8` 双条件 $\leftrightarrow$ |
| **公式：量词** | `N(9..10; body)` | `9` 全称 $\forall$，`10` 存在 $\exists$；解析 `body` 时束缚上下文长度加 1 |

### 7.2 理论公理证书树

顶层公理证书分为两个分支：`N(0; zfc)` 表示 ZFC 公理像，`N(1; support)` 表示支撑公理理论：
- **ZFC 公理分支 `N(0; zfc)`**：
  - 固定公理标签 `L(0) .. L(7)`：依次对应外延、空集、配对、并集、幂集、无穷、正则、选择 8 条无参数闭公理；
  - 分离模式 `N(8; L(n), body)` 与收集模式 `N(9; L(n), body)`：分别在束缚深度 $n+1$ 和 $n+2$ 下按 Project 语法解码 `body` 并检查 `FreeClosed`。
- **支撑公理分支 `N(1; support)`**：沿 `IntrinsicAxiomCertificate` 的组合结构解析（`singleton` 为 `L(0)`，`union` 左右分支为 `N(0; child)` / `N(1; child)`，`indexed` 为 `N(0; index, child)`）。

### 7.3 27 类 Hilbert 逻辑公理与 6 条核心推导规则

| 逻辑公理标签 | `HilbertBaseAxiom` 构造子 | 子节点参数 |
| --- | --- | --- |
| `0` | `implication_distribution` | 3 个公式（$\varphi, \psi, \chi$） |
| `1` | `self_implication` | 1 个公式（$\varphi$） |
| `2` / `3` | `weakening` / `contradiction` | 2 个公式（$\varphi, \psi$） |
| `4` | `classical` | 1 个公式（$\varphi$） |
| `5` / `6` | `explosion` / `case_analysis` | 2 个公式（$\varphi, \psi$） |
| `7` / `8` | `truth_intro` / `falsum_elimination` | 无参数 / 1 个公式 |
| `9` / `10` | `negation_intro` / `negation_elimination` | 1 个公式 |
| `11` / `12` / `13` | `conjunction_intro` / `elim_left` / `elim_right` | 2 个公式 |
| `14` / `15` / `16` | `disjunction_intro_left` / `intro_right` / `elimination` | 2 个公式（`14, 15`）/ 3 个公式（`16`） |
| `17` / `18` / `19` | `biconditional_intro` / `elim_left` / `elim_right` | 2 个公式 |
| `20` | `forall_specialization` | 新增 1 个束缚变量下的正文、1 个实例化项 |
| `21` | `forall_distribution` | 新增 2 个自由变量下的公式 |
| `22` | `vacuous_forall` | 当前自由上下文下的公式 |
| `23` | `exists_introduction` | 新增 1 个束缚变量下的正文、1 个实例化项 |
| `24` | `exists_elimination` | 新增 1 个自由变量下的正文、当前自由上下文的结论公式 |
| `25` / `26` | `equality_substitution` / `equality_reflexivity` | 2 个项 + 新增 1 个束缚变量下的正文 / 1 个项 |

| 推导规则标签 | 规则名称 | 子节点参数与合法性检查 |
| --- | --- | --- |
| `0` | 逻辑公理引入 | 1 棵上述逻辑公理树 |
| `1` | 理论公理引入 | 1 棵顶层理论公理证书树 |
| `2` | 分离规则（Modus Ponens） | 前提证明树、蕴涵证明树（检查前提结论等于蕴涵左端） |
| `3` | 全称概括（Generalization） | 新增 1 个自由变量上下文下的子证明树，输出全称量化结论 |
| `4` | 上下文弱化（Weakening） | 当前上下文目标公式、扩展上下文中的子证明树（检查结论等于 `weakenFree`） |
| `5` | 自由变量统一替换（Substitution） | 源上下文长度、替换项参数列、源上下文子证明树，输出替换后的结论 |
