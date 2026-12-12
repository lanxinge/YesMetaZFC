# 纯隶属语言 ZFC 的定义消元与阶段扩张指南

本文档说明如何将带辅助函数与关系符号的工作理论（`intrinsic_zfc_theory`）中的形式推导与模型语义，通过分阶段定义消元（staged definitional elimination）严格回传到 **纯隶属语言 ZFC（`PureModel.theory`）** 中。

---

## 1. 为什么需要定义消元？

在形式化哥德尔不完备定理、Rosser 独立句、Löb 定理与 Tarski 真不可定义性时，对象理论内部需要表达自然数算术、有限序列、语法树编码与证明验证图。直接在仅含隶属关系 $\in$ 和等号 $=$ 的纯语言中手写这些公式会导致公式体积指数级膨胀。

为此，YesMetaZFC 采用 **“支撑语言工作 $\to$ 分阶段纯定义消元”** 的两步架构：
1. **有限支撑公理基**：在扩展签名中精选了 `SupportAxioms.intrinsic_proof.basis.compact.axioms` 的 119 条有限公理基实际用到的 **64 个函数符号与 46 个关系符号**（共 110 个非逻辑符号）。
2. **分阶段纯隶属定义与模型扩张**：在任意纯隶属语言 ZFC 模型 $\mathcal{M} \models \texttt{PureModel.theory}$ 上，按依赖顺序分阶段为这 64 个函数构造纯隶属定义（证明在合法输入 guard 下的存在唯一性）并为 46 个关系给出等价的纯隶属正文。
3. **语义与句法的双向传输**：
   - **完整模型扩张**：[PureCompletedStage.lean](../YesMetaZFC/Model/ZFC/Pure/PureCompletedStage.lean) 给出了全部 110 个符号的最终解释；[PureSupportModels.lean](../YesMetaZFC/Model/ZFC/Pure/PureSupportModels.lean) 证明该扩张满足全部 119 条有限基公理及原无限参数支撑公理；[PureZFCModels.lean](../YesMetaZFC/Model/ZFC/Pure/PureZFCModels.lean) 建立纯 ZFC 模型与规范支撑扩张模型之间的往返对应。
   - **闭句与开放公式的双向推导传输**：[PureSentenceTransfer.lean](../YesMetaZFC/Model/ZFC/Pure/PureSentenceTransfer.lean) 与 [PureOpenTransfer.lean](../YesMetaZFC/Model/ZFC/Pure/PureOpenTransfer.lean) 证明纯句子（及带任意有限自由参数的开放公式）在支撑理论与纯 ZFC 之间具有双向可推导性，从而将 Rosser、D1–D3、Löb、哥德尔第二不完备与 Tarski 真不可定义性全部落实到 `PureModel.theory` 上（详见 [TROPHIES.md](TROPHIES.md)）。

---

## 2. 阶段扩张与内部递归基础设施

| 基础能力 | 核心接口与源码入口 | 适用条件与设计说明 |
| --- | --- | --- |
| **Project 集合论语义桥接** | [ProjectSemantics](../YesMetaZFC/Model/SetTheory/ProjectSemantics.lean)：`formula_correct`、`models_iff`；[PureModel](../YesMetaZFC/Model/ZFC/Pure/PureModel.lean)：`project_models`、`project_modelsZF` | 连接一阶逻辑语法与 `SetTheory` 集合论公式库，显式传入模型公理与有序对解释。 |
| **纯模型上的 Kuratowski 有序对解释** | [PureKuratowskiProject](../YesMetaZFC/Model/ZFC/Pure/PureKuratowskiProject.lean)：`interpretation` | 在纯隶属模型上直接使用已验证的 Kuratowski 有序对关系图。 |
| **纯公式分离与函数替换收集** | [PureSeparation](../YesMetaZFC/Model/ZFC/Pure/PureSeparation.lean)、[PureReplacement](../YesMetaZFC/Model/ZFC/Pure/PureReplacement.lean)：`mapping_exists`、[PureProjectTemplate](../YesMetaZFC/Model/ZFC/Pure/PureProjectTemplate.lean)：`bounded_functional` | 从纯隶属语言的全域单值定义公式与定义域界构造集合函数图。 |
| **跨阶段公式同余与规格传输** | [RelationalCongruence](../YesMetaZFC/Model/Interpretation/RelationalCongruence.lean)：`openFormula_congr`、[RelationalTransfer](../YesMetaZFC/Model/Interpretation/RelationalTransfer.lean)：`transfer_regraph` / `transfer_covered`、[ModelClosure](../YesMetaZFC/Model/Interpretation/ModelClosure.lean) | 当新阶段仅修改未出现在旧公式中的符号解释时，自动将旧阶段已证的函数/关系规格传输至新阶段。 |
| **有限符号表与局部扩张** | [SymbolTable](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/SymbolTable.lean)、[PureGraphCoverage](../YesMetaZFC/Model/ZFC/Pure/PureGraphCoverage.lean)、[PurePredicateCoverage](../YesMetaZFC/Model/ZFC/Pure/PurePredicateCoverage.lean) | 编解码与扩张共用符号编号。`extend_m` 比较旧覆盖上的图，`update_m` 只重证变动行。递归谓词的替换与单调性共用 `selected`，选中行按编号排列。 |
| **覆盖保持链与函数规格继承** | [RelationalInheritance](../YesMetaZFC/Model/Interpretation/RelationalInheritance.lean)：`CoveredExtension`、`FunctionSpecification`、`specification_regraph` | [DefinitionChain](../YesMetaZFC/Model/Interpretation/DefinitionChain.lean) 按扩张链归纳传输已有闭句和开放规格。各阶段的依赖次序与求值分支的汇合见 [PureFinalTransfer](../YesMetaZFC/Model/ZFC/Pure/PureFinalTransfer.lean)。 |
| **模型内部自然数归纳与递推唯一性** | [PureNaturalInduction](../YesMetaZFC/Model/ZFC/Pure/PureNaturalInduction.lean)：`pure_induction`、`source_induction`、`omega_recurrence_ext`、`finite_recurrence_ext` | 归纳性质必须由可分离的一阶对象公式表达（允许模型内部 $\omega$ 在外部非标准）。 |
| **通用内部 $\omega$-迭代** | [PureOmegaIteration](../YesMetaZFC/Model/ZFC/Pure/PureOmegaIteration.lean)：`functional`、`iterates_of_graph` | 给定由自由闭合二元 schema 定义的全单值一步后继算子，在模型内部 $\omega$ 上构造迭代序列。 |
| **单调算子最小不动点与递归语法/求值图** | [PredicateExpansion](../YesMetaZFC/Model/Interpretation/PredicateExpansion.lean)、[PureLeastFixedPoint](../YesMetaZFC/Model/ZFC/Pure/PureLeastFixedPoint.lean)、[PureSyntaxOperator](../YesMetaZFC/Model/ZFC/Pure/PureSyntaxOperator.lean)、[PureValueOperator](../YesMetaZFC/Model/ZFC/Pure/PureValueOperator.lean) | 通过有界单调正算子的最小不动点，在纯模型内部构造递归语法码集合与项求值函数图。 |

---

## 3. 110 个支撑符号的纯定义与规格索引

下表按数学职责分组列出全部 64 个函数符号与 46 个关系符号的纯定义及规格证明所在模块（模块名中的 `RoundOne`、`RoundTwo`、`StageTwo` 等代表分阶段扩张的层序，不代表未完成的临时代码）：

| 符号类别 | 包含的符号名称 | 定义与规格源码入口 |
| --- | --- | --- |
| **基础集合运算（6）** | `emptySet`、`unorderedPair`、`singleton`、`union`、`powerSet`、`successor` | [PureFunctionDefinitions](../YesMetaZFC/Model/ZFC/Pure/PureFunctionDefinitions.lean) |
| **有序对与函数应用（4）** | `orderedPair`、`leftProjection`、`rightProjection`、`application` | [PureRelationFunctions](../YesMetaZFC/Model/ZFC/Pure/PureRelationFunctions.lean) |
| **基本关系谓词（5）** | `membership`、`subset`、`isOrderedPair`、`isRelation`、`isFunction` | [PureRelationDefinitions](../YesMetaZFC/Model/ZFC/Pure/PureRelationDefinitions.lean)（`membership` 直接对应纯签名 $\in$） |
| **笛卡尔积与映射空间（3）** | `cartesianProduct`、`mappingCollection`、`isMapping` | [PureMappingDefinitions](../YesMetaZFC/Model/ZFC/Pure/PureMappingDefinitions.lean)、[PureMappingSpecifications](../YesMetaZFC/Model/ZFC/Pure/PureMappingSpecifications.lean) |
| **定义域、值域与限制（4）** | `domain`、`range`、`identity`、`restriction` | [PureRelationCoordinates](../YesMetaZFC/Model/ZFC/Pure/PureRelationCoordinates.lean)、[PureCoordinateSpecifications](../YesMetaZFC/Model/ZFC/Pure/PureCoordinateSpecifications.lean)、[PureMappingOperations](../YesMetaZFC/Model/ZFC/Pure/PureMappingOperations.lean) |
| **二元集合与关系代数（7）** | `binaryUnion`、`symmetricDifference`、`relationConverse`、`relationComposition`、`membershipRelation`、`image`、`inductiveCore` | [PureRelationSetOperations](../YesMetaZFC/Model/ZFC/Pure/PureRelationSetOperations.lean) |
| **无穷集 $\omega$ 与有序对反转（2）** | `omega`、`orderedPairReverse` | [PureOmegaAndReverse](../YesMetaZFC/Model/ZFC/Pure/PureOmegaAndReverse.lean)、[PureRoundOneSpecifications](../YesMetaZFC/Model/ZFC/Pure/PureRoundOneSpecifications.lean)、[PureStageSemantics](../YesMetaZFC/Model/ZFC/Pure/PureStageSemantics.lean) |
| **等价关系、单满射与传递集（5）** | `isEquivalenceRelation`、`isInjective`、`isSurjective`、`isBijection`、`isTransitiveSet` | [PureRoundOneRelations](../YesMetaZFC/Model/ZFC/Pure/PureRoundOneRelations.lean)、[PureRoundOneSpecifications](../YesMetaZFC/Model/ZFC/Pure/PureRoundOneSpecifications.lean) |
| **线序、良序与序同构（7）** | `isLinearOrder`、`isOrderIsomorphism`、`isOrderIsomorphic`、`isOrderEmbedding`、`isOrderEmbeddable`、`isNaturalDiscreteLinearOrder`、`isWellOrder` | [PureRoundOneRelations](../YesMetaZFC/Model/ZFC/Pure/PureRoundOneRelations.lean)、[PureOrderSemantics](../YesMetaZFC/Model/ZFC/Pure/PureOrderSemantics.lean) |
| **有限性、势比较与有界子集（8）** | `isFinite`、`isEquinumerous`、`cardinalityLeq`、`cardinalityStrictLess`、`isDedekindFinite`、`isInductiveSet`、`isUnboundedSubset`、`isBoundedSubset` | [PureRoundOneRelations](../YesMetaZFC/Model/ZFC/Pure/PureRoundOneRelations.lean)、[PureRoundOneSpecifications](../YesMetaZFC/Model/ZFC/Pure/PureRoundOneSpecifications.lean) |
| **序极值与最小差点（3）** | `minimum`、`maximum`、`minimumDifference` | [PureOrderExtrema](../YesMetaZFC/Model/ZFC/Pure/PureOrderExtrema.lean)、[PureMinimumDifference](../YesMetaZFC/Model/ZFC/Pure/PureMinimumDifference.lean)、[PureDifferenceStage](../YesMetaZFC/Model/ZFC/Pure/PureDifferenceStage.lean) |
| **有界有限子集族与指标序（3）** | `finiteSubsetCollection`、`powerSetBijection`、`indexOrder` | [PureBoundedDefinitions](../YesMetaZFC/Model/ZFC/Pure/PureBoundedDefinitions.lean)、[PureCollectionStage](../YesMetaZFC/Model/ZFC/Pure/PureCollectionStage.lean) |
| **有限序列空间与递归序列（4）** | `finiteSequenceSpace`、`nonemptyFiniteSequenceSpace`、`recursiveSequenceSpace`、`omegaRecursiveSequence` | [PureFiniteSequenceSpace](../YesMetaZFC/Model/ZFC/Pure/PureFiniteSequenceSpace.lean)、[PureSequenceFilters](../YesMetaZFC/Model/ZFC/Pure/PureSequenceFilters.lean)、[PureSequenceStage](../YesMetaZFC/Model/ZFC/Pure/PureSequenceStage.lean) |
| **自然数、遗传有限集与可数性（7）** | `isNaturalNumber`、`isHereditarilyFinite`、`omegaPairLess`、`isCountablyInfinite`、`isUncountable`、`isCountable`、`isInfinite` | [PureNaturalRelations](../YesMetaZFC/Model/ZFC/Pure/PureNaturalRelations.lean)、[PureStageTwoSemantics](../YesMetaZFC/Model/ZFC/Pure/PureStageTwoSemantics.lean) |
| **内部算术运算与 Gödel 配对（4）** | `naturalAddition`、`naturalMultiplication`、`naturalExponentiation`、`godelPairing` | [PureArithmeticRecurrence](../YesMetaZFC/Model/ZFC/Pure/PureArithmeticRecurrence.lean)、[PureOrdinalArithmetic](../YesMetaZFC/Model/ZFC/Pure/PureOrdinalArithmetic.lean)、[PureArithmeticSpecifications](../YesMetaZFC/Model/ZFC/Pure/PureArithmeticSpecifications.lean) |
| **有限层级、传递闭包与自然数差（4）** | `finiteHierarchy`、`finiteUniverse`、`transitiveClosure`、`naturalDifference` | [PureSetIterations](../YesMetaZFC/Model/ZFC/Pure/PureSetIterations.lean)、[PureTransitiveClosure](../YesMetaZFC/Model/ZFC/Pure/PureTransitiveClosure.lean)、[PureNaturalDifference](../YesMetaZFC/Model/ZFC/Pure/PureNaturalDifference.lean) |
| **有限良序的序型（2）** | `naturalOrderType`、`naturalSubsetType` | [PureFiniteOrderTypes](../YesMetaZFC/Model/ZFC/Pure/PureFiniteOrderTypes.lean)、[PureNaturalOrderType](../YesMetaZFC/Model/ZFC/Pure/PureNaturalOrderType.lean)、[PureBoundedNaturalOrder](../YesMetaZFC/Model/ZFC/Pure/PureBoundedNaturalOrder.lean)、[PureNaturalSubsetType](../YesMetaZFC/Model/ZFC/Pure/PureNaturalSubsetType.lean) |
| **有限序列拼接与展平（2）** | `finiteSequenceConcatenation`、`finiteSequenceFlatten` | [PureFiniteSequenceCore](../YesMetaZFC/Model/ZFC/Pure/PureFiniteSequenceCore.lean)、[PureSequenceConcatenation](../YesMetaZFC/Model/ZFC/Pure/PureSequenceConcatenation.lean)、[PureFlattenRecursion](../YesMetaZFC/Model/ZFC/Pure/PureFlattenRecursion.lean)、[PureSequenceFlatten](../YesMetaZFC/Model/ZFC/Pure/PureSequenceFlatten.lean)、[PureRoundTwoStage](../YesMetaZFC/Model/ZFC/Pure/PureRoundTwoStage.lean) |
| **内部语法码与结构谓词（8）** | `isTermCodeAt`、`isTermListCodeAt`、`isFormulaCodeAt`、`relatedNonlogicalSymbolSet`、`isStructure`、`isRelatedTermCodeAt`、`isRelatedTermListCodeAt`、`isRelatedFormulaCodeAt` | [PureSyntaxOperator](../YesMetaZFC/Model/ZFC/Pure/PureSyntaxOperator.lean)、[PureSyntaxFixedPoint](../YesMetaZFC/Model/ZFC/Pure/PureSyntaxFixedPoint.lean)、[PureStructureStage](../YesMetaZFC/Model/ZFC/Pure/PureStructureStage.lean)、[PureRelatedSyntaxOperator](../YesMetaZFC/Model/ZFC/Pure/PureRelatedSyntaxOperator.lean)、[PureRelatedSyntaxFixedPoint](../YesMetaZFC/Model/ZFC/Pure/PureRelatedSyntaxFixedPoint.lean) |
| **语法集合与 MP 规则（3）** | `relatedTermSet`、`relatedFormulaSet`、`modusPonens` | [PureRelatedSyntaxSets](../YesMetaZFC/Model/ZFC/Pure/PureRelatedSyntaxSets.lean)、[PureRelatedStage](../YesMetaZFC/Model/ZFC/Pure/PureRelatedStage.lean) |
| **逻辑公理模式集合（12）** | `implicationDistributionAxiomSet`、`selfImplicationAxiomSet`、`weakeningAxiomSet`、`contradictionAxiomSet`、`classicalAxiomSet`、`explosionAxiomSet`、`caseAnalysisAxiomSet`、`quantifierDistributionAxiomSet`、`equalityReflexivityAxiomSet`、`specializationAxiomSet`、`vacuousQuantifierAxiomSet`、`equalitySubstitutionAxiomSet` | [PureLogicalSchemaSets](../YesMetaZFC/Model/ZFC/Pure/PureLogicalSchemaSets.lean)、[PureLogicalSchemaStage](../YesMetaZFC/Model/ZFC/Pure/PureLogicalSchemaStage.lean)、[PureDependentSchemaSets](../YesMetaZFC/Model/ZFC/Pure/PureDependentSchemaSets.lean)、[PureAllSchemaStage](../YesMetaZFC/Model/ZFC/Pure/PureAllSchemaStage.lean) |
| **语法变换、逻辑公理闭包与项求值（7）** | `syntaxTransform`、`freeVariableOccurs`、`baseLogicalAxiomSet`、`logicalAxiomSet`、`isLogicalAxiomCode`、`termValue`、`termListValue` | [PureTransformStage](../YesMetaZFC/Model/ZFC/Pure/PureTransformStage.lean)、[PureLogicalClosure](../YesMetaZFC/Model/ZFC/Pure/PureLogicalClosure.lean)、[PureLogicalStage](../YesMetaZFC/Model/ZFC/Pure/PureLogicalStage.lean)、[PureValueOperator](../YesMetaZFC/Model/ZFC/Pure/PureValueOperator.lean)、[PureValueFixedPoint](../YesMetaZFC/Model/ZFC/Pure/PureValueFixedPoint.lean)、[PureValueStage](../YesMetaZFC/Model/ZFC/Pure/PureValueStage.lean)、[PureCompletedStage](../YesMetaZFC/Model/ZFC/Pure/PureCompletedStage.lean) |

---

## 4. 调用边界与技术说明

1. **合法输入守卫（Guard）与默认回退值**：一阶逻辑中的函数符号解释必须是全函数。对于带定义域条件的部分运算（如在良序上取最小元、函数求值等），纯定义在合法输入 guard 之外指定默认回退值（如空集 $\emptyset$）。这些 guard 之外的取值仅属于具体模型扩张的构造细节，原理论公理只约束满足 guard 的合法输入。
2. **关系复合与最小差点的参数顺序**：
   - `relationComposition` 的参数槽顺序遵循 `second ∘ first`，通过 `relationComposition_order` 对接顺序复合；
   - `minimumDifference` 接收（源序关系、源载体、第一函数、第二函数）四个参数，其存在性证明使用良序 guard，唯一性仅需线序条件。
3. **序列展平（Flatten）的阶段注意**：`finiteSequenceFlatten` 使用带序列族参数的累积历史算子（累积长度为族长度的后继），证明末值有限性时应调用最新阶段解释上的 `accumulator_finite_values`，不要混用早期尚未定义该符号时的阶段默认解释。
4. **递归语法与求值的最小不动点**：`isTermCodeAt`、`isFormulaCodeAt` 与 `termValue` 的纯定义取单调算子在有界幂集内的**最小不动点**（因此具有唯一输出），并不声称原递归方程的任意不动点唯一。
5. **独立扩展待办**：`omegaRecursiveSequence`（作为递归序列族之并的定义与集合存在性）已完整核验并满足全部 119 条有限公理基；至于在一般合法递归器假设下“该并集在整个 $\omega$ 上构成全函数”的通用定理，不影响当前的元数学主定理（内部算术与语法递推已通过 `PureOmegaIteration` 直接构造），可作为独立集合论引理另行补充。
