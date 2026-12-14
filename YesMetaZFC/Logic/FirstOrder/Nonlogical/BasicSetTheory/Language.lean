import YesMetaZFC.Logic.Syntax
import YesMetaZFC.Tactic.DSL.Metatheory
/-!
# 基本集合论的具体一阶语言
本模块给元数学层提供一个真正扩展过的单排序签名。等号仍由一阶逻辑核心原生
支持；空集、幂集、配对、关系代数、集合运算、函数运算、序极值、严格初始段、
关系限制以及一阶语义解释都作为定义扩张后的真实符号存在。函数限制与关系限制
使用不同符号，关系像与严格初始段也保持独立。`∈ₘ`、`⊆ₘ` 与 `⊂ₘ` 对应三个
二元关系符号，`is_ordered_pair_formula`、`is_relation_formula` 与语义层谓词则
对应各自的原子公式。所有符号的数学含义都由后续非逻辑公理给出，而不是在语法
层直接展开。
-/
namespace YesMetaZFC
namespace Logic
namespace FirstOrder
namespace Nonlogical
namespace BasicSetTheory
/-- 基本集合论语言只有一个对象 sort。 -/
inductive SetSort where
  | set
  deriving DecidableEq, Repr
/-- 基本集合构造对应的函数符号。 -/
inductive FunctionSymbol where
  | emptySet
  | powerSet
  | unorderedPair
  | singleton
  | orderedPair
  | leftProjection
  | rightProjection
  | orderedPairReverse
  | cartesianProduct
  | domain
  | range
  | relationConverse
  | relationComposition
  | application
  | union
  | binaryUnion
  | successor
  | intersection
  | binaryIntersection
  | identity
  | mappingCollection
  | membershipRelation
  | image
  | restriction
  | minimum
  | maximum
  | initialSegment
  | relationRestriction
  | wellOrderComparisonMap
  | orderSum
  | orderProduct
  | mappingProduct
  | minimumDifference
  | indexOrder
  | powerSetBijection
  | symmetricDifference
  | inductiveCore
  | omega
  | naturalOrderType
  | naturalSubsetType
  | naturalAddition
  | naturalMultiplication
  | naturalExponentiation
  | finiteSequenceSpace
  | finiteSequenceConcatenation
  | nonemptyFiniteSequenceSpace
  | finiteSequenceFlatten
  | recursiveSequenceSpace
  | omegaRecursiveSequence
  | naturalDifference
  | godelPairing
  | transitiveClosure
  | finiteHierarchy
  | finiteUniverse
  | finiteSubsetCollection
  | implicationDistributionAxiomSet
  | selfImplicationAxiomSet
  | weakeningAxiomSet
  | contradictionAxiomSet
  | classicalAxiomSet
  | explosionAxiomSet
  | caseAnalysisAxiomSet
  | specializationAxiomSet
  | quantifierDistributionAxiomSet
  | vacuousQuantifierAxiomSet
  | equalitySubstitutionAxiomSet
  | equalityReflexivityAxiomSet
  | baseLogicalAxiomSet
  | logicalAxiomSet
  | relatedNonlogicalSymbolSet
  | relatedTermSet
  | relatedFormulaSet
  | relatedFormulaStageSet
  | zfcAxiomCodeSet
  | completeAxiomCodeSet
  | syntaxNumeralCode
  deriving DecidableEq, Repr
/-- 基本集合论关系符号。 -/
inductive RelationSymbol where
  | membership
  | subset
  | properSubset
  | isOrderedPair
  | isRelation
  | isEquivalenceRelation
  | isFunction
  | isMapping
  | isInjective
  | isSurjective
  | isBijection
  | isTransitiveSet
  | isLinearOrder
  | isOrderIsomorphism
  | isOrderIsomorphic
  | isOrderEmbedding
  | isOrderEmbeddable
  | isNaturalDiscreteLinearOrder
  | isWellOrder
  | isOrdinal
  | isNaturalNumber
  | isFinite
  | isEquinumerous
  | cardinalityLeq
  | cardinalityStrictLess
  | isDedekindFinite
  | isInductiveSet
  | isUnboundedSubset
  | isBoundedSubset
  | isInfinite
  | isCountable
  | isUncountable
  | isCountablyInfinite
  | isHereditarilyFinite
  | omegaPairLess
  | isTermCodeAt
  | isTermListCodeAt
  | isFormulaCodeAt
  | syntaxTransform
  | freeVariableOccurs
  | isLogicalAxiomCode
  | modusPonens
  | isStructure
  | termValue
  | atomicSatisfaction
  | formulaSatisfactionAtStage
  | formulaSatisfaction
  | isTruth
  | isModel
  | logicalConsequence
  | isTheorem
  | isRelatedTermCodeAt
  | isRelatedTermListCodeAt
  | isRelatedFormulaCodeAt
  | termListValue
  deriving DecidableEq, Repr
/-- 带有基本集合构造和关系谓词的具体一阶签名。 -/
noncomputable abbrev signature : Signature where
  SortSymbol := SetSort
  FuncSymbol := FunctionSymbol
  RelSymbol := RelationSymbol
  funcDomain
    | .emptySet => []
    | .powerSet => [.set]
    | .unorderedPair => [.set, .set]
    | .singleton => [.set]
    | .orderedPair => [.set, .set]
    | .leftProjection => [.set]
    | .rightProjection => [.set]
    | .orderedPairReverse => [.set]
    | .cartesianProduct => [.set, .set]
    | .domain => [.set]
    | .range => [.set]
    | .relationConverse => [.set]
    | .relationComposition => [.set, .set]
    | .application => [.set, .set]
    | .union => [.set]
    | .binaryUnion => [.set, .set]
    | .successor => [.set]
    | .intersection => [.set]
    | .binaryIntersection => [.set, .set]
    | .identity => [.set]
    | .mappingCollection => [.set, .set]
    | .membershipRelation => [.set]
    | .image => [.set, .set]
    | .restriction => [.set, .set]
    | .minimum => [.set, .set]
    | .maximum => [.set, .set]
    | .initialSegment => [.set, .set, .set]
    | .relationRestriction => [.set, .set]
    | .wellOrderComparisonMap => [.set, .set, .set, .set]
    | .orderSum => [.set, .set, .set, .set]
    | .orderProduct => [.set, .set, .set, .set]
    | .mappingProduct => [.set, .set]
    | .minimumDifference => [.set, .set, .set, .set]
    | .indexOrder => [.set, .set, .set, .set]
    | .powerSetBijection => [.set]
    | .symmetricDifference => [.set, .set]
    | .inductiveCore => [.set]
    | .omega => []
    | .naturalOrderType => [.set, .set]
    | .naturalSubsetType => [.set]
    | .naturalAddition => [.set, .set]
    | .naturalMultiplication => [.set, .set]
    | .naturalExponentiation => [.set, .set]
    | .finiteSequenceSpace => [.set]
    | .finiteSequenceConcatenation => [.set, .set]
    | .nonemptyFiniteSequenceSpace => [.set]
    | .finiteSequenceFlatten => [.set]
    | .recursiveSequenceSpace => [.set, .set, .set]
    | .omegaRecursiveSequence => [.set, .set, .set]
    | .naturalDifference => [.set, .set]
    | .godelPairing => [.set, .set]
    | .transitiveClosure => [.set]
    | .finiteHierarchy => []
    | .finiteUniverse => []
    | .finiteSubsetCollection => [.set]
    | .implicationDistributionAxiomSet => []
    | .selfImplicationAxiomSet => []
    | .weakeningAxiomSet => []
    | .contradictionAxiomSet => []
    | .classicalAxiomSet => []
    | .explosionAxiomSet => []
    | .caseAnalysisAxiomSet => []
    | .specializationAxiomSet => []
    | .quantifierDistributionAxiomSet => []
    | .vacuousQuantifierAxiomSet => []
    | .equalitySubstitutionAxiomSet => []
    | .equalityReflexivityAxiomSet => []
    | .baseLogicalAxiomSet => []
    | .logicalAxiomSet => []
    | .relatedNonlogicalSymbolSet => []
    | .relatedTermSet => [.set]
    | .relatedFormulaSet => [.set]
    | .relatedFormulaStageSet => [.set, .set]
    | .zfcAxiomCodeSet => []
    | .completeAxiomCodeSet => []
    | .syntaxNumeralCode => [.set]
  funcCodomain
    | .emptySet => .set
    | .powerSet => .set
    | .unorderedPair => .set
    | .singleton => .set
    | .orderedPair => .set
    | .leftProjection => .set
    | .rightProjection => .set
    | .orderedPairReverse => .set
    | .cartesianProduct => .set
    | .domain => .set
    | .range => .set
    | .relationConverse => .set
    | .relationComposition => .set
    | .application => .set
    | .union => .set
    | .binaryUnion => .set
    | .successor => .set
    | .intersection => .set
    | .binaryIntersection => .set
    | .identity => .set
    | .mappingCollection => .set
    | .membershipRelation => .set
    | .image => .set
    | .restriction => .set
    | .minimum => .set
    | .maximum => .set
    | .initialSegment => .set
    | .relationRestriction => .set
    | .wellOrderComparisonMap => .set
    | .orderSum => .set
    | .orderProduct => .set
    | .mappingProduct => .set
    | .minimumDifference => .set
    | .indexOrder => .set
    | .powerSetBijection => .set
    | .symmetricDifference => .set
    | .inductiveCore => .set
    | .omega => .set
    | .naturalOrderType => .set
    | .naturalSubsetType => .set
    | .naturalAddition => .set
    | .naturalMultiplication => .set
    | .naturalExponentiation => .set
    | .finiteSequenceSpace => .set
    | .finiteSequenceConcatenation => .set
    | .nonemptyFiniteSequenceSpace => .set
    | .finiteSequenceFlatten => .set
    | .recursiveSequenceSpace => .set
    | .omegaRecursiveSequence => .set
    | .naturalDifference => .set
    | .godelPairing => .set
    | .transitiveClosure => .set
    | .finiteHierarchy => .set
    | .finiteUniverse => .set
    | .finiteSubsetCollection => .set
    | .implicationDistributionAxiomSet => .set
    | .selfImplicationAxiomSet => .set
    | .weakeningAxiomSet => .set
    | .contradictionAxiomSet => .set
    | .classicalAxiomSet => .set
    | .explosionAxiomSet => .set
    | .caseAnalysisAxiomSet => .set
    | .specializationAxiomSet => .set
    | .quantifierDistributionAxiomSet => .set
    | .vacuousQuantifierAxiomSet => .set
    | .equalitySubstitutionAxiomSet => .set
    | .equalityReflexivityAxiomSet => .set
    | .baseLogicalAxiomSet => .set
    | .logicalAxiomSet => .set
    | .relatedNonlogicalSymbolSet => .set
    | .relatedTermSet => .set
    | .relatedFormulaSet => .set
    | .relatedFormulaStageSet => .set
    | .zfcAxiomCodeSet => .set
    | .completeAxiomCodeSet => .set
    | .syntaxNumeralCode => .set
  relDomain
    | .membership => [.set, .set]
    | .subset => [.set, .set]
    | .properSubset => [.set, .set]
    | .isOrderedPair => [.set]
    | .isRelation => [.set]
    | .isEquivalenceRelation => [.set]
    | .isFunction => [.set]
    | .isMapping => [.set, .set, .set]
    | .isInjective => [.set, .set, .set]
    | .isSurjective => [.set, .set, .set]
    | .isBijection => [.set, .set, .set]
    | .isTransitiveSet => [.set]
    | .isLinearOrder => [.set, .set]
    | .isOrderIsomorphism => [.set, .set, .set, .set, .set]
    | .isOrderIsomorphic => [.set, .set, .set, .set]
    | .isOrderEmbedding => [.set, .set, .set, .set, .set]
    | .isOrderEmbeddable => [.set, .set, .set, .set]
    | .isNaturalDiscreteLinearOrder => [.set, .set]
    | .isWellOrder => [.set, .set]
    | .isOrdinal => [.set]
    | .isNaturalNumber => [.set]
    | .isFinite => [.set]
    | .isEquinumerous => [.set, .set]
    | .cardinalityLeq => [.set, .set]
    | .cardinalityStrictLess => [.set, .set]
    | .isDedekindFinite => [.set]
    | .isInductiveSet => [.set]
    | .isUnboundedSubset => [.set, .set, .set]
    | .isBoundedSubset => [.set, .set, .set]
    | .isInfinite => [.set]
    | .isCountable => [.set]
    | .isUncountable => [.set]
    | .isCountablyInfinite => [.set]
    | .isHereditarilyFinite => [.set]
    | .omegaPairLess => [.set, .set]
    | .isTermCodeAt => [.set, .set]
    | .isTermListCodeAt => [.set, .set, .set]
    | .isFormulaCodeAt => [.set, .set]
    | .syntaxTransform =>
      [.set, .set, .set, .set, .set, .set, .set]
    | .freeVariableOccurs => [.set, .set, .set]
    | .isLogicalAxiomCode => [.set]
    | .modusPonens => [.set, .set, .set]
    | .isStructure => [.set, .set, .set]
    | .termValue => [.set, .set, .set, .set, .set, .set]
    | .atomicSatisfaction => [.set, .set, .set, .set, .set]
    | .formulaSatisfactionAtStage =>
      [.set, .set, .set, .set, .set, .set]
    | .formulaSatisfaction => [.set, .set, .set, .set, .set]
    | .isTruth => [.set, .set, .set, .set]
    | .isModel => [.set, .set, .set, .set]
    | .logicalConsequence => [.set, .set, .set]
    | .isTheorem => [.set, .set]
    | .isRelatedTermCodeAt => [.set, .set, .set]
    | .isRelatedTermListCodeAt => [.set, .set, .set, .set]
    | .isRelatedFormulaCodeAt => [.set, .set, .set]
    | .termListValue =>
      [.set, .set, .set, .set, .set, .set, .set]
instance signature_sort_decidable_eq : DecidableEq signature.SortSymbol := by
  unfold signature
  infer_instance
instance signature_relation_decidable_eq : DecidableEq signature.RelSymbol := by
  unfold signature
  infer_instance
instance signature_function_decidable_eq : DecidableEq signature.FuncSymbol := by
  unfold signature
  infer_instance
/-- 当前具体语言中的排序上下文。 -/
noncomputable abbrev SetContext := SortContext signature
/-- 当前具体语言中的内在良构项。 -/
noncomputable abbrev SetTerm (bound free : SetContext) :=
  Term signature bound free SetSort.set
/-- 当前具体语言中的内在良构公式。 -/
noncomputable abbrev SetFormula (bound free : SetContext) :=
  Formula signature bound free
/-- 没有外层 bound 变量的集合项。 -/
noncomputable abbrev SetOpenTerm (free : SetContext) := SetTerm [] free
/-- 没有外层 bound 变量的集合论公式。 -/
noncomputable abbrev SetOpenFormula (free : SetContext) := SetFormula [] free
/-- 集合论闭句。 -/
noncomputable abbrev SetSentence := SetFormula [] []
/-- 当前具体语言中的非逻辑理论。 -/
noncomputable abbrev SetTheory := Theory signature

variable {bound free : SetContext}

local notation "SetTerm" => BasicSetTheory.SetTerm bound free
local notation "SetFormula" => BasicSetTheory.SetFormula bound free

/-- 单排序集合论语言中，每个函数符号的参数域都是集合 sort 的复制表。 -/
theoremₛ set_function_domain_replicate
    (symbol : FunctionSymbol) :
    signature.funcDomain symbol =
      List.replicate
        (signature.funcDomain symbol).length SetSort.set := by
  cases symbol <;> rfl

/-- 单排序集合论语言中，每个关系符号的参数域都是集合 sort 的复制表。 -/
theoremₛ set_relation_domain_replicate
    (symbol : RelationSymbol) :
    signature.relDomain symbol =
      List.replicate
        (signature.relDomain symbol).length SetSort.set := by
  cases symbol <;> rfl

/-- 单排序语言中的 free 变量项；上下文成员关系由类型携带。 -/
noncomputable abbrev set_variable (entry : Variable free SetSort.set) : SetTerm :=
  vₘ[entry]
/-- 单排序语言中的 bound 变量项；作用域由类型携带。 -/
noncomputable abbrev set_bound_variable (entry : Variable bound SetSort.set) : SetTerm :=
  bₘ[entry]
/-- 定义扩张后的空集常量项。 -/
noncomputable abbrev empty_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.emptySet]()
/-- 定义扩张后的一元幂集项。 -/
noncomputable abbrev power_set_term (set : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.powerSet](set)
/-- 定义扩张后的二元无序对项。 -/
noncomputable abbrev unordered_pair_term (left right : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.unorderedPair](left, right)
/-- 定义扩张后的一元单点集项。 -/
noncomputable abbrev singleton_term (element : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.singleton](element)
/-- 定义扩张后的二元有序对项。 -/
noncomputable abbrev ordered_pair_term (left right : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.orderedPair](left, right)
/-- 定义扩张后的有序对左投影项。 -/
noncomputable abbrev left_projection_term (pair : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.leftProjection](pair)
/-- 定义扩张后的有序对右投影项。 -/
noncomputable abbrev right_projection_term (pair : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.rightProjection](pair)
/-- 定义扩张后的有序对反转项。 -/
noncomputable abbrev ordered_pair_reverse_term (pair : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.orderedPairReverse](pair)
/-- 定义扩张后的笛卡尔积项。 -/
noncomputable abbrev cartesian_product_term (left right : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.cartesianProduct](left, right)
/-- 定义扩张后的关系定义域项。 -/
noncomputable abbrev domain_term (relation : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.domain](relation)
/-- 定义扩张后的关系值域项。文献中的 `rng` 只保留为索引，公共接口使用 `range`。 -/
noncomputable abbrev range_term (relation : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.range](relation)
/-- 定义扩张后的关系逆项；与单个有序对的反转项严格区分。 -/
noncomputable abbrev relation_converse_term (relation : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.relationConverse](relation)
/-- 定义扩张后的关系复合项，参数顺序对应 `second ∘ first`。 -/
noncomputable abbrev relation_composition_term (second first : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.relationComposition](second, first)
/-- 定义扩张后的函数求值项。 -/
noncomputable abbrev function_application_term (function argument : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.application](function, argument)
/-- 定义扩张后的一元并集项。 -/
noncomputable abbrev union_term (set : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.union](set)
/-- 定义扩张后的二元并项。 -/
noncomputable abbrev binary_union_term (left right : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.binaryUnion](left, right)
/-- 定义扩张后的一元后继项。 -/
noncomputable abbrev successor_term (set : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.successor](set)
/-- 定义扩张后的非空族交集项。 -/
noncomputable abbrev intersection_term (set : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.intersection](set)
/-- 定义扩张后的二元交项。 -/
noncomputable abbrev binary_intersection_term (left right : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.binaryIntersection](left, right)
/-- 定义扩张后的恒等映射项。 -/
noncomputable abbrev identity_term (source : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.identity](source)
/-- 定义扩张后的映射收集项。 -/
noncomputable abbrev mapping_collection_term (source target : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.mappingCollection](source, target)
/-- 定义扩张后的成员关系限制项。 -/
noncomputable abbrev membership_relation_term (source : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.membershipRelation](source)
/-- 定义扩张后的映像项。 -/
noncomputable abbrev image_term (function subset : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.image](function, subset)
/-- 定义扩张后的函数限制项。 -/
noncomputable abbrev restriction_term (function subset : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.restriction](function, subset)
/-- 定义扩张后的最小元项。 -/
noncomputable abbrev minimum_term (relation subset : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.minimum](relation, subset)
/-- 定义扩张后的最大元项。 -/
noncomputable abbrev maximum_term (relation subset : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.maximum](relation, subset)
/-- 指定点在严格序下的初始段项。 -/
noncomputable abbrev initial_segment_term (point relation carrier : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.initialSegment](point, relation, carrier)
/-- 关系在指定子集上的限制项。 -/
noncomputable abbrev relation_restriction_term (relation subset : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.relationRestriction](relation, subset)
/-- 两个良序之间的规范比较映射项。文献索引为 `QR`。 -/
noncomputable abbrev well_order_comparison_map_term (sourceRelation sourceCarrier targetRelation targetCarrier : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.wellOrderComparisonMap](
    sourceRelation, sourceCarrier, targetRelation, targetCarrier)
/-- 两个带载体线性序的序和项。文献记号 `⊕` 只保留为索引。 -/
noncomputable abbrev order_sum_term (firstRelation firstCarrier secondRelation secondCarrier : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.orderSum](
    firstRelation, firstCarrier, secondRelation, secondCarrier)
/-- 两个带载体线性序的词典序积项。文献记号 `⊗` 只保留为索引。 -/
noncomputable abbrev order_product_term (firstRelation firstCarrier secondRelation secondCarrier : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.orderProduct](
    firstRelation, firstCarrier, secondRelation, secondCarrier)
/-- 定义扩张后的映射直积项；文献记号 `⊗` 只保留为索引。 -/
noncomputable abbrev mapping_product_term (firstFunction secondFunction : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.mappingProduct](firstFunction, secondFunction)
/-- 定义扩张后的最小差异点项。 -/
noncomputable abbrev minimum_difference_term (sourceRelation sourceCarrier firstFunction secondFunction : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.minimumDifference](sourceRelation, sourceCarrier, firstFunction, secondFunction)
/-- 定义扩张后的指数序关系项。 -/
noncomputable abbrev index_order_term (sourceRelation sourceCarrier targetRelation targetCarrier : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.indexOrder](
    sourceRelation, sourceCarrier, targetRelation, targetCarrier)
/-- 定义扩张后的幂集编码双射项。 -/
noncomputable abbrev power_set_bijection_term (natural : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.powerSetBijection](natural)
/-- 定义扩张后的对称差项。 -/
noncomputable abbrev symmetric_difference_term (left right : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.symmetricDifference](left, right)
/-- 定义扩张后的归纳核项；文献中的 `U` 仅保留为索引。 -/
noncomputable abbrev inductive_core_term (set : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.inductiveCore](set)
/-- 定义扩张后的常元 `ω`。 -/
noncomputable abbrev omega_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.omega]()
/-- 关系在自然离散线性序上的序型项。 -/
noncomputable abbrev natural_order_type_term (relation carrier : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.naturalOrderType](relation, carrier)
/-- 自然数子集的序型项。 -/
noncomputable abbrev natural_subset_type_term (subset : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.naturalSubsetType](subset)
/-- 自然数加法项。 -/
noncomputable abbrev natural_addition_term (left right : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.naturalAddition](left, right)
/-- 自然数乘法项。 -/
noncomputable abbrev natural_multiplication_term (left right : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.naturalMultiplication](left, right)
/-- 自然数幂项。 -/
noncomputable abbrev natural_exponentiation_term (base exponent : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.naturalExponentiation](base, exponent)
/-- 给定集合上的有限序列空间项。 -/
noncomputable abbrev finite_sequence_space_term (source : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.finiteSequenceSpace](source)
/-- 两个有限序列的顺序合并项。 -/
noncomputable abbrev finite_sequence_concatenation_term (left right : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.finiteSequenceConcatenation](left, right)
/-- 给定集合上的非空有限序列空间项。 -/
noncomputable abbrev nonempty_finite_sequence_space_term (source : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.nonemptyFiniteSequenceSpace](source)
/-- 有限序列族的有限折叠项。 -/
noncomputable abbrev finite_sequence_flatten_term (sequence : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.finiteSequenceFlatten](sequence)
/-- 递归序列空间项。 -/
noncomputable abbrev recursive_sequence_space_term (source seed recursion : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.recursiveSequenceSpace](source, seed, recursion)
/-- 以 `ω` 为索引的递归序列项。 -/
noncomputable abbrev omega_recursive_sequence_term (source seed recursion : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.omegaRecursiveSequence](source, seed, recursion)
/-- 自然数截断减法项。 -/
noncomputable abbrev natural_difference_term (left right : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.naturalDifference](left, right)
/-- 二元 Gödel 配数项；不再先构造对象有序对。 -/
noncomputable abbrev godel_pairing_term (left right : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.godelPairing](left, right)
/-- 标准有限 numeral 的结构码函数项。 -/
noncomputable abbrev syntax_numeral_code_term (number : SetTerm) : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.syntaxNumeralCode](number)
/-- 定义扩张后的传递闭包项。文献索引为 `CDBB`。 -/
noncomputable abbrev transitive_closure_term (set : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.transitiveClosure](set)
/-- 由空集和幂集递归生成的有限层级序列。 -/
noncomputable abbrev finite_hierarchy_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.finiteHierarchy]()
/-- 有限层级的并集常元，即通常记作 `V_ω` 的集合。 -/
noncomputable abbrev finite_universe_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.finiteUniverse]()
/-- 给定集合的所有有限子集组成的集合。文献索引为 `YXZJ`。 -/
noncomputable abbrev finite_subset_collection_term (source : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.finiteSubsetCollection](source)
/-- 第一类蕴含分配公理模式的编码集合。 -/
noncomputable abbrev implication_distribution_axiom_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.implicationDistributionAxiomSet]()
/-- 自蕴含公理模式的编码集合。 -/
noncomputable abbrev self_implication_axiom_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.selfImplicationAxiomSet]()
/-- 弱化公理模式的编码集合。 -/
noncomputable abbrev weakening_axiom_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.weakeningAxiomSet]()
/-- 矛盾前件公理模式的编码集合。 -/
noncomputable abbrev contradiction_axiom_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.contradictionAxiomSet]()
/-- 经典逻辑公理模式的编码集合。 -/
noncomputable abbrev classical_axiom_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.classicalAxiomSet]()
/-- 爆炸律公理模式的编码集合。 -/
noncomputable abbrev explosion_axiom_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.explosionAxiomSet]()
/-- 分类讨论公理模式的编码集合。 -/
noncomputable abbrev case_analysis_axiom_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.caseAnalysisAxiomSet]()
/-- 全称特化公理模式的编码集合。 -/
noncomputable abbrev specialization_axiom_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.specializationAxiomSet]()
/-- 全称量词分配公理模式的编码集合。 -/
noncomputable abbrev quantifier_distribution_axiom_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.quantifierDistributionAxiomSet]()
/-- 无关量词引入公理模式的编码集合。 -/
noncomputable abbrev vacuous_quantifier_axiom_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.vacuousQuantifierAxiomSet]()
/-- 等同律公理模式的编码集合。 -/
noncomputable abbrev equality_substitution_axiom_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.equalitySubstitutionAxiomSet]()
/-- 恒等律公理模式的编码集合。 -/
noncomputable abbrev equality_reflexivity_axiom_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.equalityReflexivityAxiomSet]()
/-- 未作全称闭包的基础逻辑公理编码集合。 -/
noncomputable abbrev base_logical_axiom_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.baseLogicalAxiomSet]()
/-- 在全称量化下闭合后的逻辑公理编码集合。 -/
noncomputable abbrev logical_axiom_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.logicalAxiomSet]()
/-- ZFC 外部公理 quotation 码的专用正向枚举集合。 -/
noncomputable abbrev zfc_axiom_code_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.zfcAxiomCodeSet]()
/--
固定目标理论完整公理 quotation 码的专用正向枚举集合。
它与只枚举基础 ZFC 公理的 `zfc_axiom_code_set_term` 分离；具体目标理论由使用该项的
元理论模块明确给出。
-/
noncomputable abbrev complete_axiom_code_set_term : SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.completeAxiomCodeSet]()
/-- 当前形式语言可使用的全部非逻辑符号编码。文献索引为 `XGFH`。 -/
noncomputable abbrev related_nonlogical_symbol_set_term :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.relatedNonlogicalSymbolSet]()
/-- 仅使用给定非逻辑符号集的项编码集合。文献索引为 `XXng`。 -/
noncomputable abbrev related_term_set_term (symbols : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.relatedTermSet](symbols)
/-- 仅使用给定非逻辑符号集的公式编码集合。文献索引为 `XBDS`。 -/
noncomputable abbrev related_formula_set_term (symbols : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.relatedFormulaSet](symbols)
/-- 指定语言中递归深度不超过给定自然数的公式编码。文献索引为 `BDS*`。 -/
noncomputable abbrev related_formula_stage_set_term (symbols stage : SetTerm) :
    SetTerm :=
  𝒇ₘ[signature; FunctionSymbol.relatedFormulaStageSet](symbols, stage)
/-- 隶属关系原子。 -/
noncomputable abbrev membership_formula (element set : SetTerm) : SetFormula :=
  ℛₘ[signature; RelationSymbol.membership](element, set)
/-- 子集关系原子。 -/
noncomputable abbrev subset_formula (left right : SetTerm) : SetFormula :=
  ℛₘ[signature; RelationSymbol.subset](left, right)
/-- 真子集关系原子。 -/
noncomputable abbrev proper_subset_formula (left right : SetTerm) : SetFormula :=
  ℛₘ[signature; RelationSymbol.properSubset](left, right)
/-- 有序对谓词原子。 -/
noncomputable abbrev is_ordered_pair_formula (pair : SetTerm) : SetFormula :=
  ℛₘ[signature; RelationSymbol.isOrderedPair](pair)
/-- 关系谓词原子。 -/
noncomputable abbrev is_relation_formula (relation : SetTerm) : SetFormula :=
  ℛₘ[signature; RelationSymbol.isRelation](relation)
/-- 等价关系谓词原子；文献索引为 `DJGX`。 -/
noncomputable abbrev is_equivalence_relation_formula (relation : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isEquivalenceRelation](relation)
/-- 集合编码函数谓词原子；文献索引为 `HanS`。 -/
noncomputable abbrev is_function_formula (function : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isFunction](function)
/-- 从指定定义域映入目标集合的映射谓词原子；文献索引为 `InSh`。 -/
noncomputable abbrev is_mapping_formula (function source target : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isMapping](function, source, target)
/-- 单射映射谓词原子。文献索引为 `DanS`。 -/
noncomputable abbrev is_injective_formula (function source target : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isInjective](function, source, target)
/-- 满射映射谓词原子。文献索引为 `ManS`。 -/
noncomputable abbrev is_surjective_formula (function source target : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isSurjective](function, source, target)
/-- 双射映射谓词原子。文献索引为 `ShuS`。 -/
noncomputable abbrev is_bijection_formula (function source target : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isBijection](function, source, target)
/-- 传递集谓词原子。文献索引为 `ChuD`。 -/
noncomputable abbrev is_transitive_set_formula (set : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isTransitiveSet](set)
/-- 线性序谓词原子。文献索引为 `XiXn`。 -/
noncomputable abbrev is_linear_order_formula (relation carrier : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isLinearOrder](relation, carrier)
/-- 序同构映射谓词原子。文献索引为 `TGYS`。 -/
noncomputable abbrev is_order_isomorphism_formula (function sourceRelation sourceCarrier targetRelation targetCarrier : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isOrderIsomorphism](function, sourceRelation, sourceCarrier, targetRelation, targetCarrier)
/-- 序同构关系谓词原子。文献索引为 `XuTG`。 -/
noncomputable abbrev is_order_isomorphic_formula (sourceRelation sourceCarrier targetRelation targetCarrier : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isOrderIsomorphic](sourceRelation, sourceCarrier, targetRelation, targetCarrier)
/-- 序嵌入映射谓词原子。文献索引为 `QRYS`。 -/
noncomputable abbrev is_order_embedding_formula (function sourceRelation sourceCarrier targetRelation targetCarrier : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isOrderEmbedding](function, sourceRelation, sourceCarrier, targetRelation, targetCarrier)
/-- 序可嵌入关系谓词原子。文献索引为 `XuQR`。 -/
noncomputable abbrev is_order_embeddable_formula (sourceRelation sourceCarrier targetRelation targetCarrier : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isOrderEmbeddable](sourceRelation, sourceCarrier, targetRelation, targetCarrier)
/-- 自然离散线性序谓词原子。文献索引为 `Zrlx`。 -/
noncomputable abbrev is_natural_discrete_linear_order_formula (relation carrier : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isNaturalDiscreteLinearOrder](relation, carrier)
/-- 良序谓词原子。文献索引为 `ZX`。 -/
noncomputable abbrev is_well_order_formula (relation carrier : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isWellOrder](relation, carrier)
/-- 序数谓词原子。文献索引为 `XuS`。 -/
noncomputable abbrev is_ordinal_formula (set : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isOrdinal](set)
/-- 自然数谓词原子。文献索引为 `ZRS`。 -/
noncomputable abbrev is_natural_number_formula (set : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isNaturalNumber](set)
/-- 有穷集谓词原子。文献索引为 `YuQn`。 -/
noncomputable abbrev is_finite_formula (set : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isFinite](set)
/-- 等势关系原子。文献记号为 `|left| = |right|`。 -/
noncomputable abbrev is_equinumerous_formula (left right : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isEquinumerous](left, right)
/-- 基数不强于关系原子。文献记号为 `|left| ≤ |right|`。 -/
noncomputable abbrev cardinality_leq_formula (left right : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.cardinalityLeq](left, right)
/-- 基数严格弱于关系原子。文献记号为 `|left| < |right|`。 -/
noncomputable abbrev cardinality_strict_less_formula (left right : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.cardinalityStrictLess](left, right)
/-- 戴德金有限谓词原子。 -/
noncomputable abbrev is_dedekind_finite_formula (set : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isDedekindFinite](set)
/-- 归纳集谓词原子。文献索引为 `Inf`。 -/
noncomputable abbrev is_inductive_set_formula (set : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isInductiveSet](set)
/-- 无界子集谓词原子；文献索引为 `WuJ`。 -/
noncomputable abbrev is_unbounded_subset_formula (subset relation carrier : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isUnboundedSubset](subset, relation, carrier)
/-- 有界子集谓词原子；文献索引为 `YuJ`。 -/
noncomputable abbrev is_bounded_subset_formula (subset relation carrier : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isBoundedSubset](subset, relation, carrier)
/-- 无限集谓词原子；文献索引为 `WuQn`。 -/
noncomputable abbrev is_infinite_formula (set : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isInfinite](set)
/-- 可数集谓词原子；文献索引为 `KeSu`。 -/
noncomputable abbrev is_countable_formula (set : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isCountable](set)
/-- 不可数集谓词原子；文献索引为 `BKeS`。 -/
noncomputable abbrev is_uncountable_formula (set : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isUncountable](set)
/-- 与 `ω` 等势的可数无限集谓词原子；文献索引为 `KSWQ`。 -/
noncomputable abbrev is_countably_infinite_formula (set : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isCountablyInfinite](set)
/-- 遗传有限集谓词原子。文献索引为 `CDYQ`。 -/
noncomputable abbrev is_hereditarily_finite_formula (set : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isHereditarilyFinite](set)
/-- `ω × ω` 上的典型严格关系原子。 -/
noncomputable abbrev omega_pair_less_formula (left right : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.omegaPairLess](left, right)
/-- 在 de Bruijn 深度 `depth` 下是内在良构项码。 -/
noncomputable abbrev is_term_code_at_formula (depth code : SetTerm) : SetFormula :=
  ℛₘ[signature; RelationSymbol.isTermCodeAt](depth, code)
/-- 在 de Bruijn 深度 `depth` 下是内在良构参数列码。 -/
noncomputable abbrev is_term_list_code_at_formula (depth length code : SetTerm) : SetFormula :=
  ℛₘ[signature; RelationSymbol.isTermListCodeAt](depth, length, code)
/-- 在 de Bruijn 深度 `depth` 下是内在良构公式码。 -/
noncomputable abbrev is_formula_code_at_formula (depth code : SetTerm) : SetFormula :=
  ℛₘ[signature; RelationSymbol.isFormulaCodeAt](depth, code)
/-- 统一的结构语法变换图。 -/
noncomputable abbrev syntax_transform_formula
    (kind operation depth variableIndex replacement source target : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.syntaxTransform](
    kind, operation, depth, variableIndex, replacement, source, target)
/-- 指定 free 变量在结构公式码中出现。 -/
noncomputable abbrev free_variable_occurs_formula
    (kind variableIndex code : SetTerm) : SetFormula :=
  ℛₘ[signature; RelationSymbol.freeVariableOccurs](kind, variableIndex, code)
/-- 对象是一条逻辑公理编码。文献索引为 `LJGL`。 -/
noncomputable abbrev is_logical_axiom_code_formula (code : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isLogicalAxiomCode](code)
/-- 三个公式编码构成一次 modus ponens 步骤。 -/
noncomputable abbrev modus_ponens_formula (premise implication conclusion : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.modusPonens](premise, implication, conclusion)
/-- `interpretation` 在非空论域 `carrier` 上解释给定非逻辑符号集。 -/
noncomputable abbrev is_structure_formula (carrier interpretation symbols : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isStructure](carrier, interpretation, symbols)
/-- 指定项在给定结构和变量赋值下的值。 -/
noncomputable abbrev term_value_formula (carrier interpretation symbols assignment term value : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.termValue](carrier, interpretation, symbols, assignment, term, value)
/-- 原子公式在给定结构与赋值下成立。 -/
noncomputable abbrev atomic_satisfaction_formula (carrier interpretation symbols assignment formula : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.atomicSatisfaction](carrier, interpretation, symbols, assignment, formula)
/-- 公式在指定递归阶段、结构与赋值下成立。 -/
noncomputable abbrev formula_satisfaction_at_stage_formula (stage carrier interpretation symbols assignment formula : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.formulaSatisfactionAtStage](stage, carrier, interpretation, symbols, assignment, formula)
/-- 公式在给定结构与赋值下成立。文献索引为 `MnZu`。 -/
noncomputable abbrev formula_satisfaction_formula (carrier interpretation symbols assignment formula : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.formulaSatisfaction](carrier, interpretation, symbols, assignment, formula)
/-- 公式在给定结构中对所有变量赋值为真。文献索引为 `ZhnS`。 -/
noncomputable abbrev is_truth_formula (carrier interpretation symbols formula : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isTruth](carrier, interpretation, symbols, formula)
/-- 给定结构是一个公式理论的模型。文献索引为 `ManZ`、`ZhSh`。 -/
noncomputable abbrev is_model_formula (carrier interpretation symbols theory : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isModel](carrier, interpretation, symbols, theory)
/-- 一个公式是给定理论在指定语言中的语义后承。文献索引为 `LJTL`。 -/
noncomputable abbrev logical_consequence_formula (symbols theory conclusion : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.logicalConsequence](symbols, theory, conclusion)
/-- 一个公式在指定语言的所有结构中为真。文献索引为 `PBZS`。 -/
noncomputable abbrev is_theorem_formula (symbols formula : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.isTheorem](symbols, formula)
/-- 指定非逻辑符号集、de Bruijn 深度下是项码。 -/
noncomputable abbrev is_related_term_code_at_formula
    (symbols depth code : SetTerm) : SetFormula :=
  ℛₘ[signature; RelationSymbol.isRelatedTermCodeAt](symbols, depth, code)
/-- 指定非逻辑符号集、深度和长度下是参数列码。 -/
noncomputable abbrev is_related_term_list_code_at_formula
    (symbols depth length code : SetTerm) : SetFormula :=
  ℛₘ[signature; RelationSymbol.isRelatedTermListCodeAt](
    symbols, depth, length, code)
/-- 指定非逻辑符号集、de Bruijn 深度下是公式码。 -/
noncomputable abbrev is_related_formula_code_at_formula
    (symbols depth code : SetTerm) : SetFormula :=
  ℛₘ[signature; RelationSymbol.isRelatedFormulaCodeAt](symbols, depth, code)
/-- 结构参数列在给定赋值下的逐项值关系。 -/
noncomputable abbrev term_list_value_formula
    (carrier interpretation symbols assignment length arguments values : SetTerm) :
    SetFormula :=
  ℛₘ[signature; RelationSymbol.termListValue](
    carrier, interpretation, symbols, assignment,
    length, arguments, values)

end BasicSetTheory
end Nonlogical
end FirstOrder
end Logic
end YesMetaZFC
