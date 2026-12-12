import YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory.Language

/-! # 对象语言的有限符号表

编解码与定义扩张共用相同的构造子编号。每个符号都能从其编号读回。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT
open Nonlogical.BasicSetTheory
set_option autoImplicit false

namespace SyntaxDecode
noncomputable def functionSymbols : Array FunctionSymbol := #[
  .emptySet, .powerSet, .unorderedPair, .singleton, .orderedPair, .leftProjection,
  .rightProjection, .orderedPairReverse, .cartesianProduct, .domain, .range,
  .relationConverse, .relationComposition, .application, .union, .binaryUnion, .successor,
  .intersection, .binaryIntersection, .identity, .mappingCollection, .membershipRelation,
  .image, .restriction, .minimum, .maximum, .initialSegment, .relationRestriction,
  .wellOrderComparisonMap, .orderSum, .orderProduct, .mappingProduct, .minimumDifference,
  .indexOrder, .powerSetBijection, .symmetricDifference, .inductiveCore, .omega,
  .naturalOrderType, .naturalSubsetType, .naturalAddition, .naturalMultiplication,
  .naturalExponentiation, .finiteSequenceSpace, .finiteSequenceConcatenation,
  .nonemptyFiniteSequenceSpace, .finiteSequenceFlatten, .recursiveSequenceSpace,
  .omegaRecursiveSequence, .naturalDifference, .godelPairing, .transitiveClosure,
  .finiteHierarchy, .finiteUniverse, .finiteSubsetCollection,
  .implicationDistributionAxiomSet, .selfImplicationAxiomSet, .weakeningAxiomSet,
  .contradictionAxiomSet, .classicalAxiomSet, .explosionAxiomSet, .caseAnalysisAxiomSet,
  .specializationAxiomSet, .quantifierDistributionAxiomSet, .vacuousQuantifierAxiomSet,
  .equalitySubstitutionAxiomSet, .equalityReflexivityAxiomSet, .baseLogicalAxiomSet,
  .logicalAxiomSet, .relatedNonlogicalSymbolSet, .relatedTermSet, .relatedFormulaSet,
  .relatedFormulaStageSet, .zfcAxiomCodeSet, .completeAxiomCodeSet, .syntaxNumeralCode]

noncomputable def relationSymbols : Array RelationSymbol := #[
  .membership, .subset, .properSubset, .isOrderedPair, .isRelation, .isEquivalenceRelation,
  .isFunction, .isMapping, .isInjective, .isSurjective, .isBijection, .isTransitiveSet,
  .isLinearOrder, .isOrderIsomorphism, .isOrderIsomorphic, .isOrderEmbedding,
  .isOrderEmbeddable, .isNaturalDiscreteLinearOrder, .isWellOrder, .isOrdinal,
  .isNaturalNumber, .isFinite, .isEquinumerous, .cardinalityLeq, .cardinalityStrictLess,
  .isDedekindFinite, .isInductiveSet, .isUnboundedSubset, .isBoundedSubset, .isInfinite,
  .isCountable, .isUncountable, .isCountablyInfinite, .isHereditarilyFinite, .omegaPairLess,
  .isTermCodeAt, .isTermListCodeAt, .isFormulaCodeAt, .syntaxTransform, .freeVariableOccurs,
  .isLogicalAxiomCode, .modusPonens, .isStructure, .termValue, .atomicSatisfaction,
  .formulaSatisfactionAtStage, .formulaSatisfaction, .isTruth, .isModel, .logicalConsequence,
  .isTheorem, .isRelatedTermCodeAt, .isRelatedTermListCodeAt, .isRelatedFormulaCodeAt,
  .termListValue]

end SyntaxDecode

namespace SyntaxEncode
@[simp] theorem function_roundtrip (symbol : FunctionSymbol) :
    SyntaxDecode.functionSymbols[symbol.ctorIdx]? = some symbol := by cases symbol <;> rfl

@[simp] theorem relation_roundtrip (symbol : RelationSymbol) :
    SyntaxDecode.relationSymbols[symbol.ctorIdx]? = some symbol := by cases symbol <;> rfl

end SyntaxEncode
end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT
