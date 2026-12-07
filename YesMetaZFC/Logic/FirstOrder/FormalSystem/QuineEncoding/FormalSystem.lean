import YesMetaZFC.Logic.FirstOrder.FormalSystem.QuineEncoding
import YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory.Language

/-!
# FormalSystem 签名的 Quine 编码实例

函数与关系符号直接使用宿主枚举的构造子编号；原生隶属关系使用专用节点，其余
关系统一进入谓词节点。该实例不再依赖 token、名字或边界谓词。
-/

namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.QuineEncoding

open Nonlogical.BasicSetTheory
open scoped FormalSystem.Symbols

noncomputable def fs_relation_kind : RelationSymbol → QuotationRelationKind
  | .membership => .membership
  | _ => .predicate

private noncomputable def allFunctionSymbols : Array FunctionSymbol := #[
  .emptySet, .powerSet, .unorderedPair, .singleton, .orderedPair,
  .leftProjection, .rightProjection, .orderedPairReverse, .cartesianProduct,
  .domain, .range, .relationConverse, .relationComposition, .application,
  .union, .binaryUnion, .successor, .intersection, .binaryIntersection,
  .identity, .mappingCollection, .membershipRelation, .image, .restriction,
  .minimum, .maximum, .initialSegment, .relationRestriction,
  .wellOrderComparisonMap, .orderSum, .orderProduct, .mappingProduct,
  .minimumDifference, .indexOrder, .powerSetBijection, .symmetricDifference,
  .inductiveCore, .omega, .naturalOrderType, .naturalSubsetType,
  .naturalAddition, .naturalMultiplication, .naturalExponentiation,
  .finiteSequenceSpace, .finiteSequenceConcatenation,
  .nonemptyFiniteSequenceSpace, .finiteSequenceFlatten,
  .recursiveSequenceSpace, .omegaRecursiveSequence, .naturalDifference,
  .godelPairing, .transitiveClosure, .finiteHierarchy, .finiteUniverse,
  .finiteSubsetCollection, .implicationDistributionAxiomSet,
  .selfImplicationAxiomSet, .weakeningAxiomSet, .contradictionAxiomSet,
  .classicalAxiomSet, .explosionAxiomSet, .caseAnalysisAxiomSet,
  .specializationAxiomSet, .quantifierDistributionAxiomSet,
  .vacuousQuantifierAxiomSet, .equalitySubstitutionAxiomSet,
  .equalityReflexivityAxiomSet, .baseLogicalAxiomSet, .logicalAxiomSet,
  .relatedNonlogicalSymbolSet, .relatedTermSet, .relatedFormulaSet,
  .relatedFormulaStageSet, .zfcAxiomCodeSet, .completeAxiomCodeSet,
  .syntaxNumeralCode]

private noncomputable def allRelationSymbols : Array RelationSymbol := #[
  .membership, .subset, .properSubset, .isOrderedPair, .isRelation,
  .isEquivalenceRelation, .isFunction, .isMapping, .isInjective,
  .isSurjective, .isBijection, .isTransitiveSet, .isLinearOrder,
  .isOrderIsomorphism, .isOrderIsomorphic, .isOrderEmbedding,
  .isOrderEmbeddable, .isNaturalDiscreteLinearOrder, .isWellOrder,
  .isOrdinal, .isNaturalNumber, .isFinite, .isEquinumerous,
  .cardinalityLeq, .cardinalityStrictLess, .isDedekindFinite,
  .isInductiveSet, .isUnboundedSubset, .isBoundedSubset, .isInfinite,
  .isCountable, .isUncountable, .isCountablyInfinite,
  .isHereditarilyFinite, .omegaPairLess, .isTermCodeAt, .isTermListCodeAt,
  .isFormulaCodeAt, .syntaxTransform, .freeVariableOccurs,
  .isLogicalAxiomCode, .modusPonens, .isStructure, .termValue,
  .atomicSatisfaction, .formulaSatisfactionAtStage, .formulaSatisfaction,
  .isTruth, .isModel, .logicalConsequence, .isTheorem,
  .isRelatedTermCodeAt, .isRelatedTermListCodeAt, .isRelatedFormulaCodeAt,
  .termListValue]

private theorem fn_get_ctorIdx (s : FunctionSymbol) : allFunctionSymbols[s.ctorIdx]? = some s := by
  cases s <;> rfl

private theorem rel_get_ctorIdx (s : RelationSymbol) : allRelationSymbols[s.ctorIdx]? = some s := by
  cases s <;> rfl

private theorem eq_membership_of_kind {relation : RelationSymbol}
    (hKind : fs_relation_kind relation = .membership) : relation = .membership := by
  cases relation <;> cases hKind <;> rfl

noncomputable instance fs_quotation_numbering : QuotationNumbering signature where
  objectSort := SetSort.set
  sort_eq_object := by
    intro sort
    cases sort
    rfl
  function_number := FunctionSymbol.ctorIdx
  relation_number := RelationSymbol.ctorIdx
  function_number_injective := by
    intro left right hEqual
    have hl := fn_get_ctorIdx left
    rw [hEqual, fn_get_ctorIdx right] at hl
    exact Option.some.inj hl.symm
  relation_number_injective := by
    intro left right hEqual
    have hl := rel_get_ctorIdx left
    rw [hEqual, rel_get_ctorIdx right] at hl
    exact Option.some.inj hl.symm
  relation_kind := fs_relation_kind
  membership_domain := by
    intro relation hKind
    rw [eq_membership_of_kind hKind]
  membership_unique := by
    intro left right hLeft hRight
    exact (eq_membership_of_kind hLeft).trans (eq_membership_of_kind hRight).symm

@[simp]
theorem fs_function_number_eq_ctorIdx (function : FunctionSymbol) :
    fs_quotation_numbering.function_number function = function.ctorIdx :=
  rfl

@[simp]
theorem fs_relation_number_eq_ctorIdx (relation : RelationSymbol) :
    fs_quotation_numbering.relation_number relation = relation.ctorIdx :=
  rfl

@[simp]
theorem fs_membership_relation_kind :
    fs_quotation_numbering.relation_kind RelationSymbol.membership =
      QuotationRelationKind.membership :=
  rfl

theorem fs_relation_kind_eq_predicate
    {relation : RelationSymbol} (hRelation : relation ≠ .membership) :
    fs_quotation_numbering.relation_kind relation =
      QuotationRelationKind.predicate := by
  change fs_relation_kind relation = QuotationRelationKind.predicate
  cases relation <;> first | exact absurd rfl hRelation | rfl

@[simp] theorem quote_negation (formula : SetSentence) :
    quote (Formula.neg formula) = neg_codeₘ(quote formula) :=
  rfl

@[simp] theorem quote_implication (left right : SetSentence) :
    quote (Formula.imp left right) =
      imp_codeₘ(quote left, quote right) :=
  rfl

noncomputable abbrev fs_quote {bound free : SortContext signature}
    (formula : Formula signature bound free) : Code :=
  quote formula

end YesMetaZFC.Logic.FirstOrder.FormalSystem.QuineEncoding
