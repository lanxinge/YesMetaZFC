import YesMetaZFC.Model.ZFC.Pure.PureGraphCoverage
import YesMetaZFC.Model.ZFC.Pure.PureRelationSetOperations
import YesMetaZFC.Model.ZFC.Pure.PureOmegaAndReverse
import YesMetaZFC.Model.ZFC.Pure.PureMappingOperations
import YesMetaZFC.Model.ZFC.Pure.PureCoordinateSpecifications
import YesMetaZFC.Model.Interpretation.RelationalDefinitions

/-! # 已消去符号的阶段模型

已完成函数使用其实际纯图。未处理函数临时取空集、未处理关系暂取假，只用于构造
验证当前定义的阶段模型；这些分支不计入消去成果，也不声称实现完整支撑理论。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureStageBase
open PureModel
open _root_.YesMetaZFC.Automation.RelationalTranslation
set_option autoImplicit false
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature PureFunctionDefinitions.parameterSorts
universe x

noncomputable def emptyGraph {parameters : SortContext ℒ} : Formula ℒ [] (setSort :: parameters) :=
  PureFunctionDefinitions.comprehension .falsum

private theorem empty_functional {ℳ : Structure.{0, 0, 0, x} ℒ} (hℳ : Theory.Models ℳ theory)
    {parameters : SortContext ℒ} (args : Values ℳ.Carrier parameters) :
    ∃ output, emptyGraph.satisfies (templateEnv (.cons output args)) ∧
      ∀ other, emptyGraph.satisfies (templateEnv (.cons other args)) → other = output := by
  obtain_dep ⟨output, hEmpty⟩ := PureModel.empty hℳ
  have hGraph : emptyGraph.satisfies (templateEnv (.cons output args)) :=
    (PureFunctionDefinitions.comprehension_correct .falsum args output).mpr
      (fun element => ⟨hEmpty element, False.elim⟩)
  exact ⟨output, hGraph, fun other hOther =>
    PureFunctionDefinitions.comprehension_unique hℳ .falsum args other output hOther hGraph⟩

noncomputable def functionGraph (symbol : Nonlogical.BasicSetTheory.FunctionSymbol) :
    Formula ℒ [] (setSort :: PureFunctionDefinitions.parameterSorts symbol) :=
  match symbol with
  | .emptySet => PureFunctionDefinitions.graph .emptySet
  | .powerSet => PureFunctionDefinitions.graph .powerSet
  | .unorderedPair => PureFunctionDefinitions.graph .unorderedPair
  | .singleton => PureFunctionDefinitions.graph .singleton
  | .union => PureFunctionDefinitions.graph .union
  | .successor => PureFunctionDefinitions.graph .successor
  | .orderedPair => PureRelationFunctions.graph .orderedPair
  | .leftProjection => PureRelationFunctions.graph .leftProjection
  | .rightProjection => PureRelationFunctions.graph .rightProjection
  | .application => PureRelationFunctions.graph .application
  | .cartesianProduct => PureMappingDefinitions.graph .cartesianProduct
  | .mappingCollection => PureMappingDefinitions.graph .mappingCollection
  | .domain => PureRelationCoordinates.graph .domain
  | .range => PureRelationCoordinates.graph .range
  | .identity => PureMappingOperations.graph .identity
  | .restriction => PureMappingOperations.graph .restriction
  | .binaryUnion => PureRelationSetOperations.graph .binaryUnion
  | .symmetricDifference => PureRelationSetOperations.graph .symmetricDifference
  | .relationConverse => PureRelationSetOperations.graph .relationConverse
  | .relationComposition => PureRelationSetOperations.graph .relationComposition
  | .membershipRelation => PureRelationSetOperations.graph .membershipRelation
  | .image => PureRelationSetOperations.graph .image
  | .inductiveCore => PureRelationSetOperations.graph .inductiveCore
  | .omega => PureOmegaAndReverse.graph .omega
  | .orderedPairReverse => PureOmegaAndReverse.graph .orderedPairReverse
  | _ => emptyGraph

noncomputable def functionCovered : Nonlogical.BasicSetTheory.FunctionSymbol → Bool
  | .emptySet | .powerSet | .unorderedPair | .singleton | .union | .successor | .orderedPair | .leftProjection | .rightProjection | .application | .cartesianProduct | .mappingCollection | .domain | .range | .identity | .restriction | .binaryUnion | .symmetricDifference | .relationConverse | .relationComposition | .membershipRelation | .image | .inductiveCore | .omega | .orderedPairReverse => true
  | _ => false

noncomputable def relationCovered : Nonlogical.BasicSetTheory.RelationSymbol → Bool
  | .membership | .subset | .isOrderedPair | .isRelation | .isFunction | .isMapping => true
  | _ => false

noncomputable def interpretation : Interpretation Nonlogical.BasicSetTheory.signature ℒ where
  sort := fun _ => setSort
  function := functionGraph
  relation symbol := match symbol with
    | .membership => PureRelationDefinitions.relationGraph .membership
    | .subset => PureRelationDefinitions.relationGraph .subset
    | .isOrderedPair => PureRelationDefinitions.relationGraph .isOrderedPair
    | .isRelation => PureRelationDefinitions.relationGraph .isRelation
    | .isFunction => PureRelationDefinitions.relationGraph .isFunction
    | .isMapping => PureMappingDefinitions.isMappingGraph
    | _ => .falsum

theorem functional {ℳ : Structure.{0, 0, 0, x} ℒ} (hℳ : Theory.Models ℳ theory) :
    Functional interpretation ℳ := by
  refine update_m SyntaxEncode.function_roundtrip (SyntaxDecode.functionSymbols.toList.filter functionCovered)
    (fun s (args : Values (fun _ => Carrier ℳ) (Nonlogical.BasicSetTheory.signature.funcDomain s)) =>
      empty_functional hℳ (mapValues interpretation args)) ?_ ?_
  · rfl
  · exact ⟨
      fun args => PureFunctionDefinitions.functional hℳ .emptySet (mapValues interpretation args),
      fun args => PureFunctionDefinitions.functional hℳ .powerSet (mapValues interpretation args),
      fun args => PureFunctionDefinitions.functional hℳ .unorderedPair (mapValues interpretation args),
      fun args => PureFunctionDefinitions.functional hℳ .singleton (mapValues interpretation args),
      fun args => PureRelationFunctions.functional hℳ .orderedPair (mapValues interpretation args),
      fun args => PureRelationFunctions.functional hℳ .leftProjection (mapValues interpretation args),
      fun args => PureRelationFunctions.functional hℳ .rightProjection (mapValues interpretation args),
      fun args => PureOmegaAndReverse.functional hℳ .orderedPairReverse (mapValues interpretation args),
      fun args => PureMappingDefinitions.functional hℳ .cartesianProduct (mapValues interpretation args),
      fun args => PureRelationCoordinates.functional hℳ .domain (mapValues interpretation args),
      fun args => PureRelationCoordinates.functional hℳ .range (mapValues interpretation args),
      fun args => PureRelationSetOperations.functional hℳ .relationConverse (mapValues interpretation args),
      fun args => PureRelationSetOperations.functional hℳ .relationComposition (mapValues interpretation args),
      fun args => PureRelationFunctions.functional hℳ .application (mapValues interpretation args),
      fun args => PureFunctionDefinitions.functional hℳ .union (mapValues interpretation args),
      fun args => PureRelationSetOperations.functional hℳ .binaryUnion (mapValues interpretation args),
      fun args => PureFunctionDefinitions.functional hℳ .successor (mapValues interpretation args),
      fun args => PureMappingOperations.functional hℳ .identity (mapValues interpretation args),
      fun args => PureMappingDefinitions.functional hℳ .mappingCollection (mapValues interpretation args),
      fun args => PureRelationSetOperations.functional hℳ .membershipRelation (mapValues interpretation args),
      fun args => PureRelationSetOperations.functional hℳ .image (mapValues interpretation args),
      fun args => PureMappingOperations.functional hℳ .restriction (mapValues interpretation args),
      fun args => PureRelationSetOperations.functional hℳ .symmetricDifference (mapValues interpretation args),
      fun args => PureRelationSetOperations.functional hℳ .inductiveCore (mapValues interpretation args),
      fun args => PureOmegaAndReverse.functional hℳ .omega (mapValues interpretation args)⟩

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureStageBase
