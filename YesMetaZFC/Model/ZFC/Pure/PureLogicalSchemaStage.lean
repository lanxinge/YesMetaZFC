import YesMetaZFC.Model.ZFC.Pure.PureGraphCoverage
import YesMetaZFC.Model.Interpretation.RelationalInheritance
import YesMetaZFC.Model.ZFC.Pure.PureLogicalSchemaSets
import YesMetaZFC.Model.ZFC.Pure.PureRelatedStage

/-! # 九个逻辑公理集合的统一扩张

七个命题公理集合、量词分配公理集合和等式自反公理集合均由纯分离给出，
保留修正后的原模式成员正文。前一阶段已完成的全部实际图保持不变。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureLogicalSchemaStage
open PureModel PureLogicalSchemaSets
open _root_.YesMetaZFC.Automation.RelationalTranslation
open Nonlogical.BasicSetTheory
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature Expansion.model PureFunctionDefinitions.parameterSorts
universe x
noncomputable abbrev S := Nonlogical.BasicSetTheory.signature
noncomputable abbrev s := SetSort.set
variable {ℳ : Structure.{0,0,0,x} ℒ}

noncomputable def functionGraph (symbol : FunctionSymbol) : Formula ℒ [] (setSort :: PureFunctionDefinitions.parameterSorts symbol) :=
  match symbol with
  | .implicationDistributionAxiomSet => graph .implicationDistribution
  | .selfImplicationAxiomSet => graph .selfImplication
  | .weakeningAxiomSet => graph .weakening
  | .contradictionAxiomSet => graph .contradiction
  | .classicalAxiomSet => graph .classical
  | .explosionAxiomSet => graph .explosion
  | .caseAnalysisAxiomSet => graph .caseAnalysis
  | .quantifierDistributionAxiomSet => graph .quantifierDistribution
  | .equalityReflexivityAxiomSet => graph .equalityReflexivity
  | symbol => PureRelatedStage.interpretation.function symbol

noncomputable def interpretation : Interpretation S ℒ where
  sort := fun _ => setSort
  function := functionGraph
  relation := PureRelatedStage.interpretation.relation

noncomputable def functionCovered : FunctionSymbol → Bool
  | .implicationDistributionAxiomSet => true
  | .selfImplicationAxiomSet => true
  | .weakeningAxiomSet => true
  | .contradictionAxiomSet => true
  | .classicalAxiomSet => true
  | .explosionAxiomSet => true
  | .caseAnalysisAxiomSet => true
  | .quantifierDistributionAxiomSet => true
  | .equalityReflexivityAxiomSet => true
  | symbol => PureRelatedStage.functionCovered symbol
noncomputable def relationCovered := PureRelatedStage.relationCovered

/-- 当前扩张保留上一完整阶段的覆盖与实际图。 -/
theorem prior_extension : CoveredExtension PureRelatedStage.interpretation interpretation.function interpretation.relation
    PureRelatedStage.functionCovered PureRelatedStage.relationCovered functionCovered relationCovered := by
  apply extend_m <;> rfl

theorem functional (hℳ : Theory.Models ℳ theory) : Functional interpretation ℳ := by
  refine update_m SyntaxEncode.function_roundtrip
    [.implicationDistributionAxiomSet, .selfImplicationAxiomSet, .weakeningAxiomSet,
      .contradictionAxiomSet, .classicalAxiomSet, .explosionAxiomSet,
      .caseAnalysisAxiomSet, .quantifierDistributionAxiomSet,
      .equalityReflexivityAxiomSet]
    (PureRelatedStage.functional hℳ) ?_ ?_
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro args <;> cases args
    · exact PureLogicalSchemaSets.functional hℳ .implicationDistribution
    · exact PureLogicalSchemaSets.functional hℳ .selfImplication
    · exact PureLogicalSchemaSets.functional hℳ .weakening
    · exact PureLogicalSchemaSets.functional hℳ .contradiction
    · exact PureLogicalSchemaSets.functional hℳ .classical
    · exact PureLogicalSchemaSets.functional hℳ .explosion
    · exact PureLogicalSchemaSets.functional hℳ .caseAnalysis
    · exact PureLogicalSchemaSets.functional hℳ .quantifierDistribution
    · exact PureLogicalSchemaSets.functional hℳ .equalityReflexivity

noncomputable def expansion (hℳ : Theory.Models ℳ theory) : Expansion interpretation ℳ :=
  _root_.YesMetaZFC.Automation.RelationalTranslation.expansion (functional hℳ)
theorem realizes (hℳ : Theory.Models ℳ theory) : Realizes (expansion hℳ) := expansion_realizes (functional hℳ)

noncomputable def value (hℳ : Theory.Models ℳ theory) : Kind → Carrier ℳ
  | .implicationDistribution => (expansion hℳ).function .implicationDistributionAxiomSet .nil
  | .selfImplication => (expansion hℳ).function .selfImplicationAxiomSet .nil
  | .weakening => (expansion hℳ).function .weakeningAxiomSet .nil
  | .contradiction => (expansion hℳ).function .contradictionAxiomSet .nil
  | .classical => (expansion hℳ).function .classicalAxiomSet .nil
  | .explosion => (expansion hℳ).function .explosionAxiomSet .nil
  | .caseAnalysis => (expansion hℳ).function .caseAnalysisAxiomSet .nil
  | .quantifierDistribution => (expansion hℳ).function .quantifierDistributionAxiomSet .nil
  | .equalityReflexivity => (expansion hℳ).function .equalityReflexivityAxiomSet .nil

theorem value_graph (hℳ : Theory.Models ℳ theory) (kind : Kind) :
    (graph kind).satisfies (templateEnv (.cons (value hℳ kind) .nil)) := by
  cases kind
  case implicationDistribution => exact ((realizes hℳ).function .implicationDistributionAxiomSet .nil _).mpr rfl
  case selfImplication => exact ((realizes hℳ).function .selfImplicationAxiomSet .nil _).mpr rfl
  case weakening => exact ((realizes hℳ).function .weakeningAxiomSet .nil _).mpr rfl
  case contradiction => exact ((realizes hℳ).function .contradictionAxiomSet .nil _).mpr rfl
  case classical => exact ((realizes hℳ).function .classicalAxiomSet .nil _).mpr rfl
  case explosion => exact ((realizes hℳ).function .explosionAxiomSet .nil _).mpr rfl
  case caseAnalysis => exact ((realizes hℳ).function .caseAnalysisAxiomSet .nil _).mpr rfl
  case quantifierDistribution => exact ((realizes hℳ).function .quantifierDistributionAxiomSet .nil _).mpr rfl
  case equalityReflexivity => exact ((realizes hℳ).function .equalityReflexivityAxiomSet .nil _).mpr rfl

/-- 九个正文只读语法阶段已经验证的符号，按覆盖同余同时传输。 -/
private theorem syntax_transfer (hℳ : Theory.Models ℳ theory) (k : Kind) (x : Carrier ℳ) :
    (condition k).satisfies (templateEnv (.cons x .nil) : Env (PureSyntaxStage.expansion hℳ).model [] [s]) ↔
      (condition k).satisfies (templateEnv (.cons x .nil) : Env (expansion hℳ).model [] [s]) :=
  transfer_covered PureSyntaxStage.interpretation interpretation.function interpretation.relation
    _ (PureSyntaxStage.realizes hℳ) _ (realizes hℳ)
    PureSyntaxStage.functionCovered PureSyntaxStage.relationCovered
    (by apply agree_m _ _ SyntaxEncode.function_roundtrip; rfl)
    (by apply agree_m _ _ SyntaxEncode.relation_roundtrip; rfl)
    _ (PureLogicalSchemaSets.dependencies_covered k) _

/-- 九种模式的精确成员规格在同一个实际扩张中成立。 -/
theorem membership_specification (hℳ : Theory.Models ℳ theory) (kind : Kind) (code : Carrier ℳ) :
    membership ℳ code (value hℳ kind) ↔
      (condition kind).satisfies (templateEnv (.cons code .nil) : Env (expansion hℳ).model [] [s]) :=
  ((graph_correct hℳ kind _).mp (value_graph hℳ kind) code).trans
    (syntax_transfer hℳ kind code)

/-- 七项命题公理模式的整个源闭句在统一模型中成立。 -/
theorem propositional_axioms (hℳ : Theory.Models ℳ theory) :
    FormalSystem.propositional_axiom_schema_definition_axiom.satisfies (templateEnv .nil : Env (expansion hℳ).model [] []) := by
  -- 先去掉全称闭包，让七个规格共用同一开放环境。
  unfold FormalSystem.propositional_axiom_schema_definition_axiom
  dsimp only
  rw [Formula.satisfies_forallFreeTop]
  intro code
  rw [← _root_.YesMetaZFC.Automation.ModelClosure.templateEnv_cons]
  let h := fun k => membership_specification hℳ k code
  exact ⟨h .implicationDistribution, h .selfImplication, h .weakening, h .contradiction,
    h .classical, h .explosion, h .caseAnalysis⟩

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureLogicalSchemaStage
