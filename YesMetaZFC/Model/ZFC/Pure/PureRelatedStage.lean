import YesMetaZFC.Model.Interpretation.RelationalInheritance
import YesMetaZFC.Model.ZFC.Pure.PureRelatedSyntaxSets
import YesMetaZFC.Logic.FirstOrder.FormalSystem.LogicalRuleEncoding

/-! # 相关语法及其集合的统一纯扩张

两个集合函数在任意参数上有唯一输出，并满足原 guard 下的完整定义。
三个相关语法关系与上一批普通语法、结构定义在此模型中保持成立；
分离规则谓词按已有公式码识别和原蕴涵码等式定义。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureRelatedStage
open PureModel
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
  | .relatedTermSet => PureRelatedSyntaxSets.graph .term
  | .relatedFormulaSet => PureRelatedSyntaxSets.graph .formula
  | symbol => PureRelatedSyntaxStage.interpretation.function symbol

noncomputable def prior : Interpretation S ℒ where
  sort := fun _ => setSort
  function := functionGraph
  relation := PureRelatedSyntaxStage.interpretation.relation

noncomputable def modusPonensBody : Formula S [] [s,s,s] :=
  FormalSystem.modus_ponens_condition (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))

noncomputable def interpretation : Interpretation S ℒ where
  sort := fun _ => setSort
  function := functionGraph
  relation symbol := match symbol with
    | .modusPonens => openFormula prior modusPonensBody
    | symbol => PureRelatedSyntaxStage.interpretation.relation symbol

noncomputable def functionCovered : FunctionSymbol → Bool
  | .relatedTermSet | .relatedFormulaSet => true
  | symbol => PureRelatedSyntaxStage.functionCovered symbol
noncomputable def relationCovered : RelationSymbol → Bool
  | .modusPonens => true
  | symbol => PureRelatedSyntaxStage.relationCovered symbol

theorem functional (hℳ : Theory.Models ℳ theory) : Functional interpretation ℳ := by
  refine update_m SyntaxEncode.function_roundtrip [.relatedTermSet, .relatedFormulaSet]
    (PureRelatedSyntaxStage.functional hℳ) ?_ ?_
  · rfl
  · refine ⟨?_, ?_⟩ <;> intro args
    · cases args with | cons symbols tail =>
      cases tail
      balance [PureRelatedSyntaxSets.functional]
    · cases args with | cons symbols tail =>
      cases tail
      balance [PureRelatedSyntaxSets.functional]

noncomputable def expansion (hℳ : Theory.Models ℳ theory) : Expansion interpretation ℳ :=
  _root_.YesMetaZFC.Automation.RelationalTranslation.expansion (functional hℳ)
theorem realizes (hℳ : Theory.Models ℳ theory) : Realizes (expansion hℳ) := expansion_realizes (functional hℳ)

theorem transfer (hℳ : Theory.Models ℳ theory) {parameters : SortContext S} (body : Formula S [] parameters)
    (hTranslate : openFormula interpretation body = openFormula PureRelatedSyntaxStage.interpretation body)
    (args : Values (expansion hℳ).model.Carrier parameters) :
    body.satisfies (templateEnv args : Env (PureRelatedSyntaxStage.expansion hℳ).model [] parameters) ↔
      body.satisfies (templateEnv args : Env (expansion hℳ).model [] parameters) := by
  balance [transfer_regraph, PureRelatedSyntaxStage.realizes, realizes]

theorem term_set_specification (hℳ : Theory.Models ℳ theory) (symbols output : Carrier ℳ) :
    FunctionSpecification (expansion hℳ) .relatedTermSet ((PureRelatedSyntaxSets.specification .term)) (.cons symbols .nil) output :=
  ((realizes hℳ).function .relatedTermSet (.cons symbols .nil) output).symm.trans
    ((PureRelatedSyntaxSets.graph_correct hℳ .term symbols output).trans (transfer hℳ _ rfl _))

theorem formula_set_specification (hℳ : Theory.Models ℳ theory) (symbols output : Carrier ℳ) :
    FunctionSpecification (expansion hℳ) .relatedFormulaSet ((PureRelatedSyntaxSets.specification .formula)) (.cons symbols .nil) output :=
  ((realizes hℳ).function .relatedFormulaSet (.cons symbols .nil) output).symm.trans
    ((PureRelatedSyntaxSets.graph_correct hℳ .formula symbols output).trans (transfer hℳ _ rfl _))

theorem term_set_definition (hℳ : Theory.Models ℳ theory) (symbols output : Carrier ℳ) :
    (FormalSystem.related_term_set_definition_instance (.fvar (.there .here)) (.fvar .here)).satisfies
      (templateEnv (.cons output (.cons symbols .nil)) : Env (expansion hℳ).model [] [s,s]) :=
  fun _ => term_set_specification hℳ symbols output

theorem formula_set_definition (hℳ : Theory.Models ℳ theory) (symbols output : Carrier ℳ) :
    (FormalSystem.related_formula_set_definition_instance (.fvar (.there .here)) (.fvar .here)).satisfies
      (templateEnv (.cons output (.cons symbols .nil)) : Env (expansion hℳ).model [] [s,s]) :=
  fun _ => formula_set_specification hℳ symbols output

/-- 分离规则精确保留原良构性条件及蕴涵码等式。 -/
theorem modus_ponens_definition (hℳ : Theory.Models ℳ theory) (premise implication conclusion : Carrier ℳ) :
    (expansion hℳ).relation .modusPonens (.cons premise (.cons implication (.cons conclusion .nil))) ↔
      modusPonensBody.satisfies (templateEnv (.cons premise (.cons implication (.cons conclusion .nil))) : Env (expansion hℳ).model [] [s,s,s]) :=
  realizes_definition (expansion hℳ) (realizes hℳ) .modusPonens modusPonensBody rfl _

theorem modus_ponens_dependencies : formulaCovered functionCovered relationCovered modusPonensBody = true := rfl

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureRelatedStage
