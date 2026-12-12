import YesMetaZFC.Model.Interpretation.RelationalInheritance
import YesMetaZFC.Model.ZFC.Pure.PureSyntaxStage
import YesMetaZFC.Logic.FirstOrder.FormalSystem.SemanticInterpretation

/-! # 第三轮首批的统一扩张

非逻辑符号全集取模型内部 ω；结构谓词按原正文纯翻译。
三个递归语法谓词保持原方程，已有函数与规格通过纯翻译传输。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureStructureStage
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
  | .relatedNonlogicalSymbolSet => PureSyntaxStage.interpretation.function .omega
  | symbol => PureSyntaxStage.interpretation.function symbol

noncomputable def prior : Interpretation S ℒ where
  sort := fun _ => setSort
  function := functionGraph
  relation := PureSyntaxStage.interpretation.relation

noncomputable def structureBody : Formula S [] [s,s,s] :=
  FormalSystem.structure_condition (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))

noncomputable def interpretation : Interpretation S ℒ where
  sort := fun _ => setSort
  function := functionGraph
  relation symbol := match symbol with
    | .isStructure => openFormula prior structureBody
    | symbol => PureSyntaxStage.interpretation.relation symbol

noncomputable def functionCovered : FunctionSymbol → Bool
  | .relatedNonlogicalSymbolSet => true
  | symbol => PureSyntaxStage.functionCovered symbol
noncomputable def relationCovered : RelationSymbol → Bool
  | .isStructure => true
  | symbol => PureSyntaxStage.relationCovered symbol

theorem functional (hℳ : Theory.Models ℳ theory) : Functional interpretation ℳ := by
  refine update_m SyntaxEncode.function_roundtrip [.relatedNonlogicalSymbolSet]
    (PureSyntaxStage.functional hℳ) ?_ ?_
  · rfl
  · intro args
    cases args
    exact PureSyntaxStage.functional hℳ .omega .nil

noncomputable def expansion (hℳ : Theory.Models ℳ theory) : Expansion interpretation ℳ :=
  _root_.YesMetaZFC.Automation.RelationalTranslation.expansion (functional hℳ)
theorem realizes (hℳ : Theory.Models ℳ theory) : Realizes (expansion hℳ) := expansion_realizes (functional hℳ)

theorem nonlogical_symbols (hℳ : Theory.Models ℳ theory) :
    (expansion hℳ).function .relatedNonlogicalSymbolSet .nil = (expansion hℳ).function .omega .nil := by
  have hGraph := ((realizes hℳ).function .relatedNonlogicalSymbolSet .nil _).mpr rfl
  exact ((realizes hℳ).function .omega .nil _).mp hGraph

theorem nonlogical_definition (hℳ : Theory.Models ℳ theory) :
    FormalSystem.related_nonlogical_symbol_set_definition_axiom.satisfies
      (templateEnv .nil : Env (expansion hℳ).model [] []) := nonlogical_symbols hℳ

theorem structure_definition (hℳ : Theory.Models ℳ theory) (carrier assignment symbols : Carrier ℳ) :
    (expansion hℳ).relation .isStructure (.cons carrier (.cons assignment (.cons symbols .nil))) ↔
      structureBody.satisfies (templateEnv (.cons carrier (.cons assignment (.cons symbols .nil))) : Env (expansion hℳ).model [] [s,s,s]) :=
  realizes_definition (expansion hℳ) (realizes hℳ) .isStructure structureBody rfl _

theorem structure_dependencies : formulaCovered functionCovered relationCovered structureBody = true := rfl

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureStructureStage
