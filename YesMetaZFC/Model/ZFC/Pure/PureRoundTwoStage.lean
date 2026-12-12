import YesMetaZFC.Model.Interpretation.RelationalInheritance
import YesMetaZFC.Model.ZFC.Pure.PureSequenceFlatten

/-! # 第二轮全部符号的统一纯扩张

展平使用已定义的拼接运算。此处验证展平图的原守卫，其余三项保留在拼接阶段。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureRoundTwoStage
open PureModel PureNaturalInduction
open _root_.YesMetaZFC.Automation.RelationalTranslation
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature Expansion.model PureFunctionDefinitions.parameterSorts
universe x
noncomputable abbrev s := Nonlogical.BasicSetTheory.SetSort.set
noncomputable abbrev S := Nonlogical.BasicSetTheory.signature
variable {ℳ : Structure.{0,0,0,x} ℒ}

noncomputable def functionGraph (symbol : Nonlogical.BasicSetTheory.FunctionSymbol) :
    Formula ℒ [] (setSort :: PureFunctionDefinitions.parameterSorts symbol) :=
  match symbol with
  | .finiteSequenceFlatten => PureSequenceFlatten.graph
  | symbol => PureConcatenationStage.functionGraph symbol
noncomputable def functionCovered : Nonlogical.BasicSetTheory.FunctionSymbol → Bool
  | .finiteSequenceFlatten => true
  | symbol => PureConcatenationStage.functionCovered symbol
noncomputable def relationCovered := PureConcatenationStage.relationCovered
noncomputable def interpretation : Interpretation S ℒ where
  sort := fun _ => setSort
  function := functionGraph
  relation := PureConcatenationStage.interpretation.relation

theorem functional (hℳ : Theory.Models ℳ theory) : Functional interpretation ℳ := by
  refine update_m SyntaxEncode.function_roundtrip [.finiteSequenceFlatten]
    (PureConcatenationStage.functional hℳ) ?_ ?_
  · rfl
  · intro args
    cases args with | cons family tail =>
    cases tail
    exact PureSequenceFlatten.functional hℳ family
noncomputable def expansion (hℳ : Theory.Models ℳ theory) : Expansion interpretation ℳ :=
  _root_.YesMetaZFC.Automation.RelationalTranslation.expansion (functional hℳ)
theorem realizes (hℳ : Theory.Models ℳ theory) : Realizes (expansion hℳ) := expansion_realizes (functional hℳ)

theorem function_preserved (hℳ : Theory.Models ℳ theory) (symbol : Nonlogical.BasicSetTheory.FunctionSymbol)
    (hGraph : interpretation.function symbol = PureConcatenationStage.interpretation.function symbol)
    (args : Values (expansion hℳ).model.Carrier (S.funcDomain symbol)) :
    (expansion hℳ).function symbol args = (PureConcatenationStage.expansion hℳ).function symbol args := by
  exact function_regraph _ _ _ _ (PureConcatenationStage.realizes hℳ) _ (realizes hℳ) symbol hGraph args
theorem transfer (hℳ : Theory.Models ℳ theory) {parameters : SortContext S} (body : Formula S [] parameters)
    (hTranslate : openFormula interpretation body = openFormula PureConcatenationStage.interpretation body)
    (args : Values (expansion hℳ).model.Carrier parameters) :
    body.satisfies (templateEnv args : Env (PureConcatenationStage.expansion hℳ).model [] parameters) ↔
      body.satisfies (templateEnv args : Env (expansion hℳ).model [] parameters) := by
  balance [transfer_regraph, PureConcatenationStage.realizes hℳ, realizes hℳ]

theorem flatten_specification (hℳ : Theory.Models ℳ theory) {family : Carrier ℳ}
    (hFamily : PureSequenceFlatten.Family hℳ family) (output : Carrier ℳ) :
    FunctionSpecification (expansion hℳ) .finiteSequenceFlatten (PureSequenceFlatten.specification) (.cons family .nil) output :=
  ((realizes hℳ).function .finiteSequenceFlatten (.cons family .nil) output).symm.trans
    ((PureSequenceFlatten.agrees hℳ hFamily output).trans (transfer hℳ _ rfl _))

theorem flatten_definition (hℳ : Theory.Models ℳ theory) (family output : Carrier ℳ) :
    (FormalSystem.finite_sequence_flatten_definition_instance (.fvar (.there .here)) (.fvar .here)).satisfies
      (templateEnv (.cons output (.cons family .nil)) : Env (expansion hℳ).model [] [s,s]) := by
  intro hGuard
  have hOld := (transfer hℳ PureSequenceFlatten.guard rfl (.cons output (.cons family .nil))).mpr hGuard
  exact flatten_specification hℳ ((PureSequenceFlatten.family_correct hℳ _ _).mp hOld) output

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureRoundTwoStage
