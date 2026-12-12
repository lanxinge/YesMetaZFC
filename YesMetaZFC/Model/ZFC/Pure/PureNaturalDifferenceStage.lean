import YesMetaZFC.Model.Interpretation.RelationalInheritance
import YesMetaZFC.Model.ZFC.Pure.PureNaturalDifference

/-! # 本轮算术与集合构造的统一扩张

只验证截断减法的新增规格。先前的公理沿定义扩张链继承。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureNaturalDifferenceStage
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
  | .naturalDifference => PureNaturalDifference.graph
  | symbol => PureFiniteUniverseStage.functionGraph symbol
noncomputable def functionCovered : Nonlogical.BasicSetTheory.FunctionSymbol → Bool
  | .naturalDifference => true
  | symbol => PureFiniteUniverseStage.functionCovered symbol
noncomputable def relationCovered := PureFiniteUniverseStage.relationCovered
noncomputable def interpretation : Interpretation S ℒ where
  sort := fun _ => setSort
  function := functionGraph
  relation := PureFiniteUniverseStage.interpretation.relation

theorem functional (hℳ : Theory.Models ℳ theory) : Functional interpretation ℳ := by
  refine update_m SyntaxEncode.function_roundtrip [.naturalDifference]
    (PureFiniteUniverseStage.functional hℳ) ?_ ?_
  · rfl
  · intro args
    cases args with | cons left tail =>
    cases tail with | cons right tail =>
    cases tail
    balance [PureNaturalDifference.functional]
noncomputable def expansion (hℳ : Theory.Models ℳ theory) : Expansion interpretation ℳ :=
  _root_.YesMetaZFC.Automation.RelationalTranslation.expansion (functional hℳ)
theorem realizes (hℳ : Theory.Models ℳ theory) : Realizes (expansion hℳ) := expansion_realizes (functional hℳ)

theorem function_from_arithmetic (hℳ : Theory.Models ℳ theory) (symbol : Nonlogical.BasicSetTheory.FunctionSymbol)
    (hGraph : interpretation.function symbol = PureArithmeticStage.interpretation.function symbol)
    (args : Values (expansion hℳ).model.Carrier (S.funcDomain symbol)) :
    (expansion hℳ).function symbol args = (PureArithmeticStage.expansion hℳ).function symbol args := by
  exact function_regraph _ _ _ _ (PureArithmeticStage.realizes hℳ) _ (realizes hℳ) symbol hGraph args
theorem transfer_arithmetic (hℳ : Theory.Models ℳ theory) {parameters : SortContext S} (body : Formula S [] parameters)
    (hTranslate : openFormula interpretation body = openFormula PureArithmeticStage.interpretation body)
    (args : Values (expansion hℳ).model.Carrier parameters) :
    body.satisfies (templateEnv args : Env (PureArithmeticStage.expansion hℳ).model [] parameters) ↔
      body.satisfies (templateEnv args : Env (expansion hℳ).model [] parameters) := by
  balance [transfer_regraph, PureArithmeticStage.realizes hℳ, realizes hℳ]

theorem difference_specification (hℳ : Theory.Models ℳ theory) {left right : Carrier ℳ}
    (hLeft : membership ℳ left (omega hℳ)) (hRight : membership ℳ right (omega hℳ)) (output : Carrier ℳ) :
    FunctionSpecification (expansion hℳ) .naturalDifference (PureNaturalDifference.specification) (.cons left (.cons right .nil)) output :=
  ((realizes hℳ).function .naturalDifference (.cons left (.cons right .nil)) output).symm.trans
    ((PureNaturalDifference.agrees hℳ hLeft hRight output).trans
      (transfer_arithmetic hℳ _ rfl (.cons output (.cons left (.cons right .nil)))))

theorem inherited_round_one {symbol : Nonlogical.BasicSetTheory.RelationSymbol}
    (primitive : PureRoundOneRelations.Primitive symbol) :
    interpretation.relation symbol = openFormula interpretation (PureRoundOneRelations.condition primitive) := by cases primitive <;> rfl

theorem round_one_definition_correct (hℳ : Theory.Models ℳ theory)
    {symbol : Nonlogical.BasicSetTheory.RelationSymbol} (primitive : PureRoundOneRelations.Primitive symbol)
    (args : Values (expansion hℳ).model.Carrier (S.relDomain symbol)) :
    (expansion hℳ).relation symbol args ↔ (PureRoundOneRelations.condition primitive).satisfies (templateEnv args) := by
  balance [realizes_definition, expansion, realizes, inherited_round_one]

/-- 已完成的旧函数通过同一纯图保持所选值。 -/
theorem function_from_difference (hℳ : Theory.Models ℳ theory) (symbol : Nonlogical.BasicSetTheory.FunctionSymbol)
    (hGraph : interpretation.function symbol = PureDifferenceStage.interpretation.function symbol)
    (args : Values (expansion hℳ).model.Carrier (S.funcDomain symbol)) :
    (expansion hℳ).function symbol args = (PureDifferenceStage.expansion hℳ).function symbol args := by
  exact function_regraph _ _ _ _ (PureDifferenceStage.realizes hℳ) _ (realizes hℳ) symbol hGraph args

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureNaturalDifferenceStage
