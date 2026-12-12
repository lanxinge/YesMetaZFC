import YesMetaZFC.Model.Interpretation.RelationalInheritance
import YesMetaZFC.Model.ZFC.Pure.PureSequenceFilters

/-! # 递归序列族与其并集的统一扩张

先实现两个序列族，再以其并集实现原 ω 递归序列算子。各阶段的定义保持通过
纯公式翻译证明，避免在模型选择项上进行庞大的定义展开。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureSequenceStage
open PureModel
open _root_.YesMetaZFC.Automation.RelationalTranslation
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature Expansion.model PureFunctionDefinitions.parameterSorts
universe x
noncomputable abbrev s := Nonlogical.BasicSetTheory.SetSort.set
noncomputable abbrev S := Nonlogical.BasicSetTheory.signature

noncomputable def filterFunction (symbol : Nonlogical.BasicSetTheory.FunctionSymbol) :
    Formula ℒ [] (setSort :: PureFunctionDefinitions.parameterSorts symbol) :=
  match symbol with
  | .nonemptyFiniteSequenceSpace => PureSequenceFilters.graph .nonemptyFiniteSequenceSpace
  | .recursiveSequenceSpace => PureSequenceFilters.graph .recursiveSequenceSpace
  | symbol => PureCollectionStage.functionGraph symbol

noncomputable def filterCovered : Nonlogical.BasicSetTheory.FunctionSymbol → Bool
  | .nonemptyFiniteSequenceSpace | .recursiveSequenceSpace => true
  | symbol => PureCollectionStage.functionCovered symbol

noncomputable def filterInterpretation : Interpretation S ℒ where
  sort := fun _ => setSort
  function := filterFunction
  relation := PureNaturalRelations.interpretation.relation

theorem filter_functional {ℳ : Structure.{0,0,0,x} ℒ} (hℳ : Theory.Models ℳ theory) :
    Functional filterInterpretation ℳ := by
  refine update_m SyntaxEncode.function_roundtrip [.nonemptyFiniteSequenceSpace, .recursiveSequenceSpace]
    (PureCollectionStage.functional hℳ) ?_ ?_
  · rfl
  · exact ⟨fun args => PureSequenceFilters.functional hℳ .nonemptyFiniteSequenceSpace args,
           fun args => PureSequenceFilters.functional hℳ .recursiveSequenceSpace args⟩

noncomputable def filterExpansion {ℳ : Structure.{0,0,0,x} ℒ} (hℳ : Theory.Models ℳ theory) : Expansion filterInterpretation ℳ :=
  expansion (filter_functional hℳ)

theorem filter_realizes {ℳ : Structure.{0,0,0,x} ℒ} (hℳ : Theory.Models ℳ theory) : Realizes (filterExpansion hℳ) :=
  expansion_realizes (filter_functional hℳ)

noncomputable def omegaSpec : Formula S [] [s,s,s,s] :=
  Nonlogical.BasicSetTheory.omega_recursive_sequence_spec (.fvar (.there .here))
    (.fvar (.there (.there .here))) (.fvar (.there (.there (.there .here)))) (.fvar .here)

noncomputable def omegaGraph : Formula ℒ [] [setSort,setSort,setSort,setSort] := openFormula filterInterpretation omegaSpec

theorem omega_dependencies_covered :
    formulaCovered filterCovered PureNaturalRelations.relationCovered omegaSpec = true := rfl

/-- 原定义为递归序列族的并集；其纯图在任意输入上都有唯一输出。 -/
theorem omega_functional {ℳ : Structure.{0,0,0,x} ℒ} (hℳ : Theory.Models ℳ theory)
    (source seed recursion : Carrier ℳ) :
    ∃ output, omegaGraph.satisfies (templateEnv (.cons output (.cons source (.cons seed (.cons recursion .nil))))) ∧
      ∀ other, omegaGraph.satisfies (templateEnv (.cons other (.cons source (.cons seed (.cons recursion .nil))))) → other = output := by
  let output := (filterExpansion hℳ).function .union
    (.cons ((filterExpansion hℳ).function .recursiveSequenceSpace (.cons source (.cons seed (.cons recursion .nil)))) .nil)
  refine ⟨output, ?_, ?_⟩
  · exact (openFormula_correct (filterExpansion hℳ) (filter_realizes hℳ) omegaSpec
      (.cons output (.cons source (.cons seed (.cons recursion .nil))))).mpr rfl
  · intro other hOther
    exact (openFormula_correct (filterExpansion hℳ) (filter_realizes hℳ) omegaSpec
      (.cons other (.cons source (.cons seed (.cons recursion .nil))))).mp hOther

noncomputable def functionGraph (symbol : Nonlogical.BasicSetTheory.FunctionSymbol) :
    Formula ℒ [] (setSort :: PureFunctionDefinitions.parameterSorts symbol) :=
  match symbol with
  | .omegaRecursiveSequence => omegaGraph
  | symbol => filterFunction symbol

noncomputable def functionCovered : Nonlogical.BasicSetTheory.FunctionSymbol → Bool
  | .omegaRecursiveSequence => true
  | symbol => filterCovered symbol

noncomputable def interpretation : Interpretation S ℒ where
  sort := fun _ => setSort
  function := functionGraph
  relation := PureNaturalRelations.interpretation.relation

theorem functional {ℳ : Structure.{0,0,0,x} ℒ} (hℳ : Theory.Models ℳ theory) :
    Functional interpretation ℳ := by
  refine update_m SyntaxEncode.function_roundtrip [.omegaRecursiveSequence]
    (filter_functional hℳ) ?_ ?_
  · rfl
  · intro args
    cases args with | cons source tail =>
    cases tail with | cons seed tail =>
    cases tail with | cons recursion tail =>
    cases tail
    balance [omega_functional]

noncomputable def expansion {ℳ : Structure.{0,0,0,x} ℒ} (hℳ : Theory.Models ℳ theory) : Expansion interpretation ℳ :=
  _root_.YesMetaZFC.Automation.RelationalTranslation.expansion (functional hℳ)

theorem realizes {ℳ : Structure.{0,0,0,x} ℒ} (hℳ : Theory.Models ℳ theory) : Realizes (expansion hℳ) :=
  expansion_realizes (functional hℳ)

theorem transfer_from_collection {ℳ : Structure.{0,0,0,x} ℒ} (hℳ : Theory.Models ℳ theory)
    {parameters : SortContext S} (spec : Formula S [] parameters)
    (hTranslate : openFormula interpretation spec = openFormula PureCollectionStage.interpretation spec)
    (args : Values (expansion hℳ).model.Carrier parameters) :
    spec.satisfies (templateEnv args : Env (PureCollectionStage.expansion hℳ).model [] parameters) ↔
      spec.satisfies (templateEnv args : Env (expansion hℳ).model [] parameters) := by
  balance [transfer_regraph, PureCollectionStage.realizes hℳ, realizes hℳ]

theorem filter_graph_equation {symbol : Nonlogical.BasicSetTheory.FunctionSymbol}
    (primitive : PureSequenceFilters.Primitive symbol) :
    interpretation.function symbol = PureSequenceFilters.graph primitive := by
  cases primitive <;> rfl

theorem filter_translation {symbol : Nonlogical.BasicSetTheory.FunctionSymbol}
    (primitive : PureSequenceFilters.Primitive symbol) :
    openFormula interpretation (PureSequenceFilters.specification primitive) =
      openFormula PureCollectionStage.interpretation (PureSequenceFilters.specification primitive) := by
  cases primitive <;> rfl

theorem filter_specification {ℳ : Structure.{0,0,0,x} ℒ} (hℳ : Theory.Models ℳ theory)
    {symbol : Nonlogical.BasicSetTheory.FunctionSymbol} (primitive : PureSequenceFilters.Primitive symbol)
    (args : Values (expansion hℳ).model.Carrier (S.funcDomain symbol)) (output : Carrier ℳ) :
    FunctionSpecification (expansion hℳ) symbol ((PureSequenceFilters.specification primitive)) args output := by
  apply ((realizes hℳ).function symbol args output).symm.trans
  rw [filter_graph_equation primitive]
  exact (PureSequenceFilters.graph_correct hℳ primitive args output).trans
    (transfer_from_collection hℳ _ (filter_translation primitive) (.cons output args))

/-- 最后加入的 ω 算子逐参数满足原并集规格。 -/
theorem omega_specification {ℳ : Structure.{0,0,0,x} ℒ} (hℳ : Theory.Models ℳ theory)
    (source seed recursion output : Carrier ℳ) :
    FunctionSpecification (expansion hℳ) .omegaRecursiveSequence (omegaSpec) (.cons source (.cons seed (.cons recursion .nil))) output := by
  apply ((realizes hℳ).function .omegaRecursiveSequence (.cons source (.cons seed (.cons recursion .nil))) output).symm.trans
  have hTranslation : openFormula interpretation omegaSpec = omegaGraph := rfl
  have h := openFormula_correct (expansion hℳ) (realizes hℳ) omegaSpec
    (.cons output (.cons source (.cons seed (.cons recursion .nil))))
  rw [hTranslation] at h
  exact h

theorem inherited_round_one {symbol : Nonlogical.BasicSetTheory.RelationSymbol}
    (primitive : PureRoundOneRelations.Primitive symbol) :
    interpretation.relation symbol = openFormula interpretation (PureRoundOneRelations.condition primitive) := by
  cases primitive <;> rfl

theorem round_one_definition_correct {ℳ : Structure.{0,0,0,x} ℒ} (hℳ : Theory.Models ℳ theory)
    {symbol : Nonlogical.BasicSetTheory.RelationSymbol} (primitive : PureRoundOneRelations.Primitive symbol)
    (args : Values (expansion hℳ).model.Carrier (S.relDomain symbol)) :
    (expansion hℳ).relation symbol args ↔ (PureRoundOneRelations.condition primitive).satisfies (templateEnv args) := by
  balance [realizes_definition, expansion, realizes, inherited_round_one]

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureSequenceStage
