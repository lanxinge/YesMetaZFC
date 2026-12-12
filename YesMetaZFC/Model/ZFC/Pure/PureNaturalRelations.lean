import YesMetaZFC.Model.Interpretation.DefinitionChain
import YesMetaZFC.Model.ZFC.Pure.PureStageTwoBase
import YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory.NaturalArithmetic

/-! # 第二轮自然数与可数性关系的原定义消去

原定义逐项翻译，特别保留可数性的满射条件及其对空集的既有约定。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureNaturalRelations
open PureModel
open _root_.YesMetaZFC.Automation.RelationalTranslation
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature
universe x

inductive Primitive : Nonlogical.BasicSetTheory.RelationSymbol → Type where
  | isNaturalNumber : Primitive .isNaturalNumber
  | isInfinite : Primitive .isInfinite
  | isCountable : Primitive .isCountable
  | isUncountable : Primitive .isUncountable
  | isCountablyInfinite : Primitive .isCountablyInfinite
  | omegaPairLess : Primitive .omegaPairLess

noncomputable def condition {symbol : Nonlogical.BasicSetTheory.RelationSymbol} (primitive : Primitive symbol) :
    Formula Nonlogical.BasicSetTheory.signature [] (Nonlogical.BasicSetTheory.signature.relDomain symbol) :=
  match primitive with
  | .isNaturalNumber => Nonlogical.BasicSetTheory.is_natural_number_condition (.fvar .here)
  | .isInfinite => Nonlogical.BasicSetTheory.is_infinite_condition (.fvar .here)
  | .isCountable => Nonlogical.BasicSetTheory.is_countable_condition (.fvar .here)
  | .isUncountable => Nonlogical.BasicSetTheory.is_uncountable_condition (.fvar .here)
  | .isCountablyInfinite => Nonlogical.BasicSetTheory.is_countably_infinite_condition (.fvar .here)
  | .omegaPairLess => Nonlogical.BasicSetTheory.omega_pair_less_condition (.fvar .here) (.fvar (.there .here))

/-- 同层正文互不引用。最终图方程逐个核对各层的依赖顺序。 -/
private noncomputable def definitions : List (RelBlock Nonlogical.BasicSetTheory.signature) :=
  [ (fun r => match r with
      | .isNaturalNumber => some (condition .isNaturalNumber)
      | .isInfinite => some (condition .isInfinite)
      | .isCountable => some (condition .isCountable)
      | .isUncountable => some (condition .isUncountable)
      | .isCountablyInfinite => some (condition .isCountablyInfinite)
      | .omegaPairLess => some (condition .omegaPairLess)
      | _ => none) ]

noncomputable def relationCovered : Nonlogical.BasicSetTheory.RelationSymbol → Bool :=
  RelBlock.cover (σ := Nonlogical.BasicSetTheory.signature) PureRoundOneRelations.relationCovered definitions

theorem dependencies_covered {symbol : Nonlogical.BasicSetTheory.RelationSymbol} (primitive : Primitive symbol) :
    formulaCovered PureStageTwoBase.functionCovered relationCovered (condition primitive) = true := by
  cases primitive <;> rfl

noncomputable def interpretation : Interpretation Nonlogical.BasicSetTheory.signature ℒ :=
  RelBlock.compile PureStageTwoBase.interpretation definitions

noncomputable def graph {symbol : Nonlogical.BasicSetTheory.RelationSymbol} (_ : Primitive symbol) :
    Formula ℒ [] ((Nonlogical.BasicSetTheory.signature.relDomain symbol).map (fun _ => setSort)) :=
  interpretation.relation symbol

theorem graph_equation {symbol : Nonlogical.BasicSetTheory.RelationSymbol} (primitive : Primitive symbol) :
    interpretation.relation symbol = openFormula interpretation (condition primitive) := by
  cases primitive <;> rfl

/-- 新阶段仍逐项满足第一轮关系的原定义正文。 -/
theorem inherited_graph_equation {symbol : Nonlogical.BasicSetTheory.RelationSymbol}
    (primitive : PureRoundOneRelations.Primitive symbol) :
    interpretation.relation symbol = openFormula interpretation (PureRoundOneRelations.condition primitive) := by
  cases primitive <;> rfl

theorem functional {ℳ : Structure.{0, 0, 0, x} ℒ} (hℳ : Theory.Models ℳ theory) :
    Functional interpretation ℳ := by
  exact PureStageTwoBase.functional hℳ

theorem definition_correct {ℳ : Structure.{0, 0, 0, x} ℒ} (hℳ : Theory.Models ℳ theory)
    {symbol : Nonlogical.BasicSetTheory.RelationSymbol} (primitive : Primitive symbol)
    (args : Values (expansion (functional hℳ)).model.Carrier (Nonlogical.BasicSetTheory.signature.relDomain symbol)) :
    (expansion (functional hℳ)).relation symbol args ↔ (condition primitive).satisfies (templateEnv args) := by
  balance [realizes_definition, expansion, expansion_realizes, condition, graph_equation]

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureNaturalRelations
