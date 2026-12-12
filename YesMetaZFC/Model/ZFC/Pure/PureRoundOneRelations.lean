import YesMetaZFC.Model.Interpretation.DefinitionChain
import YesMetaZFC.Model.ZFC.Pure.PureStageBase
import YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory.NaturalSetTheory

/-! # 第一轮二十个关系符号的实际纯定义

按原定义的依赖顺序编译，不用名称近似替换数学条件。最终图方程逐项由内核确认，
再由通用翻译正确性在实际阶段模型中证明原定义对任意对象参数成立。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureRoundOneRelations
open PureModel
open _root_.YesMetaZFC.Automation.RelationalTranslation
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature
universe x

inductive Primitive : Nonlogical.BasicSetTheory.RelationSymbol → Type where
  | isEquivalenceRelation : Primitive .isEquivalenceRelation
  | isInjective : Primitive .isInjective
  | isSurjective : Primitive .isSurjective
  | isBijection : Primitive .isBijection
  | isTransitiveSet : Primitive .isTransitiveSet
  | isLinearOrder : Primitive .isLinearOrder
  | isOrderIsomorphism : Primitive .isOrderIsomorphism
  | isOrderIsomorphic : Primitive .isOrderIsomorphic
  | isOrderEmbedding : Primitive .isOrderEmbedding
  | isOrderEmbeddable : Primitive .isOrderEmbeddable
  | isNaturalDiscreteLinearOrder : Primitive .isNaturalDiscreteLinearOrder
  | isWellOrder : Primitive .isWellOrder
  | isFinite : Primitive .isFinite
  | isEquinumerous : Primitive .isEquinumerous
  | cardinalityLeq : Primitive .cardinalityLeq
  | cardinalityStrictLess : Primitive .cardinalityStrictLess
  | isDedekindFinite : Primitive .isDedekindFinite
  | isInductiveSet : Primitive .isInductiveSet
  | isUnboundedSubset : Primitive .isUnboundedSubset
  | isBoundedSubset : Primitive .isBoundedSubset

noncomputable def condition {symbol : Nonlogical.BasicSetTheory.RelationSymbol} (primitive : Primitive symbol) :
    Formula Nonlogical.BasicSetTheory.signature [] (Nonlogical.BasicSetTheory.signature.relDomain symbol) :=
  match primitive with
  | .isEquivalenceRelation => Nonlogical.BasicSetTheory.is_equivalence_relation_condition (.fvar .here)
  | .isInjective => Nonlogical.BasicSetTheory.is_injective_condition (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))
  | .isSurjective => Nonlogical.BasicSetTheory.is_surjective_condition (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))
  | .isBijection => Nonlogical.BasicSetTheory.is_bijection_condition (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))
  | .isTransitiveSet => Nonlogical.BasicSetTheory.is_transitive_set_condition (.fvar .here)
  | .isLinearOrder => Nonlogical.BasicSetTheory.is_linear_order_condition (.fvar .here) (.fvar (.there .here))
  | .isOrderIsomorphism => Nonlogical.BasicSetTheory.is_order_isomorphism_condition (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here))) (.fvar (.there (.there (.there .here)))) (.fvar (.there (.there (.there (.there .here)))))
  | .isOrderIsomorphic => Nonlogical.BasicSetTheory.is_order_isomorphic_condition (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here))) (.fvar (.there (.there (.there .here))))
  | .isOrderEmbedding => Nonlogical.BasicSetTheory.is_order_embedding_condition (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here))) (.fvar (.there (.there (.there .here)))) (.fvar (.there (.there (.there (.there .here)))))
  | .isOrderEmbeddable => Nonlogical.BasicSetTheory.is_order_embeddable_condition (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here))) (.fvar (.there (.there (.there .here))))
  | .isNaturalDiscreteLinearOrder => Nonlogical.BasicSetTheory.is_natural_discrete_linear_order_condition (.fvar .here) (.fvar (.there .here))
  | .isWellOrder => Nonlogical.BasicSetTheory.well_order_condition (.fvar .here) (.fvar (.there .here))
  | .isFinite => Nonlogical.BasicSetTheory.is_finite_condition (.fvar .here)
  | .isEquinumerous => Nonlogical.BasicSetTheory.is_equinumerous_condition (.fvar .here) (.fvar (.there .here))
  | .cardinalityLeq => Nonlogical.BasicSetTheory.cardinality_leq_condition (.fvar .here) (.fvar (.there .here))
  | .cardinalityStrictLess => Nonlogical.BasicSetTheory.cardinality_strict_less_condition (.fvar .here) (.fvar (.there .here))
  | .isDedekindFinite => Nonlogical.BasicSetTheory.is_dedekind_finite_condition (.fvar .here)
  | .isInductiveSet => Nonlogical.BasicSetTheory.is_inductive_set_condition (.fvar .here)
  | .isUnboundedSubset => Nonlogical.BasicSetTheory.unbounded_subset_condition (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))
  | .isBoundedSubset => Nonlogical.BasicSetTheory.bounded_subset_condition (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))

/-- 同层正文互不引用。最终图方程逐个核对各层的依赖顺序。 -/
private noncomputable def definitions : List (RelBlock Nonlogical.BasicSetTheory.signature) :=
  [ (fun r => match r with
      | .isEquivalenceRelation => some (condition .isEquivalenceRelation)
      | .isInjective => some (condition .isInjective)
      | .isSurjective => some (condition .isSurjective)
      | .isTransitiveSet => some (condition .isTransitiveSet)
      | .isLinearOrder => some (condition .isLinearOrder)
      | .isInductiveSet => some (condition .isInductiveSet)
      | .isUnboundedSubset => some (condition .isUnboundedSubset)
      | .isBoundedSubset => some (condition .isBoundedSubset)
      | _ => none),
    (fun r => match r with
      | .isBijection => some (condition .isBijection)
      | .isOrderEmbedding => some (condition .isOrderEmbedding)
      | .isNaturalDiscreteLinearOrder => some (condition .isNaturalDiscreteLinearOrder)
      | .isWellOrder => some (condition .isWellOrder)
      | .cardinalityLeq => some (condition .cardinalityLeq)
      | .isDedekindFinite => some (condition .isDedekindFinite)
      | _ => none),
    (fun r => match r with
      | .isOrderIsomorphism => some (condition .isOrderIsomorphism)
      | .isOrderEmbeddable => some (condition .isOrderEmbeddable)
      | .isFinite => some (condition .isFinite)
      | .isEquinumerous => some (condition .isEquinumerous)
      | _ => none),
    (fun r => match r with
      | .isOrderIsomorphic => some (condition .isOrderIsomorphic)
      | .cardinalityStrictLess => some (condition .cardinalityStrictLess)
      | _ => none) ]

noncomputable def relationCovered : Nonlogical.BasicSetTheory.RelationSymbol → Bool :=
  RelBlock.cover (σ := Nonlogical.BasicSetTheory.signature) PureStageBase.relationCovered definitions

theorem dependencies_covered {symbol : Nonlogical.BasicSetTheory.RelationSymbol} (primitive : Primitive symbol) :
    formulaCovered PureStageBase.functionCovered relationCovered (condition primitive) = true := by
  cases primitive <;> rfl

noncomputable def interpretation : Interpretation Nonlogical.BasicSetTheory.signature ℒ :=
  RelBlock.compile PureStageBase.interpretation definitions

noncomputable def graph {symbol : Nonlogical.BasicSetTheory.RelationSymbol} (_ : Primitive symbol) :
    Formula ℒ [] ((Nonlogical.BasicSetTheory.signature.relDomain symbol).map (fun _ => setSort)) :=
  interpretation.relation symbol

/-- 后续步骤没有改变正文所用的前置定义，因此最终解释仍精确展开原正文。 -/
theorem graph_equation {symbol : Nonlogical.BasicSetTheory.RelationSymbol} (primitive : Primitive symbol) :
    interpretation.relation symbol = openFormula interpretation (condition primitive) := by
  cases primitive <;> rfl

theorem functional {ℳ : Structure.{0, 0, 0, x} ℒ} (hℳ : Theory.Models ℳ theory) :
    Functional interpretation ℳ := by
  exact PureStageBase.functional hℳ

theorem definition_correct {ℳ : Structure.{0, 0, 0, x} ℒ} (hℳ : Theory.Models ℳ theory)
    {symbol : Nonlogical.BasicSetTheory.RelationSymbol} (primitive : Primitive symbol)
    (args : Values (expansion (functional hℳ)).model.Carrier (Nonlogical.BasicSetTheory.signature.relDomain symbol)) :
    (expansion (functional hℳ)).relation symbol args ↔ (condition primitive).satisfies (templateEnv args) := by
  balance [realizes_definition, expansion, expansion_realizes, condition, graph_equation]

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureRoundOneRelations
