import YesMetaZFC.Model.Interpretation.ModelClosure
import YesMetaZFC.Model.ZFC.Pure.PureFinalTransfer

/-! # 最终扩张中的非递归关系定义闭句

消费原阶段的逐参数关系方程，以原参数顺序闭合，再经覆盖定理传到最终扩张。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureFinalRelations
open PureModel Nonlogical.BasicSetTheory PureFinalTransfer
open _root_.YesMetaZFC.Automation.RelationalTranslation
open _root_.YesMetaZFC.Automation.ModelClosure
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 400000
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature Expansion.model
universe x
noncomputable abbrev S := Nonlogical.BasicSetTheory.signature
variable {ℳ : Structure.{0,0,0,x} ℒ}

/-- 在首轮模型内只比较原始关系的参数，再沿覆盖链关闭定义。 -/
private theoremₛ close_rel_l (hℳ : Theory.Models ℳ theory) {r : RelationSymbol}
    (p : PureRoundOneRelations.Primitive r) {Γ : SetContext} {a : Arguments S [] Γ (S.relDomain r)}
    {ψ : SetOpenFormula Γ}
    (e : (PureRoundOneRelations.condition p).substituteFree (argumentsSubstitution a) = ψ)
    (hr : PureRoundOneRelations.relationCovered r = true) :
    (Metatheory.Formula.forall_close (.iff (.rel r a) ψ)).satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply close_of_values
  intro v
  change _ ↔ Formula.satisfies _ ψ
  subst ψ
  rw [Formula.satisfies_substituteFree, pullback_free_arguments]
  have c := fromRoundOneRelations hℳ
  let x := a.eval (templateEnv v : Env (E hℳ).model [] Γ)
  exact (relation_regraph _ _ _ _ (atRoundOneRelations hℳ).valid _ (atCompletedStage hℳ).valid r
    (c.extension.relation r hr).2 x).trans ((PureRoundOneRelations.definition_correct hℳ p x).trans
      (c.transfer _ (PureRoundOneRelations.dependencies_covered p) x))

theoremₛ is_equivalence_relation (hℳ : Theory.Models ℳ theory) :
    is_equivalence_relation_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isEquivalenceRelation rfl rfl

theoremₛ is_injective (hℳ) :
    is_injective_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isInjective rfl rfl

theoremₛ is_surjective (hℳ) :
    is_surjective_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isSurjective rfl rfl

theoremₛ is_bijection (hℳ) :
    is_bijection_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isBijection rfl rfl

theoremₛ is_transitive_set (hℳ) :
    is_transitive_set_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isTransitiveSet rfl rfl

theoremₛ is_linear_order (hℳ) :
    is_linear_order_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isLinearOrder rfl rfl

theoremₛ is_order_isomorphism (hℳ) :
    is_order_isomorphism_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isOrderIsomorphism rfl rfl

theoremₛ is_order_isomorphic (hℳ) :
    is_order_isomorphic_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isOrderIsomorphic rfl rfl

theoremₛ is_order_embedding (hℳ) :
    is_order_embedding_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isOrderEmbedding rfl rfl

theoremₛ is_order_embeddable (hℳ) :
    is_order_embeddable_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isOrderEmbeddable rfl rfl

theoremₛ is_natural_discrete_linear_order (hℳ) :
    is_natural_discrete_linear_order_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isNaturalDiscreteLinearOrder rfl rfl

theoremₛ well_order (hℳ) :
    well_order_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isWellOrder rfl rfl

theoremₛ is_finite (hℳ) :
    is_finite_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := close_rel_l hℳ .isFinite rfl rfl

theoremₛ is_equinumerous (hℳ) :
    is_equinumerous_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isEquinumerous rfl rfl

theoremₛ cardinality_leq (hℳ) :
    cardinality_leq_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .cardinalityLeq rfl rfl

theoremₛ cardinality_strict_less (hℳ) :
    cardinality_strict_less_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .cardinalityStrictLess rfl rfl

theoremₛ is_dedekind_finite (hℳ) :
    is_dedekind_finite_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isDedekindFinite rfl rfl

theoremₛ is_inductive_set (hℳ) :
    is_inductive_set_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isInductiveSet rfl rfl

theoremₛ unbounded_subset (hℳ) :
    unbounded_subset_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isUnboundedSubset (Γ := [.set, .set, .set])
    (a := .cons vₘ[.there (.there .here)] (.cons vₘ[.there .here] (.cons vₘ[.here] .nil))) rfl rfl

theoremₛ bounded_subset (hℳ) :
    bounded_subset_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  close_rel_l hℳ .isBoundedSubset (Γ := [.set, .set, .set])
    (a := .cons vₘ[.there (.there .here)] (.cons vₘ[.there .here] (.cons vₘ[.here] .nil))) rfl rfl

theoremₛ is_infinite (hℳ) :
    is_infinite_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromNaturalRelations hℳ) _ rfl fun a =>
    PureNaturalRelations.definition_correct hℳ .isInfinite (.cons a .nil)

theoremₛ is_countable (hℳ) :
    is_countable_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromNaturalRelations hℳ) _ rfl fun a =>
    PureNaturalRelations.definition_correct hℳ .isCountable (.cons a .nil)

theoremₛ is_uncountable (hℳ) :
    is_uncountable_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromNaturalRelations hℳ) _ rfl fun a =>
    PureNaturalRelations.definition_correct hℳ .isUncountable (.cons a .nil)

theoremₛ is_countably_infinite (hℳ) :
    is_countably_infinite_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromNaturalRelations hℳ) _ rfl fun a =>
    PureNaturalRelations.definition_correct hℳ .isCountablyInfinite (.cons a .nil)

theoremₛ omega_pair_less (hℳ) :
    omega_pair_less_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromNaturalRelations hℳ) _ rfl fun b a =>
    PureNaturalRelations.definition_correct hℳ .omegaPairLess (.cons a (.cons b .nil))

theoremₛ hereditarily_finite (hℳ) :
    hereditarily_finite_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply ((fromFiniteUniverseStage hℳ).closed _ rfl).mp
  apply close_of_values
  intro args
  exact PureFiniteUniverseStage.hereditary_instance hℳ (templateEnv args) (.fvar .here)

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureFinalRelations
