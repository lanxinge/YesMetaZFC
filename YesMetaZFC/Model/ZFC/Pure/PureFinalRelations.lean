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

theorem is_equivalence_relation (hℳ : Theory.Models ℳ theory) :
    is_equivalence_relation_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun a =>
    PureRoundOneRelations.definition_correct hℳ .isEquivalenceRelation (.cons a .nil)

theorem is_injective (hℳ : Theory.Models ℳ theory) :
    is_injective_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun c b a =>
    PureRoundOneRelations.definition_correct hℳ .isInjective (.cons a (.cons b (.cons c .nil)))

theorem is_surjective (hℳ : Theory.Models ℳ theory) :
    is_surjective_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun c b a =>
    PureRoundOneRelations.definition_correct hℳ .isSurjective (.cons a (.cons b (.cons c .nil)))

theorem is_bijection (hℳ : Theory.Models ℳ theory) :
    is_bijection_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun c b a =>
    PureRoundOneRelations.definition_correct hℳ .isBijection (.cons a (.cons b (.cons c .nil)))

theorem is_transitive_set (hℳ : Theory.Models ℳ theory) :
    is_transitive_set_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun a =>
    PureRoundOneRelations.definition_correct hℳ .isTransitiveSet (.cons a .nil)

theorem is_linear_order (hℳ : Theory.Models ℳ theory) :
    is_linear_order_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun b a =>
    PureRoundOneRelations.definition_correct hℳ .isLinearOrder (.cons a (.cons b .nil))

theorem is_order_isomorphism (hℳ : Theory.Models ℳ theory) :
    is_order_isomorphism_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun e d c b a =>
    PureRoundOneRelations.definition_correct hℳ .isOrderIsomorphism (.cons a (.cons b (.cons c (.cons d (.cons e .nil)))))

theorem is_order_isomorphic (hℳ : Theory.Models ℳ theory) :
    is_order_isomorphic_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun d c b a =>
    PureRoundOneRelations.definition_correct hℳ .isOrderIsomorphic (.cons a (.cons b (.cons c (.cons d .nil))))

theorem is_order_embedding (hℳ : Theory.Models ℳ theory) :
    is_order_embedding_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun e d c b a =>
    PureRoundOneRelations.definition_correct hℳ .isOrderEmbedding (.cons a (.cons b (.cons c (.cons d (.cons e .nil)))))

theorem is_order_embeddable (hℳ : Theory.Models ℳ theory) :
    is_order_embeddable_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun d c b a =>
    PureRoundOneRelations.definition_correct hℳ .isOrderEmbeddable (.cons a (.cons b (.cons c (.cons d .nil))))

theorem is_natural_discrete_linear_order (hℳ : Theory.Models ℳ theory) :
    is_natural_discrete_linear_order_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun b a =>
    PureRoundOneRelations.definition_correct hℳ .isNaturalDiscreteLinearOrder (.cons a (.cons b .nil))

theorem well_order (hℳ : Theory.Models ℳ theory) :
    well_order_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun b a =>
    PureRoundOneRelations.definition_correct hℳ .isWellOrder (.cons a (.cons b .nil))

theorem is_finite (hℳ : Theory.Models ℳ theory) :
    is_finite_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun a =>
    PureRoundOneRelations.definition_correct hℳ .isFinite (.cons a .nil)

theorem is_equinumerous (hℳ : Theory.Models ℳ theory) :
    is_equinumerous_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun b a =>
    PureRoundOneRelations.definition_correct hℳ .isEquinumerous (.cons a (.cons b .nil))

theorem cardinality_leq (hℳ : Theory.Models ℳ theory) :
    cardinality_leq_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun b a =>
    PureRoundOneRelations.definition_correct hℳ .cardinalityLeq (.cons a (.cons b .nil))

theorem cardinality_strict_less (hℳ : Theory.Models ℳ theory) :
    cardinality_strict_less_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun b a =>
    PureRoundOneRelations.definition_correct hℳ .cardinalityStrictLess (.cons a (.cons b .nil))

theorem is_dedekind_finite (hℳ : Theory.Models ℳ theory) :
    is_dedekind_finite_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun a =>
    PureRoundOneRelations.definition_correct hℳ .isDedekindFinite (.cons a .nil)

theorem is_inductive_set (hℳ : Theory.Models ℳ theory) :
    is_inductive_set_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun a =>
    PureRoundOneRelations.definition_correct hℳ .isInductiveSet (.cons a .nil)

theorem unbounded_subset (hℳ : Theory.Models ℳ theory) :
    unbounded_subset_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) (unbounded_subset_definition_instance
    (.fvar (.there (.there .here)) : SetOpenTerm [SetSort.set, SetSort.set, SetSort.set]) (.fvar (.there .here)) (.fvar .here)) rfl fun c b a =>
    PureRoundOneRelations.definition_correct hℳ .isUnboundedSubset (.cons a (.cons b (.cons c .nil)))

theorem bounded_subset (hℳ : Theory.Models ℳ theory) :
    bounded_subset_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) (bounded_subset_definition_instance
    (.fvar (.there (.there .here)) : SetOpenTerm [SetSort.set, SetSort.set, SetSort.set]) (.fvar (.there .here)) (.fvar .here)) rfl fun c b a =>
    PureRoundOneRelations.definition_correct hℳ .isBoundedSubset (.cons a (.cons b (.cons c .nil)))

theorem is_infinite (hℳ : Theory.Models ℳ theory) :
    is_infinite_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromNaturalRelations hℳ) _ rfl fun a =>
    PureNaturalRelations.definition_correct hℳ .isInfinite (.cons a .nil)

theorem is_countable (hℳ : Theory.Models ℳ theory) :
    is_countable_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromNaturalRelations hℳ) _ rfl fun a =>
    PureNaturalRelations.definition_correct hℳ .isCountable (.cons a .nil)

theorem is_uncountable (hℳ : Theory.Models ℳ theory) :
    is_uncountable_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromNaturalRelations hℳ) _ rfl fun a =>
    PureNaturalRelations.definition_correct hℳ .isUncountable (.cons a .nil)

theorem is_countably_infinite (hℳ : Theory.Models ℳ theory) :
    is_countably_infinite_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromNaturalRelations hℳ) _ rfl fun a =>
    PureNaturalRelations.definition_correct hℳ .isCountablyInfinite (.cons a .nil)

theorem omega_pair_less (hℳ : Theory.Models ℳ theory) :
    omega_pair_less_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromNaturalRelations hℳ) _ rfl fun b a =>
    PureNaturalRelations.definition_correct hℳ .omegaPairLess (.cons a (.cons b .nil))

theorem hereditarily_finite (hℳ : Theory.Models ℳ theory) :
    hereditarily_finite_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply ((fromFiniteUniverseStage hℳ).closed _ rfl).mp
  apply close_of_values
  intro args
  exact PureFiniteUniverseStage.hereditary_instance hℳ (templateEnv args) (.fvar .here)

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureFinalRelations
