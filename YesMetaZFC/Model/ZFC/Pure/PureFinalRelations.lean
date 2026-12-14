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

theoremₛ is_equivalence_relation (hℳ : Theory.Models ℳ theory) :
    is_equivalence_relation_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun a =>
    PureRoundOneRelations.definition_correct hℳ .isEquivalenceRelation (.cons a .nil)

theoremₛ is_injective (hℳ) :
    is_injective_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun c b a =>
    PureRoundOneRelations.definition_correct hℳ .isInjective (.cons a (.cons b (.cons c .nil)))

theoremₛ is_surjective (hℳ) :
    is_surjective_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun c b a =>
    PureRoundOneRelations.definition_correct hℳ .isSurjective (.cons a (.cons b (.cons c .nil)))

theoremₛ is_bijection (hℳ) :
    is_bijection_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun c b a =>
    PureRoundOneRelations.definition_correct hℳ .isBijection (.cons a (.cons b (.cons c .nil)))

theoremₛ is_transitive_set (hℳ) :
    is_transitive_set_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun a =>
    PureRoundOneRelations.definition_correct hℳ .isTransitiveSet (.cons a .nil)

theoremₛ is_linear_order (hℳ) :
    is_linear_order_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun b a =>
    PureRoundOneRelations.definition_correct hℳ .isLinearOrder (.cons a (.cons b .nil))

theoremₛ is_order_isomorphism (hℳ) :
    is_order_isomorphism_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun e d c b a =>
    PureRoundOneRelations.definition_correct hℳ .isOrderIsomorphism (.cons a (.cons b (.cons c (.cons d (.cons e .nil)))))

theoremₛ is_order_isomorphic (hℳ) :
    is_order_isomorphic_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun d c b a =>
    PureRoundOneRelations.definition_correct hℳ .isOrderIsomorphic (.cons a (.cons b (.cons c (.cons d .nil))))

theoremₛ is_order_embedding (hℳ) :
    is_order_embedding_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun e d c b a =>
    PureRoundOneRelations.definition_correct hℳ .isOrderEmbedding (.cons a (.cons b (.cons c (.cons d (.cons e .nil)))))

theoremₛ is_order_embeddable (hℳ) :
    is_order_embeddable_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun d c b a =>
    PureRoundOneRelations.definition_correct hℳ .isOrderEmbeddable (.cons a (.cons b (.cons c (.cons d .nil))))

theoremₛ is_natural_discrete_linear_order (hℳ) :
    is_natural_discrete_linear_order_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun b a =>
    PureRoundOneRelations.definition_correct hℳ .isNaturalDiscreteLinearOrder (.cons a (.cons b .nil))

theoremₛ well_order (hℳ) :
    well_order_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun b a =>
    PureRoundOneRelations.definition_correct hℳ .isWellOrder (.cons a (.cons b .nil))

theoremₛ is_finite (hℳ) :
    is_finite_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun a =>
    PureRoundOneRelations.definition_correct hℳ .isFinite (.cons a .nil)

theoremₛ is_equinumerous (hℳ) :
    is_equinumerous_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun b a =>
    PureRoundOneRelations.definition_correct hℳ .isEquinumerous (.cons a (.cons b .nil))

theoremₛ cardinality_leq (hℳ) :
    cardinality_leq_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun b a =>
    PureRoundOneRelations.definition_correct hℳ .cardinalityLeq (.cons a (.cons b .nil))

theoremₛ cardinality_strict_less (hℳ) :
    cardinality_strict_less_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun b a =>
    PureRoundOneRelations.definition_correct hℳ .cardinalityStrictLess (.cons a (.cons b .nil))

theoremₛ is_dedekind_finite (hℳ) :
    is_dedekind_finite_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun a =>
    PureRoundOneRelations.definition_correct hℳ .isDedekindFinite (.cons a .nil)

theoremₛ is_inductive_set (hℳ) :
    is_inductive_set_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) _ rfl fun a =>
    PureRoundOneRelations.definition_correct hℳ .isInductiveSet (.cons a .nil)

theoremₛ unbounded_subset (hℳ) :
    unbounded_subset_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) (unbounded_subset_definition_instance
    (.fvar (.there (.there .here)) : SetOpenTerm [SetSort.set, SetSort.set, SetSort.set]) (.fvar (.there .here)) (.fvar .here)) rfl fun c b a =>
    PureRoundOneRelations.definition_correct hℳ .isUnboundedSubset (.cons a (.cons b (.cons c .nil)))

theoremₛ bounded_subset (hℳ) :
    bounded_subset_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRoundOneRelations hℳ) (bounded_subset_definition_instance
    (.fvar (.there (.there .here)) : SetOpenTerm [SetSort.set, SetSort.set, SetSort.set]) (.fvar (.there .here)) (.fvar .here)) rfl fun c b a =>
    PureRoundOneRelations.definition_correct hℳ .isBoundedSubset (.cons a (.cons b (.cons c .nil)))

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
