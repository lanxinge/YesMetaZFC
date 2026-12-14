import YesMetaZFC.Model.ZFC.Pure.PureFinalArithmetic
import YesMetaZFC.Model.ZFC.Pure.PureRoundTwoStage

/-! # 第二轮集合构造的原定义闭句

逐一保留原 guard，并以已有任意输出规格关闭自由参数。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureFinalConstructions
open PureModel Nonlogical.BasicSetTheory FormalSystem PureFinalTransfer
open _root_.YesMetaZFC.Automation.RelationalTranslation
open _root_.YesMetaZFC.Automation.ModelClosure
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 400000
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature Expansion.model
universe x
noncomputable abbrev S := Nonlogical.BasicSetTheory.signature
noncomputable abbrev s := SetSort.set
variable {ℳ : Structure.{0,0,0,x} ℒ}

theoremₛ finite_subset_collection (hℳ : Theory.Models ℳ theory) :
    finite_subset_collection_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold finite_subset_collection_definition_axiom
  refine close_m (fromCollectionStage hℳ) _ rfl fun b a =>
    PureCollectionStage.bounded_specification hℳ .finiteSubsetCollection (.cons a .nil) b

theoremₛ power_set_bijection (hℳ) :
    power_set_bijection_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold power_set_bijection_definition_axiom
  refine close_m (fromCollectionStage hℳ) _ rfl fun b a _ =>
    PureCollectionStage.bounded_specification hℳ .powerSetBijection (.cons a .nil) b

theoremₛ index_order (hℳ) :
    index_order_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold index_order_definition_axiom
  refine close_m (fromCollectionStage hℳ) _ rfl fun e d c b a _ =>
    PureCollectionStage.bounded_specification hℳ .indexOrder (.cons a (.cons b (.cons c (.cons d .nil)))) e

theoremₛ finite_sequence_space (hℳ) :
    finite_sequence_space_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold finite_sequence_space_definition_axiom
  refine close_m (fromCollectionStage hℳ) _ rfl fun b a _ =>
    PureCollectionStage.finite_sequence_specification hℳ a b

theoremₛ nonempty_finite_sequence_space (hℳ) :
    nonempty_finite_sequence_space_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold nonempty_finite_sequence_space_definition_axiom
  refine close_m (fromSequenceStage hℳ) _ rfl fun b a _ =>
    PureSequenceStage.filter_specification hℳ .nonemptyFiniteSequenceSpace (.cons a .nil) b

theoremₛ recursive_sequence_space (hℳ) :
    recursive_sequence_space_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold recursive_sequence_space_definition_axiom
  refine close_m (fromSequenceStage hℳ) _ rfl fun d c b a _ =>
    PureSequenceStage.filter_specification hℳ .recursiveSequenceSpace (.cons a (.cons b (.cons c .nil))) d

theoremₛ omega_recursive_sequence (hℳ) :
    omega_recursive_sequence_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold omega_recursive_sequence_definition_axiom
  refine close_m (fromSequenceStage hℳ) _ rfl fun d c b a _ =>
    PureSequenceStage.omega_specification hℳ a b c d

theoremₛ transitive_closure (hℳ) :
    transitive_closure_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold transitive_closure_definition_axiom
  refine close_m (fromSetStage hℳ) _ rfl fun b a =>
    PureSetStage.closure_specification hℳ a b

theoremₛ natural_order_type (hℳ) :
    natural_order_type_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold natural_order_type_definition_axiom
  refine close_m (fromConcatenationStage hℳ) _ rfl fun y x r h =>
    PureConcatenationStage.order_type_specification hℳ (relation := r) (carrier := x) h y

theoremₛ natural_subset_type (hℳ) :
    natural_subset_type_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold natural_subset_type_definition_axiom
  refine close_m (fromConcatenationStage hℳ) _ rfl fun y x h => ?_
  have hSub := ((PureConcatenationStage.realizes hℳ).relation .subset
    (.cons x (.cons ((PureConcatenationStage.expansion hℳ).function .omega .nil) .nil))).mpr h
  have hx := (PureRelationDefinitions.subset_correct x _).mp hSub
  rw [PureConcatenationStage.omega_eq] at hx
  exact PureConcatenationStage.subset_type_specification hℳ hx y

theoremₛ finite_sequence_concatenation (hℳ) :
    finite_sequence_concatenation_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold finite_sequence_concatenation_definition_axiom
  refine close_m (fromConcatenationStage hℳ) _ rfl fun z y x h => ?_
  have he : PureSequenceConcatenation.guard.satisfies
      (templateEnv (.cons z (.cons x (.cons y .nil))) : Env (PureConcatenationStage.expansion hℳ).model [] [s,s,s]) := h
  exact PureConcatenationStage.concatenation_specification hℳ
    ((PureConcatenationStage.finite_correct hℳ _ _).mp he.1)
    ((PureConcatenationStage.finite_correct hℳ _ _).mp he.2) z

theoremₛ finite_sequence_flatten (hℳ) :
    finite_sequence_flatten_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold finite_sequence_flatten_definition_axiom
  refine close_m (fromRoundTwoStage hℳ) _ rfl fun b a =>
    PureRoundTwoStage.flatten_definition hℳ a b

theoremₛ minimum_difference (hℳ) :
    minimum_difference_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold minimum_difference_definition_axiom
  refine close_m (fromDifferenceStage hℳ) _ rfl fun f e d c b a =>
    PureDifferenceStage.definition_instance_correct hℳ
      (templateEnv (.cons f (.cons e (.cons d (.cons c (.cons b (.cons a .nil))))))) _ _ _ _ _ _

theoremₛ natural_addition (hℳ) :
    natural_addition_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold natural_addition_definition_axiom
  refine close_m (fromArithmeticStage hℳ) _ rfl fun output right left => ?_
  rintro ⟨hLeft, hRight⟩
  change membership ℳ left ((PureArithmeticStage.expansion hℳ).function .omega .nil) at hLeft
  change membership ℳ right ((PureArithmeticStage.expansion hℳ).function .omega .nil) at hRight
  rw [PureArithmeticStage.omega_eq] at hLeft hRight
  exact PureArithmeticSpecifications.specification_correct hℳ .addition hLeft hRight output

theoremₛ natural_multiplication (hℳ) :
    natural_multiplication_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold natural_multiplication_definition_axiom
  refine close_m (fromArithmeticStage hℳ) _ rfl fun output right left => ?_
  rintro ⟨hLeft, hRight⟩
  change membership ℳ left ((PureArithmeticStage.expansion hℳ).function .omega .nil) at hLeft
  change membership ℳ right ((PureArithmeticStage.expansion hℳ).function .omega .nil) at hRight
  rw [PureArithmeticStage.omega_eq] at hLeft hRight
  exact PureArithmeticSpecifications.specification_correct hℳ .multiplication hLeft hRight output

theoremₛ natural_exponentiation (hℳ) :
    natural_exponentiation_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold natural_exponentiation_definition_axiom
  refine close_m (fromArithmeticStage hℳ) _ rfl fun output right left => ?_
  rintro ⟨hLeft, hRight⟩
  change membership ℳ left ((PureArithmeticStage.expansion hℳ).function .omega .nil) at hLeft
  change membership ℳ right ((PureArithmeticStage.expansion hℳ).function .omega .nil) at hRight
  rw [PureArithmeticStage.omega_eq] at hLeft hRight
  exact PureArithmeticSpecifications.specification_correct hℳ .exponentiation hLeft hRight output

theoremₛ natural_difference (hℳ) :
    natural_difference_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold natural_difference_definition_axiom
  refine close_m (fromNaturalDifferenceStage hℳ) _ rfl fun output right left => ?_
  rintro ⟨hLeft, hRight⟩
  change membership ℳ left ((PureNaturalDifferenceStage.expansion hℳ).function .omega .nil) at hLeft
  change membership ℳ right ((PureNaturalDifferenceStage.expansion hℳ).function .omega .nil) at hRight
  have hw := ((fromNaturalDifferenceStage hℳ).value .omega rfl .nil).symm.trans (PureFinalArithmetic.omega_final hℳ)
  rw [hw] at hLeft hRight
  exact PureNaturalDifferenceStage.difference_specification hℳ hLeft hRight output

theoremₛ godel_pairing (hℳ) :
    godel_pairing_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  unfold godel_pairing_definition_axiom
  refine close_m (fromSetStage hℳ) _ rfl fun output right left => ?_
  rintro ⟨hLeft, hRight⟩
  change membership ℳ left ((PureSetStage.expansion hℳ).function .omega .nil) at hLeft
  change membership ℳ right ((PureSetStage.expansion hℳ).function .omega .nil) at hRight
  rw [PureSetStage.omega_eq] at hLeft hRight
  exact PureSetStage.godel_specification hℳ hLeft hRight output

theoremₛ finite_hierarchy (hℳ) :
    finite_hierarchy_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply ((fromSetStage hℳ).closed _ rfl).mp
  exact PureSetStage.hierarchy_specification hℳ

theoremₛ finite_universe (hℳ) :
    finite_universe_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply ((fromFiniteUniverseStage hℳ).closed _ rfl).mp
  exact (PureFiniteUniverseStage.universe_specification hℳ _).mp rfl

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureFinalConstructions
