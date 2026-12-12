import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SupportFamily

/-! # 支撑理论的公理呈现、证书编解码与有限生成性

每个节点按原理论次序组合一次，同时得到证书与有限基。十一类无限项参数族各由一个闭模板生成。
各中间定义的目标类型仍是原理论，理论结构发生变化时 Lean 会重新检查这条连接。
-/
noncomputable section
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.SupportAxioms
open Nonlogical.BasicSetTheory SupportAssembly
set_option autoImplicit false

/-! ## 基础集合运算与有序对 -/

def extensionality : Ax extensionality_theory := Ax.singleton extensionality_axiom

def pairing : Ax pairing_theory := Ax.insert pairing_axiom extensionality

def pairing_operator : Ax pairing_operator_theory := Ax.insert pair_definition_axiom pairing

def union : Ax union_theory := Ax.insert union_axiom extensionality

def union_operator : Ax union_operator_theory := Ax.insert union_definition_axiom union

def binary_union_base : Ax binary_union_base_theory := Ax.union pairing_operator union_operator

def binary_union_operator : Ax binary_union_operator_theory :=
  Ax.insert binary_union_definition_axiom binary_union_base

def successor_base : Ax successor_base_theory := binary_union_operator

def successor_operator : Ax successor_operator_theory := Ax.insert successor_definition_axiom successor_base

def singleton_operator : Ax singleton_operator_theory :=
  Ax.insert singleton_definition_axiom pairing_operator

def ordered_pair_operator : Ax ordered_pair_operator_theory :=
  Ax.insert ordered_pair_definition_axiom singleton_operator

def relation_function : Ax relation_function_theory :=
  Ax.insert is_ordered_pair_definition_axiom ordered_pair_operator

def left_projection_operator : Ax left_projection_operator_theory :=
  Ax.insert left_projection_definition_axiom relation_function

def right_projection_operator : Ax right_projection_operator_theory :=
  Ax.insert right_projection_definition_axiom left_projection_operator

/-! ## 关系、映射与收集 -/

def relation_base : Ax relation_base_theory := Ax.union right_projection_operator union_operator

def relation_predicate : Ax relation_predicate_theory :=
  Ax.insert is_relation_definition_axiom relation_base

def relation_domain : Ax relation_domain_theory := Ax.union (parameter .domain) relation_predicate

def relation_domain_operator : Ax relation_domain_operator_theory :=
  Ax.insert domain_definition_axiom relation_domain

def relation_range : Ax relation_range_theory := Ax.union (parameter .range) relation_domain_operator

def relation_range_operator : Ax relation_range_operator_theory :=
  Ax.insert range_definition_axiom relation_range

def subset : Ax subset_theory := Ax.insert subset_definition_axiom extensionality

def power_set : Ax power_set_theory := Ax.insert power_set_axiom subset

def power_set_operator : Ax power_set_operator_theory := Ax.insert power_set_definition_axiom power_set

def cartesian_product_base : Ax cartesian_product_base_theory :=
  Ax.union ordered_pair_operator (Ax.union power_set_operator binary_union_operator)

def cartesian_product : Ax cartesian_product_theory :=
  Ax.union (parameter .cartesianProduct) cartesian_product_base

def cartesian_product_operator : Ax cartesian_product_operator_theory :=
  Ax.insert cartesian_product_definition_axiom cartesian_product

def ordered_pair_reverse_operator : Ax ordered_pair_reverse_operator_theory :=
  Ax.insert ordered_pair_reverse_definition_axiom right_projection_operator

def relation_plane : Ax relation_plane_theory :=
  Ax.union relation_range_operator (Ax.union cartesian_product_operator ordered_pair_reverse_operator)

def relation_converse : Ax relation_converse_theory := Ax.union (parameter .converse) relation_plane

def relation_converse_operator : Ax relation_converse_operator_theory :=
  Ax.insert relation_converse_definition_axiom relation_converse

def relation_composition : Ax relation_composition_theory :=
  Ax.union (parameter .composition) relation_converse_operator

def relation_composition_operator : Ax relation_composition_operator_theory :=
  Ax.insert relation_composition_definition_axiom relation_composition

def equivalence_relation : Ax equivalence_relation_theory :=
  Ax.insert is_equivalence_relation_definition_axiom relation_composition_operator

def function_predicate : Ax function_predicate_theory :=
  Ax.insert is_function_definition_axiom equivalence_relation

def mapping_predicate : Ax mapping_predicate_theory :=
  Ax.insert is_mapping_definition_axiom function_predicate

def function_application : Ax function_application_theory :=
  Ax.insert function_application_definition_axiom mapping_predicate

def injective_predicate : Ax injective_predicate_theory :=
  Ax.insert is_injective_definition_axiom function_application

def surjective_predicate : Ax surjective_predicate_theory :=
  Ax.insert is_surjective_definition_axiom injective_predicate

def bijection_predicate : Ax bijection_predicate_theory :=
  Ax.insert is_bijection_definition_axiom surjective_predicate

def identity : Ax identity_theory := Ax.union (parameter .identity) bijection_predicate

def identity_operator : Ax identity_operator_theory := Ax.insert identity_definition_axiom identity

def mapping_collection : Ax mapping_collection_theory :=
  Ax.union (parameter .mappingCollection) identity_operator

def mapping_collection_operator : Ax mapping_collection_operator_theory :=
  Ax.insert mapping_collection_definition_axiom mapping_collection

/-! ## 序结构与有限性 -/

def transitive_set : Ax transitive_set_theory :=
  Ax.insert is_transitive_set_definition_axiom mapping_collection_operator

def membership_relation : Ax membership_relation_theory :=
  Ax.insert membership_relation_predicate.separation_axiom transitive_set

def membership_relation_operator : Ax membership_relation_operator_theory :=
  Ax.insert membership_relation_definition_axiom membership_relation

def linear_order : Ax linear_order_theory :=
  Ax.insert is_linear_order_definition_axiom membership_relation_operator

def order_isomorphism : Ax order_isomorphism_theory :=
  Ax.insert is_order_isomorphism_definition_axiom linear_order

def order_isomorphic : Ax order_isomorphic_theory :=
  Ax.insert is_order_isomorphic_definition_axiom order_isomorphism

def order_embedding : Ax order_embedding_theory :=
  Ax.insert is_order_embedding_definition_axiom order_isomorphic

def order_embeddable : Ax order_embeddable_theory :=
  Ax.insert is_order_embeddable_definition_axiom order_embedding

def natural_discrete_linear_order : Ax natural_discrete_linear_order_theory :=
  Ax.insert is_natural_discrete_linear_order_definition_axiom order_embeddable

def well_order : Ax well_order_theory := Ax.insert well_order_definition_axiom natural_discrete_linear_order

def finite_ordinal : Ax finite_ordinal_theory := well_order

def relation_image_separation : Ax relation_image_separation_theory :=
  Ax.insert relation_image_separation_axiom finite_ordinal

def image_operator : Ax image_operator_theory := Ax.insert image_definition_axiom relation_image_separation

def restriction_operator : Ax restriction_operator_theory :=
  Ax.insert restriction_definition_axiom image_operator

def minimum_linear_order : Ax minimum_linear_order_theory :=
  Ax.insert minimum_linear_order_definition_axiom restriction_operator

def minimum_natural_order : Ax minimum_natural_order_theory :=
  Ax.insert minimum_natural_order_definition_axiom minimum_linear_order

def order_operator : Ax order_operator_theory :=
  Ax.insert maximum_natural_order_definition_axiom minimum_natural_order

def minimum_difference : Ax minimum_difference_theory :=
  Ax.insert minimum_difference_definition_axiom order_operator

def index_order_separation : Ax index_order_separation_theory :=
  Ax.union (parameter .indexOrder) minimum_difference

def index_order : Ax index_order_theory := Ax.insert index_order_definition_axiom index_order_separation

def power_set_bijection_separation : Ax power_set_bijection_separation_theory :=
  Ax.union (parameter .powerSetBijection) index_order

def power_set_bijection : Ax power_set_bijection_theory :=
  Ax.insert power_set_bijection_definition_axiom power_set_bijection_separation

def symmetric_difference_separation : Ax symmetric_difference_separation_theory :=
  Ax.union (parameter .symmetricDifference) power_set_bijection

def symmetric_difference : Ax symmetric_difference_theory :=
  Ax.insert symmetric_difference_definition_axiom symmetric_difference_separation

def finite_predicate : Ax finite_predicate_theory :=
  Ax.insert is_finite_definition_axiom symmetric_difference

def equinumerous_predicate : Ax equinumerous_predicate_theory :=
  Ax.insert is_equinumerous_definition_axiom finite_predicate

def cardinality_leq_predicate : Ax cardinality_leq_predicate_theory :=
  Ax.insert cardinality_leq_definition_axiom equinumerous_predicate

def cardinality_strict_less_predicate : Ax cardinality_strict_less_predicate_theory :=
  Ax.insert cardinality_strict_less_definition_axiom cardinality_leq_predicate

def dedekind_finite_predicate : Ax dedekind_finite_predicate_theory :=
  Ax.insert is_dedekind_finite_definition_axiom cardinality_strict_less_predicate

def basic_finite : Ax basic_finite_theory := dedekind_finite_predicate

def infinity_axiom : Ax infinity_axiom_theory :=
  Ax.insert Nonlogical.BasicSetTheory.infinity_axiom basic_finite

def inductive_set : Ax inductive_set_theory := Ax.insert is_inductive_set_definition_axiom infinity_axiom

def inductive_core_separation : Ax inductive_core_separation_theory :=
  Ax.union (parameter .inductiveCore) inductive_set

def inductive_core : Ax inductive_core_theory :=
  Ax.insert inductive_core_definition_axiom inductive_core_separation

/-! ## 无穷与自然数 -/

def infinity : Ax infinity_theory := Ax.insert omega_definition_axiom inductive_core

def unbounded_subset : Ax unbounded_subset_theory := Ax.insert unbounded_subset_definition_axiom infinity

def bounded_subset : Ax bounded_subset_theory := Ax.insert bounded_subset_definition_axiom unbounded_subset

def natural_order_type : Ax natural_order_type_theory :=
  Ax.insert natural_order_type_definition_axiom bounded_subset

def natural_subset_type : Ax natural_subset_type_theory :=
  Ax.insert natural_subset_type_definition_axiom natural_order_type

def natural_set : Ax natural_set_theory := natural_subset_type

/-! ## 对象算术及其界 -/

def natural_addition : Ax natural_addition_theory := Ax.insert natural_addition_definition_axiom natural_set

def natural_multiplication : Ax natural_multiplication_theory :=
  Ax.insert natural_multiplication_definition_axiom natural_addition

def natural_exponentiation : Ax natural_exponentiation_theory :=
  Ax.insert natural_exponentiation_definition_axiom natural_multiplication

def godel_pairing_core : Ax godel_pairing_core_theory :=
  Ax.insert godel_pairing_definition_axiom natural_exponentiation

def natural_exponentiation_bound : Ax natural_exponentiation_bound_theory :=
  Ax.insert natural_exponentiation_index_bound_axiom
    (Ax.insert natural_exponent_product_index_bound_axiom godel_pairing_core)

def natural_addition_bound : Ax natural_addition_bound_theory :=
  Ax.insert natural_addition_upper_bound_axiom <|
  Ax.insert natural_positive_left_addition_strict_bound_axiom <|
  Ax.insert natural_le_lt_transitivity_axiom <|
  Ax.insert natural_godel_pairing_coordinate_bound_axiom natural_exponentiation_bound

def formal_language_encoding : Ax formal_language_encoding_theory :=
  Ax.insert structural_syntax_definition_axiom (Ax.union successor_operator natural_addition_bound)

def membership_irreflexive : Ax membership_irreflexive_theory := Ax.singleton membership_irreflexive_axiom

def empty_set : Ax empty_set_theory :=
  Ax.insert (empty_predicate (free := [])).separation_axiom extensionality

def empty_set_symbol : Ax empty_set_symbol_theory := Ax.insert empty_set_definition_axiom empty_set

def infinite_predicate : Ax infinite_predicate_theory :=
  Ax.insert is_infinite_definition_axiom natural_exponentiation

def countable_predicate : Ax countable_predicate_theory :=
  Ax.insert is_countable_definition_axiom infinite_predicate

def uncountable_predicate : Ax uncountable_predicate_theory :=
  Ax.insert is_uncountable_definition_axiom countable_predicate

def countably_infinite_predicate : Ax countably_infinite_predicate_theory :=
  Ax.insert is_countably_infinite_definition_axiom uncountable_predicate

def cardinality_classification : Ax cardinality_classification_theory := countably_infinite_predicate

/-! ## 有限序列和遗传有限集 -/

def finite_sequence_space : Ax finite_sequence_space_theory :=
  Ax.insert finite_sequence_space_definition_axiom cardinality_classification

def recursive_sequence_space : Ax recursive_sequence_space_theory :=
  Ax.insert recursive_sequence_space_definition_axiom finite_sequence_space

def omega_recursive_sequence : Ax omega_recursive_sequence_theory :=
  Ax.insert omega_recursive_sequence_definition_axiom recursive_sequence_space

def natural_difference : Ax natural_difference_theory :=
  Ax.insert natural_difference_definition_axiom omega_recursive_sequence

def omega_pair_order : Ax omega_pair_order_theory :=
  Ax.insert omega_pair_less_definition_axiom natural_difference

def godel_pairing : Ax godel_pairing_theory := Ax.insert godel_pairing_definition_axiom omega_pair_order

def natural_arithmetic : Ax natural_arithmetic_theory := godel_pairing

def transitive_closure_operator : Ax transitive_closure_operator_theory :=
  Ax.insert transitive_closure_definition_axiom natural_arithmetic

def finite_hierarchy_operator : Ax finite_hierarchy_operator_theory :=
  Ax.insert finite_hierarchy_definition_axiom transitive_closure_operator

def finite_universe_operator : Ax finite_universe_operator_theory :=
  Ax.insert finite_universe_definition_axiom finite_hierarchy_operator

def hereditarily_finite_predicate : Ax hereditarily_finite_predicate_theory :=
  Ax.insert hereditarily_finite_definition_axiom finite_universe_operator

def finite_subset_collection_separation : Ax finite_subset_collection_separation_theory :=
  Ax.insert finite_subset_collection_separation_axiom hereditarily_finite_predicate

def finite_subset_collection_operator : Ax finite_subset_collection_operator_theory :=
  Ax.insert finite_subset_collection_definition_axiom finite_subset_collection_separation

def hereditarily_finite : Ax hereditarily_finite_theory := finite_subset_collection_operator

def finite_sequence_concatenation : Ax finite_sequence_concatenation_theory :=
  Ax.insert finite_sequence_concatenation_definition_axiom hereditarily_finite

def nonempty_finite_sequence_space_separation : Ax nonempty_finite_sequence_space_separation_theory :=
  Ax.insert nonempty_finite_sequence_space_separation_axiom finite_sequence_concatenation

def nonempty_finite_sequence_space : Ax nonempty_finite_sequence_space_theory :=
  Ax.insert nonempty_finite_sequence_space_definition_axiom nonempty_finite_sequence_space_separation

def finite_sequence_flatten : Ax finite_sequence_flatten_theory :=
  Ax.insert finite_sequence_flatten_definition_axiom nonempty_finite_sequence_space

def finite_sequence_support : Ax finite_sequence_support_theory :=
  Ax.union membership_irreflexive <|
  Ax.union empty_set_symbol <|
  Ax.union successor_operator <|
  Ax.union binary_union_operator <|
  Ax.union ordered_pair_operator <|
  Ax.union function_application <|
  Ax.union finite_sequence_flatten finite_sequence_space

def intrinsic_arithmetic_evaluation : Ax intrinsic_arithmetic_evaluation_theory :=
  Ax.union formal_language_encoding finite_sequence_support

/-! ## 逻辑公理、语法承载与证明行 -/

def expression_encoding : Ax expression_encoding_theory :=
  Ax.union membership_irreflexive <|
    Ax.union (Ax.insert free_variable_occurs_definition_axiom
      (Ax.insert syntax_transform_definition_axiom formal_language_encoding)) empty_set_symbol

def propositional_axiom_schema : Ax propositional_axiom_schema_theory :=
  Ax.insert propositional_axiom_schema_definition_axiom expression_encoding

def quantifier_axiom_schema : Ax quantifier_axiom_schema_theory :=
  Ax.insert quantifier_axiom_schema_definition_axiom propositional_axiom_schema

def equality_axiom_schema : Ax equality_axiom_schema_theory :=
  Ax.insert equality_axiom_schema_definition_axiom quantifier_axiom_schema

def logical_axiom_code : Ax logical_axiom_code_theory :=
  Ax.insert logical_axiom_code_definition_axiom equality_axiom_schema

def logical_rule_encoding : Ax logical_rule_encoding_theory :=
  Ax.insert modus_ponens_definition_axiom logical_axiom_code

def related_symbol_semantics : Ax related_symbol_semantics_theory :=
  Ax.insert related_nonlogical_symbol_set_definition_axiom logical_rule_encoding

def related_syntax_semantics : Ax related_syntax_semantics_theory :=
  Ax.insert related_syntax_definition_axiom related_symbol_semantics

def structure_semantics : Ax structure_semantics_theory :=
  Ax.insert structure_definition_axiom related_syntax_semantics

def term_value_semantics : Ax term_value_semantics_theory :=
  Ax.insert (term_value_definition_axiom ∧ₘ term_list_value_definition_axiom) structure_semantics

def semantic_interpretation : Ax semantic_interpretation_theory := term_value_semantics

def intrinsic_syntax_carrier : Ax intrinsic_syntax_carrier_theory :=
  Ax.union (Ax.union subset empty_set_symbol) semantic_interpretation

def intrinsic_proof_row : Ax intrinsic_proof_row_theory :=
  Ax.union intrinsic_syntax_carrier finite_sequence_support

def intrinsic_proof : Ax intrinsic_proof_theory :=
  Ax.union intrinsic_arithmetic_evaluation intrinsic_proof_row

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.SupportAxioms
