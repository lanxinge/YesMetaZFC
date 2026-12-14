import YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory.Language

/-! # 基本集合论的对象语言记号 -/

namespace YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory

namespace Symbols
/-- 单排序具体语言中的简写自由变量。 -/
scoped notation:max "x#" id:max => set_variable id
/-- 单排序具体语言中的简写 bound 变量。 -/
scoped notation:max "bₛ#" index:max => set_bound_variable index
/-- 定义扩张后的空集常量。 -/
scoped notation:max "∅ₘ" => empty_set_term
/-- 定义扩张后的一元幂集项。 -/
scoped notation:max "𝒫ₘ(" set ")" => power_set_term set
/-- 定义扩张后的无序对项。 -/
scoped notation:max "{" left ", " right "}ₘ" =>
  unordered_pair_term left right
/-- 定义扩张后的单点集项。 -/
scoped notation:max "{" element "}ₘ" =>
  singleton_term element
/-- 定义扩张后的 Kuratowski 有序对项。 -/
scoped notation:max "⟨" left ", " right "⟩ₘ" =>
  ordered_pair_term left right
/-- 有序对左投影。 -/
scoped notation:max "(" pair ")₀ₘ" =>
  left_projection_term pair
/-- 有序对右投影。 -/
scoped notation:max "(" pair ")₁ₘ" =>
  right_projection_term pair
/-- 有序对反转。 -/
scoped postfix:max "⁻¹ₘ" =>
  ordered_pair_reverse_term
/-- 定义扩张后的笛卡尔积。 -/
scoped infixl:75 " ×ₘ " =>
  cartesian_product_term
/-- 定义扩张后的关系定义域。 -/
scoped notation:max "domₘ(" relation ")" =>
  domain_term relation
/-- 定义扩张后的关系值域项；文献记号 `rng` 不进入公共语法。 -/
scoped notation:max "ranₘ(" relation ")" =>
  range_term relation
/-- 恒等映射项。 -/
scoped notation:max "Idₘ(" source ")" =>
  identity_term source
/-- 从源集到目标集的映射收集项。 -/
scoped notation:max "Mapₘ(" source ", " target ")" =>
  mapping_collection_term source target
/-- 关系 `∈` 在集合上的限制项。 -/
scoped notation:max "εₘ(" source ")" =>
  membership_relation_term source
/-- 映像项。 -/
scoped notation:max "imgₘ(" function ", " subset ")" =>
  image_term function subset
/-- 函数限制项。 -/
scoped notation:max "restrictₘ(" function ", " subset ")" =>
  restriction_term function subset
/-- 最小元项。 -/
scoped notation:max "minₘ(" relation ", " subset ")" =>
  minimum_term relation subset
/-- 最大元项。 -/
scoped notation:max "maxₘ(" relation ", " subset ")" =>
  maximum_term relation subset
/-- 严格初始段项；文献记号为 `W[point, relation, carrier]`。 -/
scoped notation:max "segₘ(" point ", " relation ", " carrier ")" =>
  initial_segment_term point relation carrier
/-- 关系在子集上的限制；区别于函数限制 `restrictₘ`。 -/
scoped notation:max "rel_restrictₘ(" relation ", " subset ")" =>
  relation_restriction_term relation subset
/-- 两个良序之间的规范比较映射。文献记号 `QR` 只保留为索引。 -/
scoped notation:max
  "wo_compareₘ(" sourceRelation ", " sourceCarrier ", "
    targetRelation ", " targetCarrier ")" =>
  well_order_comparison_map_term
    sourceRelation sourceCarrier targetRelation targetCarrier
/-- 带载体的线性序和。 -/
scoped notation:max
  "ord_sumₘ(" firstRelation ", " firstCarrier ", "
    secondRelation ", " secondCarrier ")" =>
  order_sum_term
    firstRelation firstCarrier secondRelation secondCarrier
/-- 带载体的词典序积。 -/
scoped notation:max
  "ord_prodₘ(" firstRelation ", " firstCarrier ", "
    secondRelation ", " secondCarrier ")" =>
  order_product_term
    firstRelation firstCarrier secondRelation secondCarrier
/-- 两个映射的直积。 -/
scoped notation:max
  "map_prodₘ(" firstFunction ", " secondFunction ")" =>
  mapping_product_term firstFunction secondFunction
/-- 最小差异点。 -/
scoped notation:max
  "min_diffₘ(" sourceRelation ", " sourceCarrier ", " firstFunction ", " secondFunction ")" =>
  minimum_difference_term sourceRelation sourceCarrier firstFunction secondFunction
/-- 指数序关系。 -/
scoped notation:max
  "idx_ordₘ(" sourceRelation ", " sourceCarrier ", "
    targetRelation ", " targetCarrier ")" =>
  index_order_term
    sourceRelation sourceCarrier targetRelation targetCarrier
/-- 幂集到二值函数空间的规范编码双射。 -/
scoped notation:max "chiₘ(" natural ")" =>
  power_set_bijection_term natural
/-- 对称差。 -/
scoped notation:max
  "sym_diffₘ(" left ", " right ")" =>
  symmetric_difference_term left right
/-- 归纳集族的公共归纳核；文献函数记号 `U` 只保留为索引。 -/
scoped notation:max "coreₘ(" set ")" =>
  inductive_core_term set
/-- 常元 `ω`。 -/
scoped notation:max "ωₘ" => omega_term
/-- 自然离散线性序的序型项；文献函数记号 `XuXn` 只保留为索引。 -/
scoped notation:max
  "ord_typeₘ(" relation ", " carrier ")" =>
  natural_order_type_term relation carrier
/-- 自然数子集的序型项；文献函数记号 `ZrBS` 只保留为索引。 -/
scoped notation:max "nat_subset_typeₘ(" subset ")" =>
  natural_subset_type_term subset
/-- 自然数加法；文献符号 `+` 只保留为索引。 -/
scoped infixl:65 " +ₘ " =>
  natural_addition_term
/-- 自然数乘法；文献符号 `·` 只保留为索引。 -/
scoped infixl:70 " *ₘ " =>
  natural_multiplication_term
/-- 自然数幂；文献幂运算符只保留为索引。 -/
scoped infixr:72 " ^ₘ " =>
  natural_exponentiation_term
/-- 给定集合上的有限序列空间。 -/
scoped notation:max "seq_spaceₘ(" source ")" =>
  finite_sequence_space_term source
/-- 有限序列的顺序合并；文献符号 `*` 只保留为索引。 -/
scoped infixr:65 " ⌢ₘ " =>
  finite_sequence_concatenation_term
/-- 给定集合上的非空有限序列空间；文献索引为 `YXXL`。 -/
scoped notation:max "seq₊_spaceₘ(" source ")" =>
  nonempty_finite_sequence_space_term source
/-- 有限序列族的有限折叠；文献符号 `⊕` 只保留为索引。 -/
scoped notation:max "flattenₘ(" sequence ")" =>
  finite_sequence_flatten_term sequence
/-- 递归序列空间。 -/
scoped notation:max
  "rec_seq_spaceₘ(" source ", " seed ", " recursion ")" =>
  recursive_sequence_space_term source seed recursion
/-- 以 `ω` 为索引的递归序列。 -/
scoped notation:max
  "ω_rec_seqₘ(" source ", " seed ", " recursion ")" =>
  omega_recursive_sequence_term source seed recursion
/-- 自然数截断减法。 -/
scoped infixl:65 " -ₘ " =>
  natural_difference_term
/-- 二元 Gödel 配数。 -/
scoped notation:max "godel_pairₘ(" left ", " right ")" =>
  godel_pairing_term left right
scoped notation:max "syntax_num_codeₘ(" number ")" =>
  syntax_numeral_code_term number
/-- 传递闭包。 -/
scoped notation:max "tcₘ(" set ")" =>
  transitive_closure_term set
/-- 有限层级递归序列。 -/
scoped notation:max "Vseqₘ" =>
  finite_hierarchy_term
/-- 有限层级的并集 `V_ω`。 -/
scoped notation:max "Vωₘ" =>
  finite_universe_term
/-- 集合的有限子集收集。 -/
scoped notation:max "FinSubₘ(" source ")" =>
  finite_subset_collection_term source
/-- 蕴含分配公理模式集合。 -/
scoped notation:max "ImpDistribAxiomsₘ" =>
  implication_distribution_axiom_set_term
/-- 自蕴含公理模式集合。 -/
scoped notation:max "SelfImpAxiomsₘ" =>
  self_implication_axiom_set_term
/-- 弱化公理模式集合。 -/
scoped notation:max "WeakeningAxiomsₘ" =>
  weakening_axiom_set_term
/-- 矛盾前件公理模式集合。 -/
scoped notation:max "ContradictionAxiomsₘ" =>
  contradiction_axiom_set_term
/-- 经典逻辑公理模式集合。 -/
scoped notation:max "ClassicalAxiomsₘ" =>
  classical_axiom_set_term
/-- 爆炸律公理模式集合。 -/
scoped notation:max "ExplosionAxiomsₘ" =>
  explosion_axiom_set_term
/-- 分类讨论公理模式集合。 -/
scoped notation:max "CaseAnalysisAxiomsₘ" =>
  case_analysis_axiom_set_term
/-- 全称特化公理模式集合。 -/
scoped notation:max "SpecializationAxiomsₘ" =>
  specialization_axiom_set_term
/-- 全称量词分配公理模式集合。 -/
scoped notation:max "ForallDistribAxiomsₘ" =>
  quantifier_distribution_axiom_set_term
/-- 无关量词引入公理模式集合。 -/
scoped notation:max "VacuousForallAxiomsₘ" =>
  vacuous_quantifier_axiom_set_term
/-- 等同律公理模式集合。 -/
scoped notation:max "EqualitySubstAxiomsₘ" =>
  equality_substitution_axiom_set_term
/-- 恒等律公理模式集合。 -/
scoped notation:max "EqualityReflAxiomsₘ" =>
  equality_reflexivity_axiom_set_term
/-- 尚未作全称闭包的基础逻辑公理集合。 -/
scoped notation:max "BaseLogicAxiomsₘ" =>
  base_logical_axiom_set_term
/-- 完整逻辑公理编码集合。 -/
scoped notation:max "LogicAxiomsₘ" =>
  logical_axiom_set_term
/-- ZFC 外部公理 quotation 码的专用正向枚举集合。 -/
scoped notation:max "ZFCAxiomCodesₘ" =>
  zfc_axiom_code_set_term
/-- 固定目标理论完整公理 quotation 码的专用正向枚举集合。 -/
scoped notation:max "CompleteAxiomCodesₘ" =>
  complete_axiom_code_set_term
/-- 全部可用非逻辑符号编码。 -/
scoped notation:max "NonlogicalSymₘ" =>
  related_nonlogical_symbol_set_term
/-- 相对于给定非逻辑符号集的项编码。 -/
scoped notation:max "RelTermCodeₘ(" symbols ")" =>
  related_term_set_term symbols
/-- 相对于给定非逻辑符号集的公式编码。 -/
scoped notation:max "RelFormulaCodeₘ(" symbols ")" =>
  related_formula_set_term symbols
/-- 指定语言与递归深度下的公式编码阶段。 -/
scoped notation:max "FormulaStageₘ(" symbols ", " stage ")" =>
  related_formula_stage_set_term symbols stage
/-- 在给定 de Bruijn 深度下是项码。 -/
scoped notation:max "term_code_atₘ(" depth ", " code ")" =>
  is_term_code_at_formula depth code
/-- 在给定 de Bruijn 深度下是参数列码。 -/
scoped notation:max "term_list_code_atₘ(" depth ", " length ", " code ")" =>
  is_term_list_code_at_formula depth length code
/-- 在给定 de Bruijn 深度下是公式码。 -/
scoped notation:max "formula_code_atₘ(" depth ", " code ")" =>
  is_formula_code_at_formula depth code
/-- 没有外层 binder 的项码。 -/
scoped notation:max "term_codeₘ(" code ")" =>
  is_term_code_at_formula empty_set_term code
/-- 没有外层 binder 的公式码。 -/
scoped notation:max "formula_codeₘ(" code ")" =>
  is_formula_code_at_formula empty_set_term code
/-- 统一结构语法变换图。 -/
scoped notation:max
  "syntax_transformₘ(" kind ", " operation ", " depth ", " variableIndex ", "
    replacement ", " source ", " target ")" =>
  syntax_transform_formula
    kind operation depth variableIndex replacement source target
/-- free 变量在公式码中出现。 -/
scoped notation:max
  "free_var_occursₘ(" kind ", " variableIndex ", " code ")" =>
  free_variable_occurs_formula kind variableIndex code
/-- 对象是一条逻辑公理编码。 -/
scoped notation:max "logical_axiom_codeₘ(" code ")" =>
  is_logical_axiom_code_formula code
/-- 一次 modus ponens 关系。 -/
scoped notation:max
  "modus_ponensₘ(" premise ", " implication ", " conclusion ")" =>
  modus_ponens_formula premise implication conclusion
/-- 给定论域与解释构成指定语言的结构。 -/
scoped notation:max
  "structureₘ(" carrier ", " interpretation ", " symbols ")" =>
  is_structure_formula carrier interpretation symbols
/-- 项在给定结构和变量赋值下取指定值。 -/
scoped notation:max
  "term_valueₘ(" carrier ", " interpretation ", " symbols ", "
    assignment ", " term ", " value ")" =>
  term_value_formula carrier interpretation symbols assignment term value
/-- 原子公式在给定结构与变量赋值下成立。 -/
scoped notation:max
  "atomic_satisfiesₘ(" carrier ", " interpretation ", " symbols ", "
    assignment ", " formula ")" =>
  atomic_satisfaction_formula carrier interpretation symbols assignment formula
/-- 公式在指定递归阶段、结构与变量赋值下成立。 -/
scoped notation:max
  "satisfies_stageₘ(" stage ", " carrier ", " interpretation ", "
    symbols ", " assignment ", " formula ")" =>
  formula_satisfaction_at_stage_formula
    stage carrier interpretation symbols assignment formula
/-- 公式在给定结构与变量赋值下成立。 -/
scoped notation:max
  "satisfies_codeₘ(" carrier ", " interpretation ", " symbols ", "
    assignment ", " formula ")" =>
  formula_satisfaction_formula carrier interpretation symbols assignment formula
/-- 公式在给定结构中对所有变量赋值为真。 -/
scoped notation:max
  "true_inₘ(" carrier ", " interpretation ", " symbols ", " formula ")" =>
  is_truth_formula carrier interpretation symbols formula
/-- 给定结构满足一个公式理论。 -/
scoped notation:max
  "model_ofₘ(" carrier ", " interpretation ", " symbols ", " theory ")" =>
  is_model_formula carrier interpretation symbols theory
/-- 给定理论语义蕴涵一个公式。 -/
scoped notation:max
  "semantic_consequenceₘ(" symbols ", " theory ", " conclusion ")" =>
  logical_consequence_formula symbols theory conclusion
/-- 一个公式在给定语言的所有结构中为真。 -/
scoped notation:max "valid_codeₘ(" symbols ", " formula ")" =>
  is_theorem_formula symbols formula
/-- 指定语言中的相对项码关系。 -/
scoped notation:max
  "related_term_code_atₘ(" symbols ", " depth ", " code ")" =>
  is_related_term_code_at_formula symbols depth code
/-- 指定语言中的相对参数列码关系。 -/
scoped notation:max
  "related_term_list_code_atₘ(" symbols ", " depth ", " length ", " code ")" =>
  is_related_term_list_code_at_formula symbols depth length code
/-- 指定语言中的相对公式码关系。 -/
scoped notation:max
  "related_formula_code_atₘ(" symbols ", " depth ", " code ")" =>
  is_related_formula_code_at_formula symbols depth code
/-- 结构参数列的逐项求值关系。 -/
scoped notation:max
  "term_list_valueₘ(" carrier ", " interpretation ", " symbols ", "
    assignment ", " length ", " arguments ", " values ")" =>
  term_list_value_formula carrier interpretation symbols assignment
    length arguments values
/-- 序数子集在成员关系下的最小元；复用公共二元最小元算子。 -/
scoped notation:max "minεₘ(" ordinal ", " subset ")" =>
  minimum_term (membership_relation_term ordinal) subset
/-- 自然数子集在成员关系下的最大元；复用公共二元最大元算子。 -/
scoped notation:max "maxεₘ(" natural ", " subset ")" =>
  maximum_term (membership_relation_term natural) subset
/-- 关系逆；单个有序对的反转仍使用 postfix `⁻¹ₘ`。 -/
scoped notation:max "converseₘ(" relation ")" =>
  relation_converse_term relation
/-- 关系复合，纸面顺序为 `second ∘ first`。 -/
scoped infixr:75 " ∘ₘ " =>
  relation_composition_term
/-- 集合编码函数的对象语言求值。 -/
scoped infixl:80 " ·ₘ " =>
  function_application_term
/-- 定义扩张后的一元并集项。 -/
scoped prefix:max "⋃ₘ " => union_term
/-- 定义扩张后的二元并项。 -/
scoped infixl:65 " ∪ₘ " => binary_union_term
/-- 定义扩张后的一元后继项。 -/
scoped notation:max "Sₘ(" set ")" => successor_term set
/-- 定义扩张后的非空族交集项。 -/
scoped prefix:max "⋂ₘ " => intersection_term
/-- 定义扩张后的二元交项。 -/
scoped infixl:70 " ∩ₘ " => binary_intersection_term
scoped infix:70 " ∈ₘ " => membership_formula
scoped infix:70 " ⊆ₘ " => subset_formula
scoped infix:70 " ⊂ₘ " => proper_subset_formula
/-- 有穷集谓词。 -/
scoped notation:max "finiteₘ(" set ")" =>
  is_finite_formula set
/-- 集合等势。 -/
scoped infix:70 " ≈ₘ " =>
  is_equinumerous_formula
/-- 集合基数不强于。 -/
scoped infix:70 " ≼ₘ " =>
  cardinality_leq_formula
/-- 集合基数严格弱于。 -/
scoped infix:70 " ≺ₘ " =>
  cardinality_strict_less_formula
/-- 戴德金有限集谓词。 -/
scoped notation:max "dedekind_finiteₘ(" set ")" =>
  is_dedekind_finite_formula set
/-- 归纳集谓词。 -/
scoped notation:max "inductiveₘ(" set ")" =>
  is_inductive_set_formula set
/-- 子集在指定关系与载体下无界。 -/
scoped notation:max
  "unboundedₘ(" subset ", " relation ", " carrier ")" =>
  is_unbounded_subset_formula subset relation carrier
/-- 子集在指定关系与载体下有界。 -/
scoped notation:max
  "boundedₘ(" subset ", " relation ", " carrier ")" =>
  is_bounded_subset_formula subset relation carrier
/-- 无限集。 -/
scoped notation:max "infiniteₘ(" set ")" =>
  is_infinite_formula set
/-- 可数集。 -/
scoped notation:max "countableₘ(" set ")" =>
  is_countable_formula set
/-- 不可数集。 -/
scoped notation:max "uncountableₘ(" set ")" =>
  is_uncountable_formula set
/-- 可数无限集。 -/
scoped notation:max "countably_infiniteₘ(" set ")" =>
  is_countably_infinite_formula set
/-- 遗传有限集。 -/
scoped notation:max "hereditarily_finiteₘ(" set ")" =>
  is_hereditarily_finite_formula set
/-- `ω × ω` 上的典型严格关系。 -/
scoped infix:70 " <ωₘ " =>
  omega_pair_less_formula
end Symbols

end YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory
