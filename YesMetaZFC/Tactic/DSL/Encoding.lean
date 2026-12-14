import YesMetaZFC.Logic.FirstOrder.FormalSystem.LanguageEncoding.Term

/-! # 结构语法码的项记号 -/

namespace YesMetaZFC.Logic.FirstOrder.FormalSystem

open Nonlogical.BasicSetTheory
open scoped Nonlogical.BasicSetTheory.Symbols

namespace Symbols

scoped notation:max "code_nilₘ" => structural_list_code_term []
scoped notation:max "code_consₘ(" head ", " tail ")" =>
  structural_raw_node_code_term StructuralCodeTag.listCons
    (godel_pairₘ(head, tail))
scoped notation:max "free_var_codeₘ(" index ")" =>
  free_variable_code_term index
scoped notation:max "bound_var_codeₘ(" index ")" =>
  bound_variable_code_term index
scoped notation:max "const_codeₘ(" symbol ")" =>
  constant_code_term symbol
scoped notation:max
  "app_codeₘ(" arity ", " symbol ", " arguments ")" =>
  application_code_term arity symbol arguments
scoped notation:max "eq_codeₘ(" left ", " right ")" =>
  equality_formula_code_term left right
scoped notation:max "mem_codeₘ(" left ", " right ")" =>
  membership_formula_code_term left right
scoped notation:max
  "pred_codeₘ(" arity ", " symbol ", " arguments ")" =>
  predicate_formula_code_term arity symbol arguments
scoped notation:max "neg_codeₘ(" body ")" =>
  negation_formula_code_term body
scoped notation:max "imp_codeₘ(" left ", " right ")" =>
  implication_formula_code_term left right
scoped notation:max "all_codeₘ(" body ")" =>
  universal_formula_code_term body

end Symbols

end YesMetaZFC.Logic.FirstOrder.FormalSystem
