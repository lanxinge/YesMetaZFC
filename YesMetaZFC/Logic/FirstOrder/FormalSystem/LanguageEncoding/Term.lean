import YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory.NaturalArithmeticBound
import YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory.NaturalNumeral

/-!
# 按深度索引的一阶结构语法编码

语法码采用 Quine 风格带标签配对，不再经过符号串、括号、拼接或 flatten：

* 每个节点是 `S(pair(tag, payload))`；
* 参数列使用独立的 `nil/cons` 标签；
* 项码、参数列码和公式码都显式索引 de Bruijn 深度；
* bound 变量分支直接要求下标属于当前深度。
-/

namespace YesMetaZFC.Logic.FirstOrder.FormalSystem

open Nonlogical.BasicSetTheory
open scoped Nonlogical.BasicSetTheory.Symbols

set_option autoImplicit false

/-! ## 结构码构造 -/

/-- 全局互异的结构构造子标签。 -/
inductive StructuralCodeTag where
  | listNil
  | listCons
  | freeVariable
  | boundVariable
  | constant
  | application
  | equality
  | membership
  | predicate
  | negation
  | implication
  | universal
  deriving DecidableEq, Repr

/-- 结构标签的标准自然数编号。 -/
noncomputable def structural_code_tag : StructuralCodeTag → Nat
  | .listNil => 0
  | .listCons => 1
  | .freeVariable => 2
  | .boundVariable => 3
  | .constant => 4
  | .application => 5
  | .equality => 6
  | .membership => 7
  | .predicate => 8
  | .negation => 9
  | .implication => 10
  | .universal => 11

/-- 一个带标签的原始结构节点。 -/
noncomputable abbrev structural_raw_node_code_term {bound free : SetContext}
    (tag : StructuralCodeTag) (payload : SetTerm bound free) :
    SetTerm bound free :=
  Sₘ(godel_pairₘ(numₘ(structural_code_tag tag), payload))

/-- Quine 参数列编码。 -/
noncomputable def structural_list_code_term {bound free : SetContext} :
    List (SetTerm bound free) → SetTerm bound free
  | [] => structural_raw_node_code_term .listNil ∅ₘ
  | head :: tail =>
      structural_raw_node_code_term .listCons
        (godel_pairₘ(head, structural_list_code_term tail))

/-- 语法节点的字段由同一 Quine 参数列编码承载。 -/
noncomputable abbrev structural_node_code_term {bound free : SetContext}
    (tag : StructuralCodeTag) (fields : List (SetTerm bound free)) :
    SetTerm bound free :=
  structural_raw_node_code_term tag (structural_list_code_term fields)

noncomputable abbrev free_variable_code_term {bound free : SetContext}
    (index : SetTerm bound free) : SetTerm bound free :=
  structural_node_code_term .freeVariable [index]

noncomputable abbrev bound_variable_code_term {bound free : SetContext}
    (index : SetTerm bound free) : SetTerm bound free :=
  structural_node_code_term .boundVariable [index]

noncomputable abbrev constant_code_term {bound free : SetContext}
    (symbol : SetTerm bound free) : SetTerm bound free :=
  structural_node_code_term .constant [symbol]

noncomputable abbrev application_code_term {bound free : SetContext}
    (arity symbol arguments : SetTerm bound free) : SetTerm bound free :=
  structural_node_code_term .application [arity, symbol, arguments]

noncomputable abbrev equality_formula_code_term {bound free : SetContext}
    (left right : SetTerm bound free) : SetTerm bound free :=
  structural_node_code_term .equality [left, right]

noncomputable abbrev membership_formula_code_term {bound free : SetContext}
    (left right : SetTerm bound free) : SetTerm bound free :=
  structural_node_code_term .membership [left, right]

noncomputable abbrev predicate_formula_code_term {bound free : SetContext}
    (arity symbol arguments : SetTerm bound free) : SetTerm bound free :=
  structural_node_code_term .predicate [arity, symbol, arguments]

noncomputable abbrev negation_formula_code_term {bound free : SetContext}
    (body : SetTerm bound free) : SetTerm bound free :=
  structural_node_code_term .negation [body]

noncomputable abbrev implication_formula_code_term {bound free : SetContext}
    (left right : SetTerm bound free) : SetTerm bound free :=
  structural_node_code_term .implication [left, right]

noncomputable abbrev universal_formula_code_term {bound free : SetContext}
    (body : SetTerm bound free) : SetTerm bound free :=
  structural_node_code_term .universal [body]

end YesMetaZFC.Logic.FirstOrder.FormalSystem
