import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SyntaxDecode
import YesMetaZFC.Logic.FirstOrder.Derivation

/-! # 全部二十七类基础逻辑公理的语法解码 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT
open Nonlogical.BasicSetTheory NatPacket
set_option autoImplicit false
namespace LogicalAxiomDecode

noncomputable abbrev Result (free : SetContext) :=
  (formula : SetOpenFormula free) × HilbertBaseAxiom signature formula

noncomputable def pack {free : SetContext} {formula : SetOpenFormula free}
    (certificate : HilbertBaseAxiom signature formula) : Result free := ⟨formula, certificate⟩

/-- 按子列表长度分发，避免单次大分支匹配产生高开销划分器。 -/
noncomputable def decode0 (free : SetContext) : Nat → Option (Result free)
  | 7 => some (pack .truth_intro)
  | _ => none

noncomputable def decode1 (free : SetContext) (a : Tree) : Nat → Option (Result free)
  | 1 => do return pack (.self_implication (← SyntaxDecode.formula [] free a))
  | 4 => do return pack (.classical (← SyntaxDecode.formula [] free a))
  | 8 => do return pack (.falsum_elimination (← SyntaxDecode.formula [] free a))
  | 9 => do return pack (.negation_intro (← SyntaxDecode.formula [] free a))
  | 10 => do return pack (.negation_elimination (← SyntaxDecode.formula [] free a))
  | 22 => do return pack (.vacuous_forall SetSort.set (← SyntaxDecode.formula [] free a))
  | 26 => do return pack (.equality_reflexivity (← SyntaxDecode.term [] free a))
  | _ => none

noncomputable def decode2 (free : SetContext) (a b : Tree) : Nat → Option (Result free)
  | 2 => do return pack (.weakening (← SyntaxDecode.formula [] free a) (← SyntaxDecode.formula [] free b))
  | 3 => do return pack (.contradiction (← SyntaxDecode.formula [] free a) (← SyntaxDecode.formula [] free b))
  | 5 => do return pack (.explosion (← SyntaxDecode.formula [] free a) (← SyntaxDecode.formula [] free b))
  | 6 => do return pack (.case_analysis (← SyntaxDecode.formula [] free a) (← SyntaxDecode.formula [] free b))
  | 11 => do return pack (.conjunction_intro (← SyntaxDecode.formula [] free a) (← SyntaxDecode.formula [] free b))
  | 12 => do return pack (.conjunction_elim_left (← SyntaxDecode.formula [] free a) (← SyntaxDecode.formula [] free b))
  | 13 => do return pack (.conjunction_elim_right (← SyntaxDecode.formula [] free a) (← SyntaxDecode.formula [] free b))
  | 14 => do return pack (.disjunction_intro_left (← SyntaxDecode.formula [] free a) (← SyntaxDecode.formula [] free b))
  | 15 => do return pack (.disjunction_intro_right (← SyntaxDecode.formula [] free a) (← SyntaxDecode.formula [] free b))
  | 17 => do return pack (.biconditional_intro (← SyntaxDecode.formula [] free a) (← SyntaxDecode.formula [] free b))
  | 18 => do return pack (.biconditional_elim_left (← SyntaxDecode.formula [] free a) (← SyntaxDecode.formula [] free b))
  | 19 => do return pack (.biconditional_elim_right (← SyntaxDecode.formula [] free a) (← SyntaxDecode.formula [] free b))
  | 20 => do return pack (.forall_specialization SetSort.set (← SyntaxDecode.formula [.set] free a) (← SyntaxDecode.term [] free b))
  | 21 => do return pack (.forall_distribution SetSort.set (← SyntaxDecode.formula [] (.set :: free) a) (← SyntaxDecode.formula [] (.set :: free) b))
  | 23 => do return pack (.exists_introduction SetSort.set (← SyntaxDecode.formula [.set] free a) (← SyntaxDecode.term [] free b))
  | 24 => do return pack (.exists_elimination SetSort.set (← SyntaxDecode.formula [] (.set :: free) a) (← SyntaxDecode.formula [] free b))
  | _ => none

noncomputable def decode3 (free : SetContext) (a b c : Tree) : Nat → Option (Result free)
  | 0 => do return pack (.implication_distribution (← SyntaxDecode.formula [] free a) (← SyntaxDecode.formula [] free b) (← SyntaxDecode.formula [] free c))
  | 16 => do return pack (.disjunction_elimination (← SyntaxDecode.formula [] free a) (← SyntaxDecode.formula [] free b) (← SyntaxDecode.formula [] free c))
  | 25 => do return pack (.equality_substitution SetSort.set (← SyntaxDecode.term [] free a) (← SyntaxDecode.term [] free b) (← SyntaxDecode.formula [.set] free c))
  | _ => none

/-- 参数树精确匹配模式；量词模式分别验证 bound 与 free 作用域。 -/
noncomputable def decode (free : SetContext) : Tree → Option (Result free)
  | .node tag [] => decode0 free tag
  | .node tag [a] => decode1 free a tag
  | .node tag [a, b] => decode2 free a b tag
  | .node tag [a, b, c] => decode3 free a b c tag
  | .node _ (_ :: _ :: _ :: _ :: _) => none
end LogicalAxiomDecode
end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT
