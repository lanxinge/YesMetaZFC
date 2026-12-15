import YesMetaZFC.Tactic.TableMem
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectTermAccept
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectFormulaSyntax

/-! # 完整内核公式的有限接受证书 -/
namespace YesMetaZFC.Automation.ObjectFormulaSyntax
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT NatPacket IntrinsicQuotation ObjectHorn
open ObjectTermSyntax
set_option autoImplicit false

theoremₛ relation_mem (symbol : RelationSymbol) : symbol ∈ SyntaxDecode.relationSymbols.toList :=
  Array.mem_toList_iff.mpr (Array.mem_of_getElem? (SyntaxEncode.relation_roundtrip symbol))

theoremₛ accept_rule (rule : Rule) (hRule : rule ∈ rules) (values : Fin rule.arity → Nat)
    (hGuards : ∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values)
    (hPremises : ∀ premise, premise ∈ rule.premises → Acceptance rules (premise.eval values)) :
    Acceptance rules (rule.head.eval values) :=
  Acceptance.of_rule rule hRule values
    (fun i => rule.head.variable_le values (head_variables rule hRule i)) hGuards hPremises

noncomputable def termRow (bound free : Nat) (input : Tree) : Nat := nodeValue 0 [bound, free, treeValue input]
noncomputable def argumentRow (bound free count : Nat) (input : List Tree) : Nat :=
  nodeValue 1 [bound, free, count, listValue (input.map treeValue)]
noncomputable def formulaRow (bound free : Nat) (input : Tree) : Nat := nodeValue 4 [bound, free, treeValue input]

theoremₛ variable_accept (isFree : Bool) (bound free index : Nat)
    (hLt : index < if isFree then free else bound) :
    Acceptance rules (termRow bound free (.node (if isFree then 1 else 0) [leaf index])) :=
  TermPrefix.variable_row formulaRules isFree bound free index hLt

theoremₛ application_accept (symbol : FunctionSymbol) (bound free) (input : List Tree)
    (hArgs : Acceptance rules (argumentRow bound free (signature.funcDomain symbol).length input)) :
    Acceptance rules (termRow bound free (.node 2 (leaf symbol.ctorIdx :: input))) :=
  TermPrefix.app_row formulaRules symbol bound free input hArgs

theoremₛ nil_accept (bound free) : Acceptance rules (argumentRow bound free 0 []) :=
  TermPrefix.nil_row formulaRules bound free

theoremₛ cons_accept (bound free count : Nat) (head : Tree) (tail : List Tree)
    (hHead : Acceptance rules (termRow bound free head))
    (hTail : Acceptance rules (argumentRow bound free count tail)) :
    Acceptance rules (argumentRow bound free (count + 1) (head :: tail)) :=
  TermPrefix.cons_row formulaRules bound free count head tail hHead hTail

theoremₛ term_accept {bound free} (input : SetTerm bound free) :
    Acceptance rules (termRow bound.length free.length (SyntaxEncode.term input)) :=
  TermPrefix.term formulaRules input

theoremₛ arguments_accept {bound free : SetContext} {sorts : SetContext}
    (input : Arguments signature bound free sorts) :
    Acceptance rules (argumentRow bound.length free.length sorts.length (SyntaxEncode.argumentsList input)) :=
  TermPrefix.args formulaRules input

theoremₛ constant_accept (tag : Nat) (hTag : tag = 0 ∨ tag = 1) (bound free) :
    Acceptance rules (formulaRow bound free (.node tag [])) := by
  exact accept_rule (constantRule tag) (by rcases hTag with rfl | rfl <;> table_mem)
    (fun i : Fin 2 => [bound, free][i]) nofun nofun

theoremₛ relation_accept (symbol bound free input)
    (hArgs : Acceptance rules (argumentRow bound free (signature.relDomain symbol).length input)) :
    Acceptance rules (formulaRow bound free (.node 2 (leaf symbol.ctorIdx :: input))) := by
  have hs : relationRule symbol ∈ formulaRules :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨symbol, relation_mem symbol, rfl⟩))
  have h := accept_rule (relationRule symbol) (List.mem_append_right _ hs)
    (fun i : Fin 3 => [bound, free, listValue (input.map treeValue)][i]) nofun
    (List.forall_mem_singleton.mpr hArgs)
  simpa [relationRule, ObjectTermSyntax.node, rawNode, cons, Expr.eval, formulaRow,
    leaf, listValue, nodeValue] using h

theoremₛ equality_accept (bound free) (left right : Tree)
    (hLeft : Acceptance rules (termRow bound free left))
    (hRight : Acceptance rules (termRow bound free right)) :
    Acceptance rules (formulaRow bound free (.node 3 [left, right])) := by
  exact accept_rule equalityRule (by table_mem)
    (fun i : Fin 4 => [bound, free, treeValue left, treeValue right][i]) nofun
    (List.forall_mem_cons.mpr ⟨hLeft, List.forall_mem_singleton.mpr hRight⟩)

theoremₛ unary_accept (tag) (binder : Bool)
    (hRule : unaryRule tag binder ∈ formulaRules) (bound free) (body : Tree)
    (hBody : Acceptance rules (formulaRow (if binder then bound + 1 else bound) free body)) :
    Acceptance rules (formulaRow bound free (.node tag [body])) := by
  apply accept_rule (unaryRule tag binder) (List.mem_append_right _ hRule)
    (fun i : Fin 3 => [bound, free, treeValue body][i]) nofun
  cases binder <;> exact List.forall_mem_singleton.mpr hBody

theoremₛ binary_accept (tag) (hRule : binaryRule tag ∈ formulaRules)
    (bound free left right)
    (hLeft : Acceptance rules (formulaRow bound free left))
    (hRight : Acceptance rules (formulaRow bound free right)) :
    Acceptance rules (formulaRow bound free (.node tag [left, right])) := by
  exact accept_rule (binaryRule tag) (List.mem_append_right _ hRule)
    (fun i : Fin 4 => [bound, free, treeValue left, treeValue right][i]) nofun
    (List.forall_mem_cons.mpr ⟨hLeft, List.forall_mem_singleton.mpr hRight⟩)

theoremₛ formula_accept {bound free} (input : SetFormula bound free) :
    Acceptance rules (formulaRow bound.length free.length (SyntaxEncode.formula input)) := by
  induction input with
  | falsum => balance [constant_accept, (Or.inl rfl)]
  | truth => balance [constant_accept, (Or.inr rfl)]
  | rel symbol args => balance [relation_accept, arguments_accept]
  | equal left right =>
    cases ‹SetSort›
    balance [equality_accept, term_accept]
  | neg body ih => exact unary_accept 4 false (by table_mem) _ _ _ ih
  | conj left right ihLeft ihRight => exact binary_accept 5 (by table_mem) _ _ _ _ ihLeft ihRight
  | disj left right ihLeft ihRight => exact binary_accept 6 (by table_mem) _ _ _ _ ihLeft ihRight
  | imp left right ihLeft ihRight => exact binary_accept 7 (by table_mem) _ _ _ _ ihLeft ihRight
  | iff left right ihLeft ihRight => exact binary_accept 8 (by table_mem) _ _ _ _ ihLeft ihRight
  | forallE sort body ih =>
    cases sort
    exact unary_accept 9 true (by table_mem) _ _ _ ih
  | existsE sort body ih =>
    cases sort
    exact unary_accept 10 true (by table_mem) _ _ _ ih

/-- 当前 AST 的任意合法公式都被固定图的实际检查器接受。 -/
theoremₛ checked_encode {bound free} (formula : SetFormula bound free) :
    checked bound.length free.length (treeValue (SyntaxEncode.formula formula)) = true :=
  acceptance_check rules rank descending _ (formula_accept formula)

end YesMetaZFC.Automation.ObjectFormulaSyntax
