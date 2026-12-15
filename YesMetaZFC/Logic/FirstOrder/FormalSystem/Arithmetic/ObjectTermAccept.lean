import YesMetaZFC.Tactic.TableMem
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectTermSyntax

/-! # 任意类型正确内核项的有限接受证书 -/
namespace YesMetaZFC.Automation.ObjectTermSyntax
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT NatPacket IntrinsicQuotation ObjectHorn
set_option autoImplicit false

noncomputable def termRow (bound free : Nat) (input : Tree) : Nat := nodeValue 0 [bound, free, treeValue input]
noncomputable def argumentRow (bound free count : Nat) (input : List Tree) : Nat :=
  nodeValue 1 [bound, free, count, listValue (input.map treeValue)]
noncomputable def parameterRow (free count : Nat) (input : Tree) : Nat := nodeValue 2 [free, count, treeValue input]
noncomputable def envelopeRow (count : Nat) (input : Tree) : Nat := nodeValue 3 [count, treeValue input]

/-! 两个识别图有相同的项与参数列规则。归纳只使用此前缀，
后接的参数证书规则或公式规则不参与项的构造。 -/
namespace TermPrefix

variable (extra : List Rule)
local notation "table" => termRules ++ argumentRules ++ extra

private theorem accept (r : Rule) (hr : r ∈ termRules ++ argumentRules) (v : Fin r.arity → Nat)
    (hg : ∀ g ∈ r.guards, g.1.eval v < g.2.eval v)
    (hp : ∀ p ∈ r.premises, Acceptance table (p.eval v)) : Acceptance table (r.head.eval v) :=
  Acceptance.of_rule r (List.mem_append_left _ hr) v
    (fun i => r.head.variable_le v (head_variables r (List.mem_append_left _ hr) i)) hg hp

theorem variable_row (f : Bool) (b e i : Nat) (h : i < if f then e else b) :
    Acceptance table (termRow b e (.node (if f then 1 else 0) [leaf i])) := by
  have hv := accept extra (variableRule f) (by cases f <;> table_mem)
    (fun j : Fin 3 => [b, e, i][j]) (List.forall_mem_singleton.mpr (by cases f <;> exact h)) nofun
  simpa [termRow, variableRule, variableRule.rawNodeVar, node, Expr.eval, leaf] using hv

theorem app_row (s : FunctionSymbol) (b e : Nat) (xs : List Tree)
    (h : Acceptance table (argumentRow b e (signature.funcDomain s).length xs)) :
    Acceptance table (termRow b e (.node 2 (leaf s.ctorIdx :: xs))) := by
  have hs : applicationRule s ∈ termRules :=
    List.mem_append_right _ (List.mem_map.mpr ⟨s, symbol_mem s, rfl⟩)
  have ha := accept extra (applicationRule s) (List.mem_append_left _ hs)
    (fun j : Fin 3 => [b, e, listValue (xs.map treeValue)][j]) nofun
    (List.forall_mem_singleton.mpr h)
  simpa [applicationRule, node, rawNode, cons, Expr.eval, termRow, leaf, listValue, nodeValue] using ha

theorem nil_row (b e : Nat) : Acceptance table (argumentRow b e 0 []) :=
  accept extra nilRule (by table_mem) (fun j : Fin 2 => [b, e][j]) nofun nofun

theorem cons_row (b e n : Nat) (x : Tree) (xs : List Tree)
    (hx : Acceptance table (termRow b e x)) (hs : Acceptance table (argumentRow b e n xs)) :
    Acceptance table (argumentRow b e (n+1) (x :: xs)) :=
  accept extra consRule (by table_mem)
    (fun j : Fin 5 => [b, e, n, treeValue x, listValue (xs.map treeValue)][j]) nofun
    (List.forall_mem_cons.mpr ⟨hx, List.forall_mem_singleton.mpr hs⟩)

mutual

theorem term {b e : SetContext} (x : SetTerm b e) :
    Acceptance table (termRow b.length e.length (SyntaxEncode.term x)) := by
  match x with
  | .bvar i => exact variable_row extra false _ _ _ (SyntaxDecode.variable_lt i)
  | .fvar i => exact variable_row extra true _ _ _ (SyntaxDecode.variable_lt i)
  | .app f xs =>
    rw [SyntaxEncode.term_app]
    exact app_row extra f _ _ _ (args xs)
termination_by sizeOf (SyntaxEncode.term x)
decreasing_by rw [SyntaxEncode.term_app]; simp_wf; omega

theorem args {b e s : SetContext} (xs : Arguments signature b e s) :
    Acceptance table (argumentRow b.length e.length s.length (SyntaxEncode.argumentsList xs)) := by
  match s, xs with
  | .nil, .nil => exact nil_row extra _ _
  | .set :: _, .cons x tail => exact cons_row extra _ _ _ _ _ (term x) (args tail)
termination_by sizeOf (SyntaxEncode.argumentsList xs)
decreasing_by all_goals simp only [SyntaxEncode.argumentsList]; all_goals simp_wf; all_goals omega

end

end TermPrefix

theoremₛ variable_accept (isFree : Bool) (bound free index : Nat)
    (hLt : index < if isFree then free else bound) :
    Acceptance rules (termRow bound free (.node (if isFree then 1 else 0) [leaf index])) :=
  TermPrefix.variable_row parameterRules isFree bound free index hLt

theoremₛ application_accept (symbol : FunctionSymbol) (bound free) (input : List Tree)
    (hArgs : Acceptance rules (argumentRow bound free (signature.funcDomain symbol).length input)) :
    Acceptance rules (termRow bound free (.node 2 (leaf symbol.ctorIdx :: input))) :=
  TermPrefix.app_row parameterRules symbol bound free input hArgs

theoremₛ nil_accept (bound free) : Acceptance rules (argumentRow bound free 0 []) :=
  TermPrefix.nil_row parameterRules bound free

theoremₛ cons_accept (bound free count : Nat) (head : Tree) (tail : List Tree)
    (hHead : Acceptance rules (termRow bound free head))
    (hTail : Acceptance rules (argumentRow bound free count tail)) :
    Acceptance rules (argumentRow bound free (count + 1) (head :: tail)) :=
  TermPrefix.cons_row parameterRules bound free count head tail hHead hTail

theoremₛ term_accept {bound free} (input : SetTerm bound free) :
    Acceptance rules (termRow bound.length free.length (SyntaxEncode.term input)) :=
  TermPrefix.term parameterRules input

theoremₛ arguments_accept {bound free : SetContext} {sorts : SetContext}
    (input : Arguments signature bound free sorts) :
    Acceptance rules (argumentRow bound.length free.length sorts.length (SyntaxEncode.argumentsList input)) :=
  TermPrefix.args parameterRules input

end YesMetaZFC.Automation.ObjectTermSyntax
