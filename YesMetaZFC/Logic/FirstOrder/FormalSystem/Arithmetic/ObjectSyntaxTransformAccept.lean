import YesMetaZFC.Tactic.TableMem
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectSyntaxTransform

/-! # 递归语法变换的有限接受证书

每次成功计算均生成有限规则轨迹；与可靠性合并后得到全自然数的精确规格。
-/
namespace YesMetaZFC.Automation.ObjectSyntaxTransform
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT NatPacket IntrinsicQuotation
open ObjectHorn ObjectCodeProjection
set_option autoImplicit false

theoremₛ head_variables (rule : Rule) (h : rule ∈ rules) : ∀ i, i ∈ rule.head.variables :=
  variables_m h (by decide +kernel)

theoremₛ accept_rule (rule) (hRule : rule ∈ rules) (values : Fin rule.arity → Nat)
    (hGuards : ∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values)
    (hPremises : ∀ premise, premise ∈ rule.premises → Acceptance rules (premise.eval values)) :
    Acceptance rules (rule.head.eval values) :=
  Acceptance.of_rule rule hRule values
    (fun i => rule.head.variable_le values (head_variables rule hRule i)) hGuards hPremises

noncomputable def termRow (mode depth parameter : Nat) (input : Tree) (output : Nat) : Nat :=
  nodeValue 1 [mode, depth, parameter, treeValue input, output]
noncomputable def argumentRow (mode depth parameter : Nat) (input : List Tree) (output : Nat) : Nat :=
  nodeValue 2 [mode, depth, parameter, listValue (input.map treeValue), output]
noncomputable def formulaRow (mode depth parameter : Nat) (input : Tree) (output : Nat) : Nat :=
  nodeValue 3 [mode, depth, parameter, treeValue input, output]

theoremₛ lookup_accept (table index output : Nat) (h : SyntaxTransform.lookup table index = some output) :
    Acceptance rules (nodeValue 0 [table, index, output]) := by
  rw [SyntaxTransform.lookup.eq_def] at h
  split at h
  · rename_i hShape
    rw [hShape]
    cases index with
    | zero =>
      cases h
      exact accept_rule lookupHead (by table_mem)
        (fun i : Fin 2 => [head table, tail table][i]) nofun nofun
    | succ n =>
      dsimp only at h
      split at h
      · exact accept_rule lookupTail (by table_mem)
          (fun i : Fin 4 => [head table, tail table, n, output][i]) nofun
          (List.forall_mem_singleton.mpr (lookup_accept (tail table) n output h))
      · cases h
  · cases h
termination_by table

private theoremₛ bound_identity_accept (mode : Nat) (below : Bool) (hRule : boundIdentity mode below ∈ rules)
    (depth parameter index : Nat) (hBelow : below = true → index < depth) :
    Acceptance rules (termRow mode depth parameter (SyntaxSubstitution.bvar index)
      (treeValue (SyntaxSubstitution.bvar index))) := by
  apply accept_rule (boundIdentity mode below) hRule
    (fun i : Fin 3 => [depth, parameter, index][i])
  · cases below
    · exact nofun
    · exact List.forall_mem_singleton.mpr (hBelow rfl)
  · exact nofun

private theoremₛ bound_abstract_accept (depth parameter index) (hLe : depth ≤ index) :
    Acceptance rules (termRow 1 depth parameter (SyntaxSubstitution.bvar index)
      (treeValue (SyntaxSubstitution.bvar (index + 1)))) := by
  exact accept_rule boundAbstract (by table_mem)
    (fun i : Fin 3 => [depth, parameter, index][i]) (List.forall_mem_singleton.mpr (Nat.lt_succ_of_le hLe)) nofun

private theoremₛ bound_point_accept (depth parameter) :
    Acceptance rules (termRow 2 depth parameter (SyntaxSubstitution.bvar depth) parameter) :=
  accept_rule boundPoint (by table_mem) (fun i : Fin 2 => [depth, parameter][i]) nofun nofun

private theoremₛ bound_predecessor_accept (depth parameter index) (hLt : depth < index + 1) :
    Acceptance rules (termRow 2 depth parameter (SyntaxSubstitution.bvar (index + 1))
      (treeValue (SyntaxSubstitution.bvar index))) := by
  exact accept_rule boundPredecessor (by table_mem)
    (fun i : Fin 3 => [depth, parameter, index][i]) (List.forall_mem_singleton.mpr hLt) nofun

theoremₛ bound_accept (mode depth parameter index output)
    (h : SyntaxTransform.boundValue mode depth parameter index = some output) :
    Acceptance rules (termRow mode depth parameter (SyntaxSubstitution.bvar index) output) := by
  match mode with
  | 0 =>
    cases h
    exact bound_identity_accept 0 false (by table_mem) _ _ _ nofun
  | 1 =>
    simp only [SyntaxTransform.boundValue] at h
    split at h
    · cases h
      exact bound_identity_accept 1 true (by table_mem) _ _ _ (fun _ => ‹index < depth›)
    · cases h
      balance [bound_abstract_accept, Nat.le_of_not_gt]
  | 2 =>
    simp only [SyntaxTransform.boundValue] at h
    split at h
    · cases h
      exact bound_identity_accept 2 true (by table_mem) _ _ _ (fun _ => ‹index < depth›)
    · split at h
      · subst index
        cases h
        exact bound_point_accept _ _
      · cases h
        cases index with
        | zero => exfalso; omega
        | succ index => exact bound_predecessor_accept _ _ _ (by omega)
  | 3 =>
    cases h
    exact bound_identity_accept 3 false (by table_mem) _ _ _ nofun
  | _ + 4 => cases h

theoremₛ free_accept (mode depth parameter index output)
    (h : SyntaxTransform.freeValue mode depth parameter index = some output) :
    Acceptance rules (termRow mode depth parameter (SyntaxSubstitution.fvar index) output) := by
  match mode with
  | 0 =>
    cases h
    exact accept_rule freeWeaken (by table_mem) (fun i : Fin 3 => [depth, parameter, index][i]) nofun nofun
  | 1 =>
    cases index with
    | zero =>
      cases h
      exact accept_rule freeAbstractHead (by table_mem) (fun i : Fin 2 => [depth, parameter][i]) nofun nofun
    | succ index =>
      cases h
      exact accept_rule freeAbstractTail (by table_mem) (fun i : Fin 3 => [depth, parameter, index][i]) nofun nofun
  | 2 =>
    cases h
    exact accept_rule freeIdentity (by table_mem) (fun i : Fin 3 => [depth, parameter, index][i]) nofun nofun
  | 3 =>
    exact accept_rule freeReplace (by table_mem)
      (fun i : Fin 4 => [depth, parameter, index, output][i]) nofun
      (List.forall_mem_singleton.mpr (lookup_accept parameter index output h))
  | _ + 4 => cases h

private theoremₛ application_accept (kind mode depth parameter symbol : Nat) (input : List Tree) (output)
    (hRule : application kind ∈ rules)
    (hArgs : Acceptance rules (argumentRow mode depth parameter input output)) :
    Acceptance rules (nodeValue kind [mode, depth, parameter, treeValue (.node 2 (.node symbol [] :: input)),
      ProofCode.godel_pair_value 2 (ProofCode.godel_pair_value 1 (ProofCode.godel_pair_value (nodeValue symbol []) output) + 1) + 1]) := by
  have h := accept_rule (application kind) hRule
    (fun i : Fin 6 => [mode, depth, parameter, symbol, listValue (input.map treeValue), output][i])
    nofun (List.forall_mem_singleton.mpr hArgs)
  simpa only [application, row, rawNode, cons, Expr.node_eval, Expr.eval, List.map_cons, List.map_nil,
    treeValue_node, nodeValue, listValue] using! h

mutual
theoremₛ term_accept (mode depth parameter) : (input : Tree) → (output : Nat) →
    SyntaxTransform.term mode depth parameter input = some output →
    Acceptance rules (termRow mode depth parameter input output)
  | .node k xs, output, h => by
    match k with
    | 0 =>
      rcases xs with _ | ⟨⟨i, _ | _⟩, _ | _⟩ <;> try contradiction
      balance [bound_accept]
    | 1 =>
      rcases xs with _ | ⟨⟨i, _ | _⟩, _ | _⟩ <;> try contradiction
      balance [free_accept]
    | 2 =>
      rcases xs with _ | ⟨⟨i, _ | _⟩, args⟩ <;> try contradiction
      obtain_dep ⟨out, hArgs, hOut⟩ := Option.bind_eq_some_iff.mp h
      cases hOut
      exact application_accept 1 _ _ _ _ _ _ (by table_mem) (arguments_accept _ _ _ args out hArgs)
    | _ + 3 => cases h
termination_by structural input => input

theoremₛ arguments_accept (mode depth parameter) : (input : List Tree) → (output : Nat) →
    SyntaxTransform.arguments mode depth parameter input = some output →
    Acceptance rules (argumentRow mode depth parameter input output)
  | [] , output, h => by
    simp only [SyntaxTransform.arguments] at h
    split at h
    · cases h
      exact accept_rule nilArguments (by table_mem) (fun i : Fin 3 => [mode, depth, parameter][i])
        (List.forall_mem_singleton.mpr ‹mode < 4›) nofun
    · cases h
  | first :: rest, output, h => by
    simp only [SyntaxTransform.arguments] at h
    obtain_dep ⟨firstOut, hFirst, hRemaining⟩ := Option.bind_eq_some_iff.mp h
    obtain_dep ⟨restOut, hRest, hOut⟩ := Option.bind_eq_some_iff.mp hRemaining
    cases hOut
    exact accept_rule consArguments (by table_mem)
      (fun i : Fin 7 => [mode, depth, parameter, treeValue first, listValue (rest.map treeValue), firstOut, restOut][i])
      nofun (List.forall_mem_cons.mpr ⟨term_accept _ _ _ _ _ hFirst,
        List.forall_mem_singleton.mpr (arguments_accept _ _ _ _ _ hRest)⟩)
termination_by structural input => input
end


private theoremₛ constant_accept (tag mode depth parameter : Nat) (hRule : constant tag ∈ rules)
    (hMode : mode < 4) :
    Acceptance rules (formulaRow mode depth parameter (.node tag []) (nodeValue tag [])) := by
  exact accept_rule (constant tag) hRule (fun i : Fin 3 => [mode, depth, parameter][i])
    (List.forall_mem_singleton.mpr hMode) nofun

private theoremₛ binary_accept (tag kind mode depth parameter) (left right : Tree) (leftOut rightOut : Nat)
    (hRule : binary tag kind ∈ rules)
    (hLeft : Acceptance rules (nodeValue kind [mode, depth, parameter, treeValue left, leftOut]))
    (hRight : Acceptance rules (nodeValue kind [mode, depth, parameter, treeValue right, rightOut])) :
    Acceptance rules (formulaRow mode depth parameter (.node tag [left, right]) (nodeValue tag [leftOut, rightOut])) := by
  exact accept_rule (binary tag kind) hRule
    (fun i : Fin 7 => [mode, depth, parameter, treeValue left, treeValue right, leftOut, rightOut][i])
    nofun (List.forall_mem_cons.mpr ⟨hLeft, List.forall_mem_singleton.mpr hRight⟩)

private theoremₛ unary_accept (tag) (binder : Bool) (mode depth parameter) (input : Tree) (output)
    (hRule : unary tag binder ∈ rules)
    (hBody : Acceptance rules (formulaRow mode (if binder then depth + 1 else depth) parameter input output)) :
    Acceptance rules (formulaRow mode depth parameter (.node tag [input]) (nodeValue tag [output])) := by
  apply accept_rule (unary tag binder) hRule
    (fun i : Fin 5 => [mode, depth, parameter, treeValue input, output][i]) nofun
  cases binder <;> exact List.forall_mem_singleton.mpr hBody

theoremₛ formula_accept (mode depth parameter) : (input : Tree) → (output : Nat) →
    SyntaxTransform.formula mode depth parameter input = some output →
    Acceptance rules (formulaRow mode depth parameter input output)
  | .node k xs, output, h => by
    match k with
    | 0 | 1 =>
      cases xs with
      | cons => cases h
      | nil =>
        change (if mode < 4 then some (nodeValue _ []) else none) = some output at h
        split at h <;> cases h
        exact constant_accept _ _ _ _ (by table_mem) ‹mode < 4›
    | 2 =>
      rcases xs with _ | ⟨⟨i, _ | _⟩, args⟩ <;> try contradiction
      obtain_dep ⟨out, hArgs, hOut⟩ := Option.bind_eq_some_iff.mp h
      cases hOut
      exact application_accept 3 _ _ _ _ _ _ (by table_mem) (arguments_accept _ _ _ args out hArgs)
    | 3 =>
      rcases xs with _ | ⟨l, _ | ⟨r, _ | _⟩⟩ <;> try contradiction
      obtain_dep ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain_dep ⟨y, hy, he⟩ := Option.bind_eq_some_iff.mp h
      cases he
      exact binary_accept 3 1 _ _ _ l r x y (by table_mem)
        (term_accept _ _ _ l x hx) (term_accept _ _ _ r y hy)
    | 4 =>
      rcases xs with _ | ⟨p, _ | _⟩ <;> try contradiction
      obtain_dep ⟨x, hx, he⟩ := Option.bind_eq_some_iff.mp h
      cases he
      exact unary_accept 4 false _ _ _ p x (by table_mem) (formula_accept _ _ _ p x hx)
    | 5 | 6 | 7 | 8 =>
      rcases xs with _ | ⟨l, _ | ⟨r, _ | _⟩⟩ <;> try contradiction
      obtain_dep ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain_dep ⟨y, hy, he⟩ := Option.bind_eq_some_iff.mp h
      cases he
      exact binary_accept _ 3 _ _ _ l r x y (by table_mem)
        (formula_accept _ _ _ l x hx) (formula_accept _ _ _ r y hy)
    | 9 | 10 =>
      rcases xs with _ | ⟨p, _ | _⟩ <;> try contradiction
      obtain_dep ⟨x, hx, he⟩ := Option.bind_eq_some_iff.mp h
      cases he
      exact unary_accept _ true _ _ _ p x (by table_mem) (formula_accept _ _ _ p x hx)
    | _ + 11 => cases h
termination_by structural input => input

/-- 成功的独立变换计算总能被固定有限图接受。 -/
theoremₛ checked_complete (mode depth parameter input output)
    (h : SyntaxTransform.formula mode depth parameter input = some output) :
    checked mode depth parameter (treeValue input) output = true :=
  acceptance_check rules rank descending _ (formula_accept mode depth parameter input output h)

end YesMetaZFC.Automation.ObjectSyntaxTransform
