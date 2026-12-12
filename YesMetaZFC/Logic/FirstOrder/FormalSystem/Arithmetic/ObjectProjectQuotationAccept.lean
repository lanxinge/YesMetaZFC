import YesMetaZFC.Tactic.TableMem
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectProjectQuotation

/-! # quotation 转换的有限接受证书 -/
namespace YesMetaZFC.Automation.ObjectProjectQuotation
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem ProofT NatPacket IntrinsicQuotation
open ObjectHorn
set_option autoImplicit false

noncomputable def row (input : Tree) (output : Nat) : Nat := nodeValue 0 [treeValue input, output]

theorem constant_accept (tag : Nat) (hRule : constantRule tag ∈ rules) :
    Acceptance rules (row (.node tag []) (treeValue (.node tag []))) := by
  exact accept_rule (constantRule tag) hRule Fin.elim0
    (by intro premise h; cases h)

theorem atom_accept (tag : Nat) (children : List Tree) (hRule : atomRule tag ∈ rules) :
    Acceptance rules (row (.node tag children) (treeValue (atom tag children))) := by
  have h := accept_rule (atomRule tag) hRule (fun _ => listValue (children.map treeValue))
    (by intro premise h; cases h)
  simpa only [row, atomRule, node, rawNode, Expr.node_eval, Expr.eval, List.map_cons,
    List.map_nil, treeValue_node, atom_value, nodeValue] using h

theorem unary_accept (tag : Nat) (input output : Tree) (hRule : unaryRule tag ∈ rules)
    (hBody : Acceptance rules (row input (treeValue output))) :
    Acceptance rules (row (.node tag [input]) (treeValue (.node tag [output]))) := by
  have h := accept_rule (unaryRule tag) hRule
    (fun i : Fin 2 => if i.val = 0 then treeValue input else treeValue output)
    (by
      intro premise h
      have h := List.mem_singleton.mp h
      subst premise
      exact hBody)
  exact h

theorem binary_accept (tag : Nat) (left right a b : Tree) (hRule : binaryRule tag ∈ rules)
    (hLeft : Acceptance rules (row left (treeValue a)))
    (hRight : Acceptance rules (row right (treeValue b))) :
    Acceptance rules (row (.node tag [left, right]) (treeValue (.node tag [a, b]))) := by
  have h := accept_rule (binaryRule tag) hRule
    (fun i : Fin 4 => [treeValue left, treeValue right, treeValue a, treeValue b][i])
    (by
      intro premise h
      dsimp only [binaryRule] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact hLeft
      · have h := List.mem_singleton.mp h
        subst premise
        exact hRight)
  exact h

/-- 对转换成功的输入和输出同步归纳。每个分支只携带对应规则及子树上的归纳假设。 -/
theorem run_induct (P : Tree → Tree → Prop)
    (hc : ∀ k, constantRule k ∈ rules → P (.node k []) (.node k []))
    (ha : ∀ k xs, atomRule k ∈ rules → P (.node k xs) (atom k xs))
    (hu : ∀ k p x, unaryRule k ∈ rules → P p x → P (.node k [p]) (.node k [x]))
    (hb : ∀ k l r x y, binaryRule k ∈ rules → P l x → P r y → P (.node k [l, r]) (.node k [x, y])) :
    ∀ input output, run input = some output → P input output := go
where
  go (input : Tree) : ∀ output, run input = some output → P input output := by
    intro output h
    obtain ⟨k, xs⟩ := input
    match k with
    | 0 | 1 =>
      cases xs <;> cases h
      exact hc _ (by table_mem)
    | 2 | 3 | 11 =>
      cases h
      exact ha _ _ (by table_mem)
    | 4 | 9 | 10 =>
      rcases xs with _ | ⟨p, _ | _⟩ <;> try contradiction
      obtain_dep ⟨x, hx, e⟩ := Option.bind_eq_some_iff.mp h
      cases e
      exact hu _ _ _ (by table_mem) (go p x hx)
    | 5 | 6 | 7 | 8 =>
      rcases xs with _ | ⟨l, _ | ⟨r, _ | _⟩⟩ <;> try contradiction
      obtain_dep ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain_dep ⟨y, hy, e⟩ := Option.bind_eq_some_iff.mp h
      cases e
      exact hb _ _ _ _ _ (by table_mem) (go l x hx) (go r y hy)
    | _ + 12 => cases h
  termination_by structural input

theorem run_accept (input : Tree) : ∀ output, run input = some output →
    Acceptance rules (row input (treeValue output)) :=
  run_induct (fun p x => Acceptance rules (row p (treeValue x)))
    constant_accept atom_accept unary_accept binary_accept input

end YesMetaZFC.Automation.ObjectProjectQuotation
