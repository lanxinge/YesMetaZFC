import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectPacketToken

section _merged_0_ObjectPacketTree
/-! # 任意有限树与子树列表的传输前缀证书 -/
namespace YesMetaZFC.Automation.ObjectPacket
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem ProofT NatPacket IntrinsicQuotation ProofCode
open ObjectHorn
set_option autoImplicit false

noncomputable def forestCode (input : List Tree) : Nat := listValue (input.map treeValue)

theorem tree_code (tag : Nat) (children : List Tree) :
    treeValue (.node tag children) = godel_pair_value tag (forestCode children) + 1 := treeValue_node _ _

theorem forestCode_cons (head : Tree) (rest : List Tree) :
    forestCode (head :: rest) = godel_pair_value 1 (godel_pair_value (treeValue head) (forestCode rest)) + 1 := rfl

theorem forest_head_le (head : Tree) (rest : List Tree) : treeValue head ≤ forestCode (head :: rest) :=
  list_field_le List.mem_cons_self

theorem forest_tail_code_le (head : Tree) (rest : List Tree) : forestCode rest ≤ forestCode (head :: rest) :=
  Nat.le_trans (right_le_godel_pair_value _ _)
    (Nat.le_trans (right_le_godel_pair_value _ _) (Nat.le_succ _))

theorem tree_rule_accept (tag : Nat) (children : List Tree) (tail : Nat)
    (hForest : Acceptance rules (nodeValue 4 [forestCode children, children.length, tail, forest children tail])) :
    Acceptance rules (nodeValue 3 [treeValue (.node tag children), tail, tree (.node tag children) tail]) := by
  let mid := forest children tail
  let payload := token children.length mid
  let output := token tag payload
  let root := nodeValue 3 [godel_pair_value tag (forestCode children) + 1, tail, output]
  have hInput : godel_pair_value tag (forestCode children) + 1 ≤ root := field_le 3 (by simp)
  have hTag : tag ≤ root := Nat.le_trans (left_le_godel_pair_value _ _) (Nat.le_trans (Nat.le_succ _) hInput)
  have hChildren : forestCode children ≤ root := Nat.le_trans (right_le_godel_pair_value _ _) (Nat.le_trans (Nat.le_succ _) hInput)
  have hTail : tail ≤ root := field_le 3 (by simp)
  have hOut : output ≤ root := field_le 3 (by simp)
  have hPayload : payload ≤ root := Nat.le_trans (token_tail_le tag payload) hOut
  have hCount : children.length ≤ root := Nat.le_trans (token_number_le _ _) hPayload
  have hMid : mid ≤ root := Nat.le_trans (token_tail_le _ _) hPayload
  have h := Acceptance.of_rule (rules := rules) treeRule (by simp [rules])
    (fun i : Fin 7 => [tag, forestCode children, tail, output, children.length, mid, payload][i])
    (by
      change ∀ i : Fin 7, [tag, forestCode children, tail, output, children.length, mid, payload][i] ≤ root
      apply list_bounds [tag, forestCode children, tail, output, children.length, mid, payload] root
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by intro guard h; exact False.elim (List.not_mem_nil h))
    (by
      intro premise hPremise
      dsimp only [treeRule] at hPremise
      rcases List.mem_cons.mp hPremise with rfl | hPremise
      · exact hForest
      · rcases List.mem_cons.mp hPremise with rfl | hPremise
        · exact token_accept children.length mid
        · have hPremise := List.mem_singleton.mp hPremise
          subst premise
          exact token_accept tag payload)
  rw [tree_code, tree_node]
  exact h

theorem forest_nil_accept (tail : Nat) : Acceptance rules (nodeValue 4 [forestCode [] , 0, tail, tail]) :=
  accept_head forestNil (by simp [rules]) (fun _ => tail) (by decide)
    (by intro guard h; exact False.elim (List.not_mem_nil h))
    (by intro premise h; exact False.elim (List.not_mem_nil h))

theorem forest_cons_accept (head : Tree) (rest : List Tree) (tail : Nat)
    (hRest : Acceptance rules (nodeValue 4 [forestCode rest, rest.length, tail, forest rest tail]))
    (hHead : Acceptance rules (nodeValue 3 [treeValue head, forest rest tail, tree head (forest rest tail)])) :
    Acceptance rules (nodeValue 4 [forestCode (head :: rest), (head :: rest).length, tail, forest (head :: rest) tail]) := by
  let mid := forest rest tail
  let output := tree head mid
  let root := nodeValue 4 [forestCode (head :: rest), rest.length + 1, tail, output]
  have hInput : forestCode (head :: rest) ≤ root := field_le 4 (by simp)
  have hHeadCode : treeValue head ≤ root := Nat.le_trans (forest_head_le head rest) hInput
  have hRestCode : forestCode rest ≤ root := Nat.le_trans (forest_tail_code_le head rest) hInput
  have hCount : rest.length ≤ root := Nat.le_trans (Nat.le_succ _) (field_le 4 (by simp))
  have hTail : tail ≤ root := field_le 4 (by simp)
  have hOut : output ≤ root := field_le 4 (by simp)
  have hMid : mid ≤ root := Nat.le_trans (tree_tail_le head mid) hOut
  have h := Acceptance.of_rule (rules := rules) forestCons (by simp [rules])
    (fun i : Fin 6 => [treeValue head, forestCode rest, rest.length, tail, output, mid][i])
    (by
      change ∀ i : Fin 6, [treeValue head, forestCode rest, rest.length, tail, output, mid][i] ≤ root
      apply list_bounds [treeValue head, forestCode rest, rest.length, tail, output, mid] root
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by intro guard h; exact False.elim (List.not_mem_nil h))
    (by
      intro premise hPremise
      dsimp only [forestCons] at hPremise
      rcases List.mem_cons.mp hPremise with rfl | hPremise
      · exact hRest
      · have hPremise := List.mem_singleton.mp hPremise
        subst premise
        exact hHead)
  rw [forest_cons]
  exact h

mutual
theorem tree_accept (input : Tree) (tail : Nat) :
    Acceptance rules (nodeValue 3 [treeValue input, tail, tree input tail]) := by
  cases input with
  | node tag children => exact tree_rule_accept tag children tail (forest_accept children tail)
termination_by sizeOf input

theorem forest_accept (input : List Tree) (tail : Nat) :
    Acceptance rules (nodeValue 4 [forestCode input, input.length, tail, forest input tail]) := by
  cases input with
  | nil => exact forest_nil_accept tail
  | cons head rest =>
    exact forest_cons_accept head rest tail (forest_accept rest tail) (tree_accept head (forest rest tail))
termination_by sizeOf input
end

end YesMetaZFC.Automation.ObjectPacket
end _merged_0_ObjectPacketTree

section _merged_1_ObjectPacketReject
/-! # 树与子树列表对任意错误传输前缀的拒绝证书 -/
namespace YesMetaZFC.Automation.ObjectPacket
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem ProofT NatPacket IntrinsicQuotation ProofCode
open ObjectHorn
set_option autoImplicit false

mutual
theorem tree_reject (input : Tree) (tail output : Nat) (hBad : tree input tail ≠ output) :
    Rejection rules (nodeValue 3 [treeValue input, tail, output]) := by
  cases input with
  | node tag children =>
    apply Rejection.of_tagged heads_tagged 3 [treeValue (.node tag children), tail, output]
    intro rule hRule values _ hHead _
    rw [rulesFor_three] at hRule
    have hRule := List.mem_singleton.mp hRule
    subst rule
    dsimp only [treeRule] at values hHead ⊢
    have h := ((nodeValue_eq_iff 3 3 [treeValue (.node tag children), tail, output]
      [godel_pair_value (values 0) (values 1) + 1, values 2, values 3]).mp hHead).2
    simp only [List.cons.injEq, and_true] at h
    have hCode := h.1
    rw [tree_code] at hCode
    have hData := godel_pair_value_eq_iff.mp (Nat.add_right_cancel hCode)
    by_cases hForest : values 4 = children.length ∧ forest children (values 2) = values 5
    · by_cases hToken : token (values 4) (values 5) = values 6
      · refine ⟨node (n := 7) 2 [.var 0, .var 6, .var 3] ,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
        apply token_reject
        intro hGood
        apply hBad
        rw [tree_node, hData.1, h.2.1, h.2.2, ← hForest.1, hForest.2, hToken]
        exact hGood
      · refine ⟨node (n := 7) 2 [.var 4, .var 5, .var 6] , List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        exact token_reject _ _ _ hToken
    · refine ⟨node (n := 7) 4 [.var 1, .var 4, .var 2, .var 5] , List.mem_cons_self, ?_⟩
      change Rejection rules (nodeValue 4 [values 1, values 4, values 2, values 5])
      rw [← hData.2]
      exact forest_reject children _ _ _ hForest
termination_by sizeOf input

theorem forest_reject (input : List Tree) (count tail output : Nat)
    (hBad : ¬ (count = input.length ∧ forest input tail = output)) :
    Rejection rules (nodeValue 4 [forestCode input, count, tail, output]) := by
  apply Rejection.of_tagged heads_tagged 4 [forestCode input, count, tail, output]
  intro rule hRule values _ hHead _
  rw [rulesFor_four] at hRule
  rcases List.mem_cons.mp hRule with rfl | hRule
  · dsimp only [forestNil] at values hHead ⊢
    have h := ((nodeValue_eq_iff 4 4 [forestCode input, count, tail, output]
      [listValue [] , 0, values 0, values 0]).mp hHead).2
    simp only [List.cons.injEq, and_true] at h
    cases input with
    | nil => exact False.elim (hBad ⟨h.2.1, h.2.2.1.trans h.2.2.2.symm⟩)
    | cons head rest =>
      have hCode := h.1
      have hTag := (godel_pair_value_eq_iff.mp (Nat.add_right_cancel hCode)).1
      cases hTag
  · have hRule := List.mem_singleton.mp hRule
    subst rule
    dsimp only [forestCons] at values hHead ⊢
    have h := ((nodeValue_eq_iff 4 4 [forestCode input, count, tail, output]
      [godel_pair_value 1 (godel_pair_value (values 0) (values 1)) + 1,
        values 2 + 1, values 3, values 4]).mp hHead).2
    simp only [List.cons.injEq, and_true] at h
    cases input with
    | nil =>
      have hCode := h.1
      have hTag := (godel_pair_value_eq_iff.mp (Nat.add_right_cancel hCode)).1
      cases hTag
    | cons head rest =>
      have hCode := h.1
      have hData := godel_pair_value_eq_iff.mp
        (godel_pair_value_eq_iff.mp (Nat.add_right_cancel hCode)).2
      by_cases hRest : values 2 = rest.length ∧ forest rest (values 3) = values 5
      · refine ⟨node (n := 6) 3 [.var 0, .var 5, .var 4] , List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        change Rejection rules (nodeValue 3 [values 0, values 5, values 4])
        rw [← hData.1]
        apply tree_reject head
        intro hGood
        apply hBad
        constructor
        · simpa only [List.length_cons, hRest.1] using h.2.1
        · rw [forest_cons, h.2.2.1, h.2.2.2, hRest.2]
          exact hGood
      · refine ⟨node (n := 6) 4 [.var 1, .var 2, .var 3, .var 5] , List.mem_cons_self, ?_⟩
        change Rejection rules (nodeValue 4 [values 1, values 2, values 3, values 5])
        rw [← hData.2]
        exact forest_reject rest _ _ _ hRest
termination_by sizeOf input
end

end YesMetaZFC.Automation.ObjectPacket
end _merged_1_ObjectPacketReject
