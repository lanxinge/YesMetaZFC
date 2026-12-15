import YesMetaZFC.Tactic.TableMem
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.IntrinsicQuotationDecode
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectPacketToken

/-! # 任意有限树与子树列表的传输前缀证书 -/
namespace YesMetaZFC.Automation.ObjectPacket
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem ProofT NatPacket IntrinsicQuotation ProofCode
open ObjectHorn
set_option autoImplicit false

noncomputable def forestCode (input : List Tree) : Nat := listValue (input.map treeValue)

theoremₛ tree_code (tag : Nat) (children : List Tree) :
    treeValue (.node tag children) = godel_pair_value tag (forestCode children) + 1 := treeValue_node _ _

theoremₛ forestCode_cons (head : Tree) (rest : List Tree) :
    forestCode (head :: rest) = godel_pair_value 1 (godel_pair_value (treeValue head) (forestCode rest)) + 1 := rfl

theoremₛ forest_head_le (head rest) : treeValue head ≤ forestCode (head :: rest) :=
  list_field_le List.mem_cons_self

theoremₛ forest_tail_code_le (head rest) : forestCode rest ≤ forestCode (head :: rest) :=
  Nat.le_trans (right_le_godel_pair_value _ _)
    (Nat.le_trans (right_le_godel_pair_value _ _) (Nat.le_succ _))

theoremₛ tree_rule_accept (tag children) (tail : Nat)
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
  have hPayload : payload ≤ root := by balance [Nat.le_trans, token_tail_le]
  have hCount : children.length ≤ root := by balance [Nat.le_trans, token_number_le]
  have hMid : mid ≤ root := by balance [Nat.le_trans, token_tail_le]
  have h := Acceptance.of_rule (rules := rules) treeRule (by table_mem)
    (fun i : Fin 7 => [tag, forestCode children, tail, output, children.length, mid, payload][i])
    (list_bounds [tag, forestCode children, tail, output, children.length, mid, payload] root (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hTag, hChildren, hTail, hOut, hCount, hMid, hPayload⟩)) nofun
    (List.forall_mem_cons.mpr ⟨hForest, List.forall_mem_cons.mpr
      ⟨token_accept children.length mid, List.forall_mem_singleton.mpr (token_accept tag payload)⟩⟩)
  rw [tree_code, tree_node]
  exact h

theoremₛ forest_nil_accept (tail) : Acceptance rules (nodeValue 4 [forestCode [] , 0, tail, tail]) :=
  accept_head forestNil (by table_mem) (fun _ => tail) (by decide)
    nofun
    nofun

theoremₛ forest_cons_accept (head rest tail)
    (hRest : Acceptance rules (nodeValue 4 [forestCode rest, rest.length, tail, forest rest tail]))
    (hHead : Acceptance rules (nodeValue 3 [treeValue head, forest rest tail, tree head (forest rest tail)])) :
    Acceptance rules (nodeValue 4 [forestCode (head :: rest), (head :: rest).length, tail, forest (head :: rest) tail]) := by
  let mid := forest rest tail
  let output := tree head mid
  let root := nodeValue 4 [forestCode (head :: rest), rest.length + 1, tail, output]
  have hInput : forestCode (head :: rest) ≤ root := field_le 4 (by simp)
  have hHeadCode : treeValue head ≤ root := by balance [Nat.le_trans, forest_head_le]
  have hRestCode : forestCode rest ≤ root := by balance [Nat.le_trans, forest_tail_code_le]
  have hCount : rest.length ≤ root := Nat.le_trans (Nat.le_succ _) (field_le 4 (by simp))
  have hTail : tail ≤ root := field_le 4 (by simp)
  have hOut : output ≤ root := field_le 4 (by simp)
  have hMid : mid ≤ root := by balance [Nat.le_trans, tree_tail_le]
  have h := Acceptance.of_rule (rules := rules) forestCons (by table_mem)
    (fun i : Fin 6 => [treeValue head, forestCode rest, rest.length, tail, output, mid][i])
    (list_bounds [treeValue head, forestCode rest, rest.length, tail, output, mid] root (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hHeadCode, hRestCode, hCount, hTail, hOut, hMid⟩)) nofun
    (List.forall_mem_cons.mpr ⟨hRest, List.forall_mem_singleton.mpr hHead⟩)
  rw [forest_cons]
  exact h

mutual
theoremₛ tree_accept (input : Tree) (tail) :
    Acceptance rules (nodeValue 3 [treeValue input, tail, tree input tail]) := by
  cases input with
  | node tag children => balance [tree_rule_accept, forest_accept]
termination_by sizeOf input

theoremₛ forest_accept (input : List Tree) (tail) :
    Acceptance rules (nodeValue 4 [forestCode input, input.length, tail, forest input tail]) := by
  cases input with
  | nil => exact forest_nil_accept tail
  | cons head rest =>
    balance [forest_cons_accept, (forest_accept rest tail), (tree_accept head (forest rest tail))]
termination_by sizeOf input
end

/-! ## 按原始数码下降的拒绝证书

给定码不必来自树。归纳命题排除所有能同时解释该码和输出的输入，
因此同一次归纳既处理非规范码，也处理合法输入的错误输出。
-/
theorem reject_prefix (code : Nat) :
    (∀ tail output, (∀ x : Tree, treeValue x = code → tree x tail ≠ output) →
      Rejection rules (nodeValue 3 [code, tail, output])) ∧
    (∀ count tail output, (∀ xs : List Tree, forestCode xs = code →
      ¬ (count = xs.length ∧ forest xs tail = output)) →
      Rejection rules (nodeValue 4 [code, count, tail, output])) := by
  induction code using Nat.strongRecOn with
  | ind code ih =>
    constructor
    · intro tail output bad
      apply Rejection.of_tagged heads_tagged
      intro r hr v _ he _
      rw [rulesFor_three, List.mem_singleton] at hr
      subst r
      dsimp only [treeRule] at v he ⊢
      simp only [node, rawNode, Expr.node_eval, List.map_cons, List.map_nil, Expr.eval,
        nodeValue_eq_iff, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      -- 外层依次读出标签和子树个数。两个前缀都正确时，失败只能在子树列。
      by_cases ht : token (v 0) (v 6) = v 3
      · by_cases hn : token (v 4) (v 5) = v 6
        · refine ⟨_, List.mem_cons_self, ?_⟩
          apply (ih (v 1) (Nat.lt_succ_of_le (right_le_godel_pair_value _ _))).2 (v 4) (v 2) (v 5)
          rintro xs hx ⟨hc, hf⟩
          apply bad (.node (v 0) xs) (by rw [tree_code, hx])
          rw [tree_node, ← hc, hf, hn, ht]
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, token_reject _ _ _ hn⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          token_reject _ _ _ ht⟩
    · intro count tail output bad
      apply Rejection.of_tagged heads_tagged
      intro r hr v _ he _
      rw [rulesFor_four] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · dsimp only [forestNil] at v he
        have h := ((nodeValue_eq_iff 4 4 [code, count, tail, output]
          [listValue [] , 0, v 0, v 0]).mp he).2
        simp only [List.cons.injEq, and_true] at h
        exact False.elim (bad [] h.1.symm ⟨h.2.1, h.2.2.1.trans h.2.2.2.symm⟩)
      · dsimp only [forestCons] at v he ⊢
        simp only [node, cons, Expr.node_eval, List.map_cons, List.map_nil, Expr.eval,
          nodeValue_eq_iff, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        have hp := Nat.lt_succ_of_le (right_le_godel_pair_value 1 (godel_pair_value (v 0) (v 1)))
        -- 只在首项解码成功且生成正确前缀时，继续反驳余列。
        by_cases h : (decodeTree (v 0)).map (fun x => tree x (v 5)) = some (v 4)
        · obtain ⟨x, hx, ht⟩ := Option.map_eq_some_iff.mp h
          refine ⟨_, List.mem_cons_self, ?_⟩
          apply (ih (v 1) (Nat.lt_of_le_of_lt (right_le_godel_pair_value _ _) hp)).2
            (v 2) (v 3) (v 5)
          rintro xs hs ⟨hc, hf⟩
          apply bad (x :: xs) (by rw [forestCode_cons, treeValue_of_decode hx, hs])
          exact ⟨congrArg Nat.succ hc, by rw [forest_cons, hf, ht]⟩
        · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          apply (ih (v 0) (Nat.lt_of_le_of_lt (left_le_godel_pair_value _ _) hp)).1 (v 5) (v 4)
          intro x hx ht
          exact h (by rw [← hx, decode_treeValue, Option.map_some, ht])

theoremₛ tree_reject (input : Tree) (tail output : Nat) (hBad : tree input tail ≠ output) :
    Rejection rules (nodeValue 3 [treeValue input, tail, output]) := by
  apply (reject_prefix _).1
  intro x hx
  rwa [treeValue_injective hx]

theoremₛ forest_reject (input : List Tree) (count tail output : Nat)
    (hBad : ¬ (count = input.length ∧ forest input tail = output)) :
    Rejection rules (nodeValue 4 [forestCode input, count, tail, output]) := by
  apply (reject_prefix _).2
  intro xs hx
  have he : xs = input := by simpa [forestCode] using congrArg decodeForest hx
  rwa [he]

end YesMetaZFC.Automation.ObjectPacket
