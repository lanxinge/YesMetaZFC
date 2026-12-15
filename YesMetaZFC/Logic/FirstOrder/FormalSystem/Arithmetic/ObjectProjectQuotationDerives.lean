import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectProjectQuotationAccept

/-! # quotation 转换对任意自然数输出的拒绝证书 -/
namespace YesMetaZFC.Automation.ObjectProjectQuotation
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem ProofT NatPacket IntrinsicQuotation ProofCode
open ObjectHorn
open SyntaxEncode (read_m)
set_option autoImplicit false

private theoremₛ unary_result (tag : Nat) (body : Tree) (out : Nat)
    (hTag : tag = 4 ∨ tag = 9 ∨ tag = 10) (hBody : (run body).map treeValue = some out) :
    (run (.node tag [body])).map treeValue = some (nodeValue tag [out]) := by
  obtain ⟨decoded, hRun, rfl⟩ := Option.map_eq_some_iff.mp hBody
  refine Option.map_eq_some_iff.mpr ⟨.node tag [decoded] , ?_, rfl⟩
  rcases hTag with rfl | rfl | rfl
  all_goals exact read_m hRun rfl

private theoremₛ binary_result (tag) (left right : Tree) (a b : Nat)
    (hTag : tag = 5 ∨ tag = 6 ∨ tag = 7 ∨ tag = 8)
    (hLeft : (run left).map treeValue = some a) (hRight : (run right).map treeValue = some b) :
    (run (.node tag [left, right])).map treeValue = some (nodeValue tag [a, b]) := by
  obtain ⟨decodedLeft, hLeftRun, rfl⟩ := Option.map_eq_some_iff.mp hLeft
  obtain ⟨decodedRight, hRightRun, rfl⟩ := Option.map_eq_some_iff.mp hRight
  refine Option.map_eq_some_iff.mpr ⟨.node tag [decodedLeft, decodedRight] , ?_, rfl⟩
  rcases hTag with rfl | rfl | rfl | rfl
  all_goals
    balance [read_m, Eq.refl]

private theoremₛ unary_matched (tag) (input : Tree) (output : Nat) (values : Fin 2 → Nat)
    (hTag : tag = 4 ∨ tag = 9 ∨ tag = 10)
    (hHead : row input output = nodeValue 0 [nodeValue tag [values 0] , nodeValue tag [values 1]])
    (hBad : (run input).map treeValue ≠ some output)
    (ih : ∀ child out, sizeOf child < sizeOf input → (run child).map treeValue ≠ some out →
      Rejection rules (row child out)) :
    ∃ premise, premise ∈ (unaryRule tag).premises ∧ Rejection rules (premise.eval values) := by
  simp [row] at hHead
  obtain ⟨body, rfl, he⟩ := treeValue_node_one hHead.1
  refine ⟨_, List.mem_cons_self, ?_⟩
  change Rejection rules (nodeValue 0 [values 0, values 1])
  rw [← he]
  apply ih body _ (by simp; omega)
  rw [hHead.2] at hBad
  exact fun h => hBad (unary_result tag body _ hTag h)

private theoremₛ binary_matched (tag input output) (values : Fin 4 → Nat)
    (hTag : tag = 5 ∨ tag = 6 ∨ tag = 7 ∨ tag = 8)
    (hHead : row input output = nodeValue 0
      [nodeValue tag [values 0, values 1] , nodeValue tag [values 2, values 3]])
    (hBad ih) :
    ∃ premise, premise ∈ (binaryRule tag).premises ∧ Rejection rules (premise.eval values) := by
  simp [row] at hHead
  obtain ⟨left, right, rfl, hLeft, hRight⟩ := treeValue_node_two hHead.1
  by_cases hRunLeft : (run left).map treeValue = some (values 2)
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    change Rejection rules (nodeValue 0 [values 1, values 3])
    rw [← hRight]
    apply ih right _ (by simp; omega)
    rw [hHead.2] at hBad
    exact fun h => hBad (binary_result tag left right _ _ hTag hRunLeft h)
  · refine ⟨_, List.mem_cons_self, ?_⟩
    change Rejection rules (nodeValue 0 [values 0, values 2])
    rw [← hLeft]
    exact ih left _ (by simp; omega) hRunLeft

private theoremₛ atom_matched (tag input output) (values : Fin 1 → Nat)
    (hTag : tag = 2 ∨ tag = 3 ∨ tag = 11)
    (hHead : row input output = (atomRule tag).head.eval values) :
    (run input).map treeValue = some output := by
  have h := ((nodeValue_eq_iff 0 0 [treeValue input, output]
    [godel_pair_value tag (values 0) + 1, (atomExpr tag (.var (0 : Fin 1))).eval values]).mp hHead).2
  simp only [List.cons.injEq, and_true] at h
  cases input with
  | node actual children =>
    have hCode := h.1
    rw [treeValue_node] at hCode
    have hData := godel_pair_value_eq_iff.mp (Nat.add_right_cancel hCode)
    rcases hData with ⟨rfl, hFields⟩
    have hOut : treeValue (atom actual children) = output := by
      rw [atom_value, h.2]
      congr 1
      exact funext (Fin.forall_fin_one.mpr hFields)
    rcases hTag with rfl | rfl | rfl
    all_goals exact congrArg some hOut

theoremₛ run_reject (input output hBad) :
    Rejection rules (row input output) := by
  refine_balance [Rejection.of_tagged heads_tagged]
  intro rule hRule values _ hHead _
  have ih : ∀ child out, sizeOf child < sizeOf input → (run child).map treeValue ≠ some out →
      Rejection rules (row child out) := by
    intro child out _ hChild
    balance [run_reject]
  rw [rulesFor_zero] at hRule
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hRule
  rcases hRule with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [constantRule, atomRule, unaryRule, binaryRule] at values hHead ⊢
  · simp [node, Expr.eval] at hHead
    exact False.elim (hBad (by rw [treeValue_node_zero hHead.1, hHead.2]; rfl))
  · simp [node, Expr.eval] at hHead
    exact False.elim (hBad (by rw [treeValue_node_zero hHead.1, hHead.2]; rfl))
  · exact False.elim (hBad (atom_matched 2 input output values (by simp) hHead))
  · exact False.elim (hBad (atom_matched 3 input output values (by simp) hHead))
  · balance [unary_matched 4 (hTag := by simp)]
  · balance [binary_matched 5 (hTag := by simp)]
  · balance [binary_matched 6 (hTag := by simp)]
  · balance [binary_matched 7 (hTag := by simp)]
  · balance [binary_matched 8 (hTag := by simp)]
  · balance [unary_matched 9 (hTag := by simp)]
  · balance [unary_matched 10 (hTag := by simp)]
  · exact False.elim (hBad (atom_matched 11 input output values (by simp) hHead))
termination_by sizeOf input

end YesMetaZFC.Automation.ObjectProjectQuotation

/-! # 固定 quotation 转换图的普通正负推导 -/
namespace YesMetaZFC.Automation.ObjectProjectQuotation
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding NatPacket IntrinsicQuotation
open ObjectHorn
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

theoremₛ positive {T} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    (input output : Tree) (h : run input = some output) :
    Derives T [] (condition (numₘ(treeValue input)) (numₘ(treeValue output) : Code)) := by
  exact ObjectHorn.node_positive C S hPower hInfinity 0 [treeValue input, treeValue output]
    (run_accept input output h)

theoremₛ negative .. (C) (A : ArithmeticSupport T)
    (input) (output : Nat) (h : (run input).map treeValue ≠ some output) :
    Derives T [] (¬ₘ condition (numₘ(treeValue input)) (numₘ(output) : Code)) :=
  ObjectHorn.node_negative C A 0 [treeValue input, output]
    (run_reject input output h)

theoremₛ positive_at_tree .. (C S hPower hInfinity input output h) :
    Derives T [] (condition (IntrinsicQuotation.tree input) (IntrinsicQuotation.tree output)) :=
  ObjectHorn.transport rules (node_congr 0
    (.cons (.eq_symm (tree_evaluate C input))
      (.cons (.eq_symm (tree_evaluate C output)) .nil)))
    (positive C S hPower hInfinity input output h)

end YesMetaZFC.Automation.ObjectProjectQuotation
