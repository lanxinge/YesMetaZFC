import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectHornCertificate

/-! # 行码表达式的结构求值与单射 -/
namespace YesMetaZFC.Automation.ObjectHorn
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding ProofCode
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def listValue : List Nat → Nat
  | [] => godel_pair_value 0 0 + 1
  | head :: tail => godel_pair_value 1 (godel_pair_value head (listValue tail)) + 1

noncomputable def nodeValue (tag : Nat) (fields : List Nat) : Nat := godel_pair_value tag (listValue fields) + 1

@[simp] theoremₛ Expr.list_term {n} {bound free}
    (fields : List (Expr n)) (env : Fin n → SetTerm bound free) :
    (Expr.list fields).term env = structural_list_code_term (fields.map (Expr.term env)) := by
  induction fields with
  | nil => rfl
  | cons head _ ih =>
      exact congrArg (fun tail => Sₘ(godel_pairₘ(numₘ(1), godel_pairₘ(head.term env, tail)))) ih

@[simp] theoremₛ Expr.node_term ..
    (tag : Nat) (fields env) :
    (Expr.node (.literal tag) fields).term env =
      IntrinsicQuotation.node tag (fields.map (Expr.term env)) := by
  exact congrArg (fun tail => Sₘ(godel_pairₘ(numₘ(tag), tail))) (Expr.list_term fields env)

@[simp] theoremₛ Expr.list_eval .. (fields) (env : Fin n → Nat) :
    (Expr.list fields).eval env = listValue (fields.map (Expr.eval env)) := by
  induction fields with
  | nil => rfl
  | cons head _ ih =>
      exact congrArg (fun tail => godel_pair_value 1 (godel_pair_value (head.eval env) tail) + 1) ih

@[simp] theoremₛ Expr.node_eval {n} (tag : Expr n) (fields env) :
    (Expr.node tag fields).eval env = nodeValue (tag.eval env) (fields.map (Expr.eval env)) := by
  exact congrArg (fun tail => godel_pair_value (tag.eval env) tail + 1) (Expr.list_eval fields env)

theoremₛ node_evaluate {T} (C : CertificateCore T) (tag) (fields : List Nat) :
    Derives T [] (IntrinsicQuotation.node tag (fields.map (fun n => (numₘ(n) : Code))) ≐ₘ numₘ(nodeValue tag fields)) := by
  simpa only [Expr.node_term, Expr.node_eval, List.map_map, Function.comp_def,
    Expr.term, Expr.eval, List.map_id'] using
    (Expr.node (.literal tag) (fields.map (Expr.literal (arity := 0)))).evaluate C Fin.elim0

theoremₛ numeral_list_evaluate {T} (C fields) :
    Derives T [] (structural_list_code_term (fields.map (fun n => (numₘ(n) : Code))) ≐ₘ numₘ(listValue fields)) := by
  simpa only [Expr.list_term, Expr.list_eval, List.map_map, Function.comp_def,
    Expr.term, Expr.eval, List.map_id'] using
    (Expr.list (fields.map (Expr.literal (arity := 0)))).evaluate C Fin.elim0

inductive FieldEqualities (T : SetTheory) {free : SetContext} (Γ : Context signature free) :
    List (SetOpenTerm free) → List (SetOpenTerm free) → Prop where
  | nil : FieldEqualities T Γ [] []
  | cons {left right : SetOpenTerm free} {lefts rights : List (SetOpenTerm free)}
      (head : Derives T Γ (left ≐ₘ right)) (tail : FieldEqualities T Γ lefts rights) :
      FieldEqualities T Γ (left :: lefts) (right :: rights)

theoremₛ list_congr {T : SetTheory} {free : SetContext} {Γ : Context signature free}
    {left right : List (SetOpenTerm free)}
    (h : FieldEqualities T Γ left right) :
    Derives T Γ (structural_list_code_term left ≐ₘ structural_list_code_term right) := by
  induction h with
  | nil => exact Metatheory.Derives.equality_refl _
  | cons hHead _ ih =>
    balance [successor_term_congr_of_equality, IntrinsicPairing.pair_congr_of_equalities,
      Metatheory.Derives.equality_refl]

theoremₛ node_congr {T} {free} {Γ}
    (tag) {left right}
    (h) :
    Derives T Γ (IntrinsicQuotation.node tag left ≐ₘ IntrinsicQuotation.node tag right) := by
  balance [successor_term_congr_of_equality, IntrinsicPairing.pair_congr_of_equalities,
    Metatheory.Derives.equality_refl, list_congr]

@[simp] theoremₛ condition_instantiateTop (rules : List Rule) {free} (point : SetOpenTerm free) :
    (condition rules (.bvar .here : SetTerm [SetSort.set] free)).instantiateTop point =
      condition rules point := by balance [ObjectTrace.condition_substituteMapped]

theoremₛ transport {T : SetTheory} (rules) {free : SetContext} {Γ : Context signature free}
    {left right : SetOpenTerm free} (hEq : Derives T Γ (left ≐ₘ right))
    (h : Derives T Γ (condition rules left)) : Derives T Γ (condition rules right) := by
  have h := FirstOrder.Derives.eq_subst (body := condition rules (.bvar .here)) hEq
    (by rw [condition_instantiateTop]; exact h)
  rwa [condition_instantiateTop] at h

theoremₛ transport_negative .. (rules) {free} {Γ}
    {left right} (hEq)
    (h : Derives T Γ (¬ₘ condition rules left)) : Derives T Γ (¬ₘ condition rules right) := by
  have h := FirstOrder.Derives.eq_subst (body := .neg (condition rules (.bvar .here))) hEq
    (by rw [Formula.instantiateTop_neg, condition_instantiateTop]; exact h)
  rwa [Formula.instantiateTop_neg, condition_instantiateTop] at h

/-! 行检查使用自然数，实例公式使用逐字段数码。两种方向都只运输一次行头等式。 -/
theorem node_positive {T : SetTheory} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    {rules : List Rule} (tag : Nat) (fields : List Nat) (h : Acceptance rules (nodeValue tag fields)) :
    Derives T [] (condition rules (IntrinsicQuotation.node tag (fields.map (fun n => (numₘ(n) : Code))))) := by
  obtain ⟨rows, hm, hc⟩ := h
  exact transport rules (.eq_symm (node_evaluate C tag fields))
    (positive C S hPower hInfinity rules _ rows hm hc)

theorem node_negative {T : SetTheory} (C : CertificateCore T) (A : ArithmeticSupport T)
    {rules : List Rule} (tag : Nat) (fields : List Nat) (h : Rejection rules (nodeValue tag fields)) :
    Derives T [] (¬ₘ condition rules (IntrinsicQuotation.node tag (fields.map (fun n => (numₘ(n) : Code))))) :=
  transport_negative rules (.eq_symm (node_evaluate C tag fields)) (negative C A h)

@[simp] theoremₛ listValue_eq_iff (left right : List Nat) :
    listValue left = listValue right ↔ left = right := by
  induction left generalizing right <;> cases right <;>
    simp [listValue, godel_pair_value_eq_iff, *]

@[simp] theoremₛ nodeValue_eq_iff (leftTag rightTag : Nat) (left right) :
    nodeValue leftTag left = nodeValue rightTag right ↔ leftTag = rightTag ∧ left = right := by
  simp [nodeValue, godel_pair_value_eq_iff]

theoremₛ listValue_cons {input} {head tail}
    (h : listValue input = godel_pair_value 1 (godel_pair_value head tail) + 1) :
    ∃ rest, input = head :: rest ∧ listValue rest = tail := by
  cases input <;> simp [listValue, godel_pair_value_eq_iff] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl⟩

@[simp] theoremₛ treeValue_node (tag) (children : List NatPacket.Tree) :
    IntrinsicQuotation.treeValue (.node tag children) =
      nodeValue tag (children.map IntrinsicQuotation.treeValue) := by
  have hForest : IntrinsicQuotation.forestValue children =
      listValue (children.map IntrinsicQuotation.treeValue) := by
    induction children with
    | nil => rfl
    | cons head _ ih =>
      exact congrArg
        (fun tail => godel_pair_value 1
          (godel_pair_value (IntrinsicQuotation.treeValue head) tail) + 1) ih
  exact congrArg (fun payload => godel_pair_value tag payload + 1) hForest

theoremₛ tree_node_zero (input : NatPacket.Tree) (tag)
    (h : IntrinsicQuotation.treeValue input = nodeValue tag []) : input = .node tag [] := by
  apply IntrinsicQuotation.treeValue_injective
  simpa using h

theoremₛ tree_node_one (input) (tag value : Nat)
    (h : IntrinsicQuotation.treeValue input = nodeValue tag [value]) :
    ∃ body, input = .node tag [body] ∧ IntrinsicQuotation.treeValue body = value := by
  obtain ⟨k, xs⟩ := input
  obtain ⟨rfl, hxs⟩ := nodeValue_eq_iff _ _ _ _ |>.mp ((treeValue_node k xs).symm.trans h)
  obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.mp hxs
  exact ⟨x, rfl, hx⟩

theoremₛ tree_node_two (input) (tag leftValue rightValue : Nat)
    (h : IntrinsicQuotation.treeValue input = nodeValue tag [leftValue, rightValue]) :
    ∃ left right, input = .node tag [left, right] ∧
      IntrinsicQuotation.treeValue left = leftValue ∧ IntrinsicQuotation.treeValue right = rightValue := by
  obtain ⟨k, xs⟩ := input
  obtain ⟨rfl, hxs⟩ := nodeValue_eq_iff _ _ _ _ |>.mp ((treeValue_node k xs).symm.trans h)
  obtain ⟨x, ys, rfl, hx, hy⟩ := List.map_eq_cons_iff.mp hxs
  obtain ⟨y, rfl, hRight⟩ := List.map_eq_singleton_iff.mp hy
  exact ⟨x, y, rfl, hx, hRight⟩

theoremₛ treeValue_node_zero {input} {tag}
    (h) : input = .node tag [] := tree_node_zero _ _ h

theoremₛ treeValue_node_one {input} {tag value}
    (h : IntrinsicQuotation.treeValue input = nodeValue tag [value]) :
    ∃ body, input = .node tag [body] ∧ IntrinsicQuotation.treeValue body = value := tree_node_one input tag value h

theoremₛ treeValue_node_two {input} {tag left right}
    (h : IntrinsicQuotation.treeValue input = nodeValue tag [left, right]) :
    ∃ a b, input = .node tag [a, b] ∧ IntrinsicQuotation.treeValue a = left ∧
      IntrinsicQuotation.treeValue b = right :=
  tree_node_two input tag left right h

noncomputable def Expr.tag? {n : Nat} : Expr n → Option Nat
  | .succ (.pair (.literal tag) _) => some tag
  | _ => none

theoremₛ Expr.tag_of_eval {n} (expr : Expr n) (env tag fields) (hTagged : expr.tag?.isSome)
    (hEq : nodeValue tag fields = expr.eval env) : expr.tag? = some tag := by
  cases expr with
  | literal _ | var _ | pair _ _ => cases hTagged
  | succ body =>
    cases body with
    | literal _ | var _ | succ _ => cases hTagged
    | pair left right =>
      cases left with
      | var _ | succ _ | pair _ _ => cases hTagged
      | literal actual =>
        have hTag := (godel_pair_value_eq_iff.mp (Nat.add_right_cancel hEq)).1
        exact congrArg some hTag.symm

/-- 在有限规则表上一次检查所有行头的变量覆盖，再按成员关系取出所需行。 -/
theoremₛ variables_m {rs : List Rule} {r : Rule} (hr : r ∈ rs)
    (h : rs.all (fun a => decide (∀ i, i ∈ a.head.variables)) = true) :
    ∀ i, i ∈ r.head.variables :=
  of_decide_eq_true (List.all_eq_true.mp h r hr)

/-- 用相同的成员关系读取行头标签的检查结果。 -/
theoremₛ tagged_m .. (hr)
    (h : rs.all (fun a => a.head.tag?.isSome) = true) : r.head.tag?.isSome :=
  List.all_eq_true.mp h r hr

noncomputable def rulesFor (rules : List Rule) (tag : Nat) : List Rule :=
  rules.filter (fun rule => rule.head.tag? == some tag)

theoremₛ matching_rule {rules} (hTagged : ∀ rule, rule ∈ rules → rule.head.tag?.isSome)
    {rule} (hRule : rule ∈ rules) (values : Fin rule.arity → Nat) (tag fields)
    (hHead : nodeValue tag fields = rule.head.eval values) : rule ∈ rulesFor rules tag := by
  exact List.mem_filter.mpr ⟨hRule, beq_iff_eq.mpr
    (rule.head.tag_of_eval values tag fields (hTagged rule hRule) hHead)⟩

theoremₛ Rejection.of_tagged {rules}
    (hTagged tag fields)
    (reject : ∀ rule, rule ∈ rulesFor rules tag → ∀ values : Fin rule.arity → Nat,
      (∀ i, values i ≤ nodeValue tag fields) → nodeValue tag fields = rule.head.eval values →
      (∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values) →
      ∃ premise, premise ∈ rule.premises ∧ Rejection rules (premise.eval values)) :
    Rejection rules (nodeValue tag fields) := by
  apply Rejection.of_rule
  intro rule hRule values hBound hHead hGuards
  balance [reject, matching_rule]

end YesMetaZFC.Automation.ObjectHorn
