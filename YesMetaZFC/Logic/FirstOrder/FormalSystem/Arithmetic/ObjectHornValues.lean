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

@[simp] theorem Expr.list_term {n : Nat} {bound free : SetContext}
    (fields : List (Expr n)) (env : Fin n → SetTerm bound free) :
    (Expr.list fields).term env = structural_list_code_term (fields.map (Expr.term env)) := by
  induction fields with
  | nil => rfl
  | cons head _ ih =>
      exact congrArg (fun tail => Sₘ(godel_pairₘ(numₘ(1), godel_pairₘ(head.term env, tail)))) ih

@[simp] theorem Expr.node_term {n : Nat} {bound free : SetContext}
    (tag : Nat) (fields : List (Expr n)) (env : Fin n → SetTerm bound free) :
    (Expr.node (.literal tag) fields).term env =
      IntrinsicQuotation.node tag (fields.map (Expr.term env)) := by
  exact congrArg (fun tail => Sₘ(godel_pairₘ(numₘ(tag), tail))) (Expr.list_term fields env)

@[simp] theorem Expr.list_eval {n : Nat} (fields : List (Expr n)) (env : Fin n → Nat) :
    (Expr.list fields).eval env = listValue (fields.map (Expr.eval env)) := by
  induction fields with
  | nil => rfl
  | cons head _ ih =>
      exact congrArg (fun tail => godel_pair_value 1 (godel_pair_value (head.eval env) tail) + 1) ih

@[simp] theorem Expr.node_eval {n : Nat} (tag : Expr n) (fields : List (Expr n)) (env : Fin n → Nat) :
    (Expr.node tag fields).eval env = nodeValue (tag.eval env) (fields.map (Expr.eval env)) := by
  exact congrArg (fun tail => godel_pair_value (tag.eval env) tail + 1) (Expr.list_eval fields env)

theorem node_evaluate {T : SetTheory} (C : CertificateCore T) (tag : Nat) (fields : List Nat) :
    Derives T [] (IntrinsicQuotation.node tag (fields.map (fun n => (numₘ(n) : Code))) ≐ₘ numₘ(nodeValue tag fields)) := by
  have hTerms :
      (fields.map (Expr.literal (arity := 0))).map
          (Expr.term (fun i => (numₘ(Fin.elim0 i) : Code))) =
        fields.map (fun n => (numₘ(n) : Code)) := by
    induction fields with
    | nil => rfl
    | cons head tail ih => exact congrArg (List.cons (numₘ(head) : Code)) ih
  have hValues :
      (fields.map (Expr.literal (arity := 0))).map (Expr.eval Fin.elim0) = fields := by
    clear hTerms
    induction fields with
    | nil => rfl
    | cons head tail ih => exact congrArg (List.cons head) ih
  have h := (Expr.node (.literal tag) (fields.map (Expr.literal (arity := 0)))).evaluate C Fin.elim0
  rw [Expr.node_term, Expr.node_eval, hTerms, hValues] at h
  exact h

theorem numeral_list_evaluate {T : SetTheory} (C : CertificateCore T) (fields : List Nat) :
    Derives T [] (structural_list_code_term (fields.map (fun n => (numₘ(n) : Code))) ≐ₘ numₘ(listValue fields)) := by
  have hTerms :
      (fields.map (Expr.literal (arity := 0))).map
          (Expr.term (fun i => (numₘ(Fin.elim0 i) : Code))) =
        fields.map (fun n => (numₘ(n) : Code)) := by
    induction fields with
    | nil => rfl
    | cons head tail ih => exact congrArg (List.cons (numₘ(head) : Code)) ih
  have hValues :
      (fields.map (Expr.literal (arity := 0))).map (Expr.eval Fin.elim0) = fields := by
    clear hTerms
    induction fields with
    | nil => rfl
    | cons head tail ih => exact congrArg (List.cons head) ih
  have h := (Expr.list (fields.map (Expr.literal (arity := 0)))).evaluate C Fin.elim0
  rw [Expr.list_term, Expr.list_eval, hTerms, hValues] at h
  exact h

inductive FieldEqualities (T : SetTheory) {free : SetContext} (Γ : Context signature free) :
    List (SetOpenTerm free) → List (SetOpenTerm free) → Prop where
  | nil : FieldEqualities T Γ [] []
  | cons {left right : SetOpenTerm free} {lefts rights : List (SetOpenTerm free)}
      (head : Derives T Γ (left ≐ₘ right)) (tail : FieldEqualities T Γ lefts rights) :
      FieldEqualities T Γ (left :: lefts) (right :: rights)

theorem list_congr {T : SetTheory} {free : SetContext} {Γ : Context signature free}
    {left right : List (SetOpenTerm free)}
    (h : FieldEqualities T Γ left right) :
    Derives T Γ (structural_list_code_term left ≐ₘ structural_list_code_term right) := by
  induction h with
  | nil => exact Metatheory.Derives.equality_refl _
  | cons hHead _ ih =>
    balance [successor_term_congr_of_equality, IntrinsicPairing.pair_congr_of_equalities,
      Metatheory.Derives.equality_refl]

theorem node_congr {T : SetTheory} {free : SetContext} {Γ : Context signature free}
    (tag : Nat) {left right : List (SetOpenTerm free)}
    (h : FieldEqualities T Γ left right) :
    Derives T Γ (IntrinsicQuotation.node tag left ≐ₘ IntrinsicQuotation.node tag right) := by
  balance [successor_term_congr_of_equality, IntrinsicPairing.pair_congr_of_equalities,
    Metatheory.Derives.equality_refl, list_congr]

@[simp] theorem condition_instantiateTop (rules : List Rule) {free : SetContext} (point : SetOpenTerm free) :
    (condition rules (.bvar .here : SetTerm [SetSort.set] free)).instantiateTop point =
      condition rules point := by balance [ObjectTrace.condition_substituteMapped]

theorem transport {T : SetTheory} (rules : List Rule) {free : SetContext} {Γ : Context signature free}
    {left right : SetOpenTerm free} (hEq : Derives T Γ (left ≐ₘ right))
    (h : Derives T Γ (condition rules left)) : Derives T Γ (condition rules right) := by
  have h := FirstOrder.Derives.eq_subst (body := condition rules (.bvar .here)) hEq
    (by rw [condition_instantiateTop]; exact h)
  rwa [condition_instantiateTop] at h

theorem transport_negative {T : SetTheory} (rules : List Rule) {free : SetContext} {Γ : Context signature free}
    {left right : SetOpenTerm free} (hEq : Derives T Γ (left ≐ₘ right))
    (h : Derives T Γ (¬ₘ condition rules left)) : Derives T Γ (¬ₘ condition rules right) := by
  have h := FirstOrder.Derives.eq_subst (body := .neg (condition rules (.bvar .here))) hEq
    (by rw [Formula.instantiateTop_neg, condition_instantiateTop]; exact h)
  rwa [Formula.instantiateTop_neg, condition_instantiateTop] at h

@[simp] theorem listValue_eq_iff (left right : List Nat) :
    listValue left = listValue right ↔ left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons head tail =>
      constructor
      · intro h
        have hTag := (godel_pair_value_eq_iff.mp (Nat.succ.inj h)).1
        exact False.elim (Nat.zero_ne_one hTag)
      · intro h
        cases h
  | cons head tail ih =>
    cases right with
    | nil =>
      constructor
      · intro h
        have hTag := (godel_pair_value_eq_iff.mp (Nat.succ.inj h)).1
        exact False.elim (Nat.zero_ne_one hTag.symm)
      · intro h
        cases h
    | cons other rest =>
      constructor
      · intro h
        have hFields := godel_pair_value_eq_iff.mp
          (godel_pair_value_eq_iff.mp (Nat.succ.inj h)).2
        exact congr (congrArg List.cons hFields.1) ((ih rest).mp hFields.2)
      · intro h
        cases h
        rfl

@[simp] theorem nodeValue_eq_iff (leftTag rightTag : Nat) (left right : List Nat) :
    nodeValue leftTag left = nodeValue rightTag right ↔ leftTag = rightTag ∧ left = right := by
  constructor
  · intro h
    have hParts := godel_pair_value_eq_iff.mp (Nat.succ.inj h)
    exact ⟨hParts.1, (listValue_eq_iff left right).mp hParts.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem listValue_cons {input : List Nat} {head tail : Nat}
    (h : listValue input = godel_pair_value 1 (godel_pair_value head tail) + 1) :
    ∃ rest, input = head :: rest ∧ listValue rest = tail := by
  cases input with
  | nil =>
    have hTag := (godel_pair_value_eq_iff.mp (Nat.add_right_cancel h)).1
    exact False.elim (Nat.zero_ne_one hTag)
  | cons actual rest =>
    have hFields := godel_pair_value_eq_iff.mp
      (godel_pair_value_eq_iff.mp (Nat.add_right_cancel h)).2
    exact ⟨rest, congrArg (fun h => h :: rest) hFields.1, hFields.2⟩

@[simp] theorem treeValue_node (tag : Nat) (children : List NatPacket.Tree) :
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

theorem tree_node_zero (input : NatPacket.Tree) (tag : Nat)
    (h : IntrinsicQuotation.treeValue input = nodeValue tag []) : input = .node tag [] := by
  apply IntrinsicQuotation.treeValue_injective
  simpa using h

theorem tree_node_one (input : NatPacket.Tree) (tag value : Nat)
    (h : IntrinsicQuotation.treeValue input = nodeValue tag [value]) :
    ∃ body, input = .node tag [body] ∧ IntrinsicQuotation.treeValue body = value := by
  cases input with
  | node inputTag children =>
    simp only [treeValue_node, nodeValue_eq_iff] at h
    rcases h with ⟨rfl, h⟩
    cases children with
    | nil => simp at h
    | cons body tail =>
      cases tail with
      | nil => exact ⟨body, rfl, (List.cons.inj h).1⟩
      | cons _ _ => simp at h

theorem tree_node_two (input : NatPacket.Tree) (tag leftValue rightValue : Nat)
    (h : IntrinsicQuotation.treeValue input = nodeValue tag [leftValue, rightValue]) :
    ∃ left right, input = .node tag [left, right] ∧
      IntrinsicQuotation.treeValue left = leftValue ∧ IntrinsicQuotation.treeValue right = rightValue := by
  cases input with
  | node inputTag children =>
    simp only [treeValue_node, nodeValue_eq_iff] at h
    rcases h with ⟨rfl, h⟩
    cases children with
    | nil => simp at h
    | cons left tail =>
      cases tail with
      | nil => simp at h
      | cons right tail =>
        cases tail with
        | nil => exact ⟨left, right, rfl, (List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1⟩
        | cons _ _ => simp at h

theorem treeValue_node_zero {input : NatPacket.Tree} {tag : Nat}
    (h : IntrinsicQuotation.treeValue input = nodeValue tag []) : input = .node tag [] := by
  apply IntrinsicQuotation.treeValue_injective
  simpa using h

theorem treeValue_node_one {input : NatPacket.Tree} {tag value : Nat}
    (h : IntrinsicQuotation.treeValue input = nodeValue tag [value]) :
    ∃ body, input = .node tag [body] ∧ IntrinsicQuotation.treeValue body = value := by
  cases input with
  | node actual fields =>
    have h := nodeValue_eq_iff _ _ _ _ |>.mp ((treeValue_node _ _).symm.trans h)
    rcases h with ⟨rfl, hFields⟩
    cases fields with
    | nil => simp at hFields
    | cons head tail =>
      cases tail with
      | nil => exact ⟨head, rfl, (List.cons.inj hFields).1⟩
      | cons _ _ => simp at hFields

theorem treeValue_node_two {input : NatPacket.Tree} {tag left right : Nat}
    (h : IntrinsicQuotation.treeValue input = nodeValue tag [left, right]) :
    ∃ a b, input = .node tag [a, b] ∧ IntrinsicQuotation.treeValue a = left ∧
      IntrinsicQuotation.treeValue b = right := by
  cases input with
  | node actual fields =>
    have h := nodeValue_eq_iff _ _ _ _ |>.mp ((treeValue_node _ _).symm.trans h)
    rcases h with ⟨rfl, hFields⟩
    cases fields with
    | nil => simp at hFields
    | cons a tail =>
      cases tail with
      | nil => simp at hFields
      | cons b rest =>
        cases rest with
        | nil => exact ⟨a, b, rfl, (List.cons.inj hFields).1, (List.cons.inj (List.cons.inj hFields).2).1⟩
        | cons _ _ => simp at hFields

noncomputable def Expr.tag? {n : Nat} : Expr n → Option Nat
  | .succ (.pair (.literal tag) _) => some tag
  | _ => none

theorem Expr.tag_of_eval {n : Nat} (expr : Expr n) (env : Fin n → Nat)
    (tag : Nat) (fields : List Nat) (hTagged : expr.tag?.isSome)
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
theorem variables_m {rs : List Rule} {r : Rule} (hr : r ∈ rs)
    (h : rs.all (fun a => decide (∀ i, i ∈ a.head.variables)) = true) :
    ∀ i, i ∈ r.head.variables :=
  of_decide_eq_true (List.all_eq_true.mp h r hr)

/-- 用相同的成员关系读取行头标签的检查结果。 -/
theorem tagged_m {rs : List Rule} {r : Rule} (hr : r ∈ rs)
    (h : rs.all (fun a => a.head.tag?.isSome) = true) : r.head.tag?.isSome :=
  List.all_eq_true.mp h r hr

noncomputable def rulesFor (rules : List Rule) (tag : Nat) : List Rule :=
  rules.filter (fun rule => rule.head.tag? == some tag)

theorem matching_rule {rules : List Rule} (hTagged : ∀ rule, rule ∈ rules → rule.head.tag?.isSome)
    {rule : Rule} (hRule : rule ∈ rules) (values : Fin rule.arity → Nat) (tag : Nat) (fields : List Nat)
    (hHead : nodeValue tag fields = rule.head.eval values) : rule ∈ rulesFor rules tag := by
  apply List.mem_filter.mpr
  refine ⟨hRule, ?_⟩
  rw [rule.head.tag_of_eval values tag fields (hTagged rule hRule) hHead]
  change decide (tag = tag) = true
  exact decide_eq_true rfl

theorem Rejection.of_tagged {rules : List Rule}
    (hTagged : ∀ rule, rule ∈ rules → rule.head.tag?.isSome) (tag : Nat) (fields : List Nat)
    (reject : ∀ rule, rule ∈ rulesFor rules tag → ∀ values : Fin rule.arity → Nat,
      (∀ i, values i ≤ nodeValue tag fields) → nodeValue tag fields = rule.head.eval values →
      (∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values) →
      ∃ premise, premise ∈ rule.premises ∧ Rejection rules (premise.eval values)) :
    Rejection rules (nodeValue tag fields) := by
  apply Rejection.of_rule
  intro rule hRule values hBound hHead hGuards
  balance [reject, matching_rule]

end YesMetaZFC.Automation.ObjectHorn
