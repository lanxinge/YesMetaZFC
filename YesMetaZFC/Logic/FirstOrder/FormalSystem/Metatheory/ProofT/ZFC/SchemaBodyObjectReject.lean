import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectHornValues
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaObjectGraph

section _merged_0_SchemaBodyObject
/-! # 正文检查器到统一对象图的证书 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaObjectGraph.Body
open Nonlogical.BasicSetTheory QuineEncoding NatPacket IntrinsicQuotation
open _root_.YesMetaZFC.Automation ObjectHorn
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def row (tag depth : Nat) (input : Tree) : Nat := nodeValue tag [depth, treeValue input]

@[simp] theorem termRule_head (values : Fin 2 → Nat) : termRule.head.eval values =
    nodeValue 0 [values 0, nodeValue 0 [nodeValue (values 1) []]] := rfl

@[simp] theorem constantRule_head (tag : Nat) (values : Fin 1 → Nat) :
    (constantRule tag).head.eval values = nodeValue 1 [values 0, nodeValue tag []] := rfl

@[simp] theorem atomRule_head (tag : Nat) (values : Fin 3 → Nat) :
    (atomRule tag).head.eval values = nodeValue 1 [values 0, nodeValue tag [values 1, values 2]] := rfl

@[simp] theorem unaryRule_head (tag : Nat) (binder : Bool) (values : Fin 2 → Nat) :
    (unaryRule tag binder).head.eval values = nodeValue 1 [values 0, nodeValue tag [values 1]] := rfl

@[simp] theorem binaryRule_head (tag : Nat) (values : Fin 3 → Nat) :
    (binaryRule tag).head.eval values = nodeValue 1 [values 0, nodeValue tag [values 1, values 2]] := rfl

theorem head_variables (rule : Rule) (hRule : rule ∈ rules) :
    ∀ index, index ∈ rule.head.variables := by
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hRule
  rcases hRule with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem accept_rule (rule : Rule) (hRule : rule ∈ rules) (values : Fin rule.arity → Nat)
    (hGuards : ∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values)
    (hPremises : ∀ premise, premise ∈ rule.premises → Acceptance rules (premise.eval values)) :
    Acceptance rules (rule.head.eval values) :=
  Acceptance.of_rule rule hRule values
    (fun index => rule.head.variable_le values (head_variables rule hRule index)) hGuards hPremises

theorem term_accept (depth : Nat) (input : Tree) (h : SchemaTerm.check depth input = true) :
    Acceptance rules (row 0 depth input) := by
  obtain ⟨index, hIndex, rfl⟩ := (SchemaTerm.check_eq_true_iff depth input).mp h
  have hRule := accept_rule termRule (by simp [rules])
    (fun i => if i.val = 0 then depth else index)
    (by
      intro guard hGuard
      have hGuard := List.mem_singleton.mp hGuard
      subst guard
      exact hIndex) (by intro premise hPremise; exact False.elim (List.not_mem_nil hPremise))
  simpa [termRule, row, SchemaObjectGraph.node, boundVar, Expr.eval, leaf] using hRule

theorem constant_accept (tag depth : Nat) (hTag : tag = 0 ∨ tag = 1) :
    Acceptance rules (row 1 depth (.node tag [])) := by
  have hRule : constantRule tag ∈ rules := by rcases hTag with rfl | rfl <;> simp [rules]
  have h := accept_rule (constantRule tag) hRule (fun _ => depth)
    (by intro entry hEntry; exact False.elim (List.not_mem_nil hEntry)) (by intro entry hEntry; exact False.elim (List.not_mem_nil hEntry))
  simpa [constantRule, row, SchemaObjectGraph.node, Expr.eval] using h

theorem atom_accept (tag depth : Nat) (left right : Tree) (hTag : tag = 2 ∨ tag = 3 ∨ tag = 11)
    (hLeft : SchemaTerm.check depth left = true) (hRight : SchemaTerm.check depth right = true) :
    Acceptance rules (row 1 depth (.node tag [left, right])) := by
  have hRule : atomRule tag ∈ rules := by rcases hTag with rfl | rfl | rfl <;> simp [rules]
  have h := accept_rule (atomRule tag) hRule
    (fun i => if i.val = 0 then depth else if i.val = 1 then treeValue left else treeValue right)
    (by intro entry hEntry; exact False.elim (List.not_mem_nil hEntry)) (by
      intro premise hPremise
      dsimp only [atomRule] at hPremise
      rcases List.mem_cons.mp hPremise with hPremise | hPremise
      · subst premise
        exact term_accept depth left hLeft
      · have hPremise := List.mem_singleton.mp hPremise
        subst premise
        exact term_accept depth right hRight)
  simpa [atomRule, row, SchemaObjectGraph.node, Expr.eval] using h

theorem unary_accept (tag depth : Nat) (binder : Bool) (body : Tree)
    (hRule : unaryRule tag binder ∈ rules)
    (hBody : Acceptance rules (row 1 (if binder then depth + 1 else depth) body)) :
    Acceptance rules (row 1 depth (.node tag [body])) := by
  have h := accept_rule (unaryRule tag binder) hRule
    (fun i => if i.val = 0 then depth else treeValue body)
    (by intro entry hEntry; exact False.elim (List.not_mem_nil hEntry)) (by
      intro premise hPremise
      have hPremise := List.mem_singleton.mp hPremise
      subst premise
      cases binder <;> exact hBody)
  simpa [unaryRule, row, SchemaObjectGraph.node, Expr.eval] using h

theorem binary_accept (tag depth : Nat) (left right : Tree) (hRule : binaryRule tag ∈ rules)
    (hLeft : Acceptance rules (row 1 depth left)) (hRight : Acceptance rules (row 1 depth right)) :
    Acceptance rules (row 1 depth (.node tag [left, right])) := by
  have h := accept_rule (binaryRule tag) hRule
    (fun i => if i.val = 0 then depth else if i.val = 1 then treeValue left else treeValue right)
    (by intro entry hEntry; exact False.elim (List.not_mem_nil hEntry)) (by
      intro premise hPremise
      dsimp only [binaryRule] at hPremise
      rcases List.mem_cons.mp hPremise with hPremise | hPremise
      · subst premise
        exact hLeft
      · have hPremise := List.mem_singleton.mp hPremise
        subst premise
        exact hRight)
  simpa [binaryRule, row, SchemaObjectGraph.node, Expr.eval] using h

/-- 实际递归解码成功时，逐构造子生成固定规则表的有限接受轨迹。 -/
theorem decode_accept (depth : Nat) (input : Tree) :
    ∀ result, ProjectDecode.formula depth input = some result → Acceptance rules (row 1 depth input) := by
  fun_induction ProjectDecode.formula depth input
  case case1 => intro _ _; exact constant_accept 0 _ (Or.inl rfl)
  case case2 => intro _ _; exact constant_accept 1 _ (Or.inr rfl)
  case case3 | case4 | case12 =>
    intro _ h
    obtain_dep ⟨left, hLeft, hRest⟩ := Option.bind_eq_some_iff.mp h
    obtain_dep ⟨right, hRight, _⟩ := Option.bind_eq_some_iff.mp hRest
    apply atom_accept
    · simp
    · simp only [SchemaTerm.check, hLeft, Option.isSome_some]
    · simp only [SchemaTerm.check, hRight, Option.isSome_some]
  case case5 depth body ih =>
    intro _ h
    obtain_dep ⟨decoded, hBody, _⟩ := Option.bind_eq_some_iff.mp h
    exact unary_accept 4 depth false body (by simp [rules]) (ih decoded hBody)
  case case10 depth body ih =>
    intro _ h
    obtain_dep ⟨decoded, hBody, _⟩ := Option.bind_eq_some_iff.mp h
    exact unary_accept 9 depth true body (by simp [rules]) (ih decoded hBody)
  case case11 depth body ih =>
    intro _ h
    obtain_dep ⟨decoded, hBody, _⟩ := Option.bind_eq_some_iff.mp h
    exact unary_accept 10 depth true body (by simp [rules]) (ih decoded hBody)
  case case6 depth left right ihLeft ihRight
     | case7 depth left right ihLeft ihRight
     | case8 depth left right ihLeft ihRight
     | case9 depth left right ihLeft ihRight =>
    intro _ h
    obtain_dep ⟨decodedLeft, hLeft, hRest⟩ := Option.bind_eq_some_iff.mp h
    obtain_dep ⟨decodedRight, hRight, _⟩ := Option.bind_eq_some_iff.mp hRest
    exact binary_accept _ depth left right (by simp [rules])
      (ihLeft decodedLeft hLeft) (ihRight decodedRight hRight)
  case case13 => intro _ h; cases h

theorem check_accept (depth : Nat) (input : Tree) (h : SchemaBody.check depth input = true) :
    Acceptance rules (row 1 depth input) := by
  obtain ⟨result, hResult⟩ := Option.isSome_iff_exists.mp h
  exact decode_accept depth input result hResult

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaObjectGraph.Body
end _merged_0_SchemaBodyObject

section _merged_1_SchemaBodyObjectReject
/-! # 任意原始正文的递归拒绝证书 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaObjectGraph.Body
open Nonlogical.BasicSetTheory QuineEncoding NatPacket IntrinsicQuotation
open _root_.YesMetaZFC.Automation ObjectHorn
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

theorem term_reject (depth : Nat) (input : Tree) (h : SchemaTerm.check depth input = false) :
    Rejection rules (row 0 depth input) := by
  apply Rejection.of_rule
  intro rule hRule values _ hHead hGuards
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hRule
  rcases hRule with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [termRule, constantRule, atomRule, unaryRule, binaryRule] at values hHead hGuards ⊢
  · have hFields : [depth, treeValue input] =
        [values 0, nodeValue 0 [nodeValue (values 1) []]] :=
      ((nodeValue_eq_iff 0 0 [depth, treeValue input]
        [values 0, nodeValue 0 [nodeValue (values 1) []]]).mp hHead).2
    have hDepth := (List.cons.inj hFields).1
    have hInput := (List.cons.inj (List.cons.inj hFields).2).1
    have hIndex := hGuards (.var 1, .var 0) List.mem_cons_self
    change values 1 < values 0 at hIndex
    have hTree : input = .node 0 [leaf (values 1)] := by
      apply treeValue_injective
      exact hInput
    have hTrue := (SchemaTerm.check_eq_true_iff depth input).mpr
      ⟨values 1, hDepth.symm ▸ hIndex, hTree⟩
    rw [h] at hTrue
    contradiction
  · have hTag := ((nodeValue_eq_iff 0 1 [depth, treeValue input]
      [values 0, nodeValue 0 []]).mp hHead).1
    exact False.elim (Nat.zero_ne_one hTag)
  · have hTag := ((nodeValue_eq_iff 0 1 [depth, treeValue input]
      [values 0, nodeValue 1 []]).mp hHead).1
    exact False.elim (Nat.zero_ne_one hTag)
  · have hTag := ((nodeValue_eq_iff 0 1 [depth, treeValue input]
      [values 0, nodeValue 2 [values 1, values 2]]).mp hHead).1
    exact False.elim (Nat.zero_ne_one hTag)
  · have hTag := ((nodeValue_eq_iff 0 1 [depth, treeValue input]
      [values 0, nodeValue 3 [values 1, values 2]]).mp hHead).1
    exact False.elim (Nat.zero_ne_one hTag)
  · have hTag := ((nodeValue_eq_iff 0 1 [depth, treeValue input]
      [values 0, nodeValue 4 [values 1]]).mp hHead).1
    exact False.elim (Nat.zero_ne_one hTag)
  · have hTag := ((nodeValue_eq_iff 0 1 [depth, treeValue input]
      [values 0, nodeValue 5 [values 1, values 2]]).mp hHead).1
    exact False.elim (Nat.zero_ne_one hTag)
  · have hTag := ((nodeValue_eq_iff 0 1 [depth, treeValue input]
      [values 0, nodeValue 6 [values 1, values 2]]).mp hHead).1
    exact False.elim (Nat.zero_ne_one hTag)
  · have hTag := ((nodeValue_eq_iff 0 1 [depth, treeValue input]
      [values 0, nodeValue 7 [values 1, values 2]]).mp hHead).1
    exact False.elim (Nat.zero_ne_one hTag)
  · have hTag := ((nodeValue_eq_iff 0 1 [depth, treeValue input]
      [values 0, nodeValue 8 [values 1, values 2]]).mp hHead).1
    exact False.elim (Nat.zero_ne_one hTag)
  · have hTag := ((nodeValue_eq_iff 0 1 [depth, treeValue input]
      [values 0, nodeValue 9 [values 1]]).mp hHead).1
    exact False.elim (Nat.zero_ne_one hTag)
  · have hTag := ((nodeValue_eq_iff 0 1 [depth, treeValue input]
      [values 0, nodeValue 10 [values 1]]).mp hHead).1
    exact False.elim (Nat.zero_ne_one hTag)
  · have hTag := ((nodeValue_eq_iff 0 1 [depth, treeValue input]
      [values 0, nodeValue 11 [values 1, values 2]]).mp hHead).1
    exact False.elim (Nat.zero_ne_one hTag)

theorem atom_check (tag depth : Nat) (left right : Tree) (hTag : tag = 2 ∨ tag = 3 ∨ tag = 11) :
    SchemaBody.check depth (.node tag [left, right]) =
      (SchemaTerm.check depth left && SchemaTerm.check depth right) := by
  rcases hTag with rfl | rfl | rfl
  all_goals
    unfold SchemaBody.check
    rw [ProjectDecode.formula.eq_def]
    cases hLeft : ProjectDecode.term depth left <;> cases hRight : ProjectDecode.term depth right <;>
      simp [SchemaTerm.check, hLeft, hRight]

theorem unary_check (tag depth : Nat) (binder : Bool) (body : Tree)
    (hTag : (tag = 4 ∧ binder = false) ∨ (tag = 9 ∧ binder = true) ∨ (tag = 10 ∧ binder = true)) :
    SchemaBody.check depth (.node tag [body]) =
      SchemaBody.check (if binder then depth + 1 else depth) body := by
  rcases hTag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    unfold SchemaBody.check
    rw [ProjectDecode.formula.eq_def]
    simp
    first
    | solve | cases ProjectDecode.formula depth body <;> rfl
    | solve | cases ProjectDecode.formula (depth + 1) body <;> rfl

theorem binary_check (tag depth : Nat) (left right : Tree) (hTag : tag = 5 ∨ tag = 6 ∨ tag = 7 ∨ tag = 8) :
    SchemaBody.check depth (.node tag [left, right]) =
      (SchemaBody.check depth left && SchemaBody.check depth right) := by
  rcases hTag with rfl | rfl | rfl | rfl
  all_goals
    unfold SchemaBody.check
    rw [ProjectDecode.formula.eq_def]
    cases hLeft : ProjectDecode.formula depth left <;> cases hRight : ProjectDecode.formula depth right <;>
      simp [hLeft, hRight]

private theorem reject_atom_matched (tag depth : Nat) (input : Tree) (values : Fin 3 → Nat)
    (hTag : tag = 2 ∨ tag = 3 ∨ tag = 11)
    (hHead : row 1 depth input = nodeValue 1 [values 0, nodeValue tag [values 1, values 2]])
    (hBad : SchemaBody.check depth input = false) :
    ∃ premise, premise ∈ (atomRule tag).premises ∧ Rejection rules (premise.eval values) := by
  have hFields := ((nodeValue_eq_iff 1 1 [depth, treeValue input]
    [values 0, nodeValue tag [values 1, values 2]]).mp hHead).2
  have hDepth := (List.cons.inj hFields).1
  have hInput := (List.cons.inj (List.cons.inj hFields).2).1
  obtain_dep ⟨left, right, rfl, hLeft, hRight⟩ := treeValue_node_two hInput
  rw [atom_check tag depth left right hTag, Bool.and_eq_false_iff] at hBad
  rcases hBad with hBad | hBad
  · refine ⟨SchemaObjectGraph.node (n := 3) 0 [.var 0, .var 1] , List.mem_cons_self, ?_⟩
    change Rejection rules (nodeValue 0 [values 0, values 1])
    rw [← hDepth, ← hLeft]
    exact term_reject depth left hBad
  · refine ⟨SchemaObjectGraph.node (n := 3) 0 [.var 0, .var 2] , List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    change Rejection rules (nodeValue 0 [values 0, values 2])
    rw [← hDepth, ← hRight]
    exact term_reject depth right hBad

private theorem reject_unary_matched (tag depth : Nat) (binder : Bool) (input : Tree) (values : Fin 2 → Nat)
    (hTag : (tag = 4 ∧ binder = false) ∨ (tag = 9 ∧ binder = true) ∨ (tag = 10 ∧ binder = true))
    (hHead : row 1 depth input = nodeValue 1 [values 0, nodeValue tag [values 1]])
    (hBad : SchemaBody.check depth input = false)
    (ih : ∀ childDepth child, sizeOf child < sizeOf input → SchemaBody.check childDepth child = false →
      Rejection rules (row 1 childDepth child)) :
    ∃ premise, premise ∈ (unaryRule tag binder).premises ∧ Rejection rules (premise.eval values) := by
  have hFields := ((nodeValue_eq_iff 1 1 [depth, treeValue input]
    [values 0, nodeValue tag [values 1]]).mp hHead).2
  have hDepth := (List.cons.inj hFields).1
  have hInput := (List.cons.inj (List.cons.inj hFields).2).1
  obtain ⟨body, rfl, hBody⟩ := treeValue_node_one hInput
  rw [unary_check tag depth binder body hTag] at hBad
  refine ⟨SchemaObjectGraph.node (n := 2) 1 [if binder then .succ (.var 0) else .var 0, .var 1] ,
    List.mem_cons_self, ?_⟩
  have hReject := ih (if binder then depth + 1 else depth) body (by simp; omega) hBad
  cases binder
  · change Rejection rules (nodeValue 1 [values 0, values 1])
    rw [← hDepth, ← hBody]
    exact hReject
  · change Rejection rules (nodeValue 1 [values 0 + 1, values 1])
    rw [← hDepth, ← hBody]
    exact hReject

private theorem reject_binary_matched (tag depth : Nat) (input : Tree) (values : Fin 3 → Nat)
    (hTag : tag = 5 ∨ tag = 6 ∨ tag = 7 ∨ tag = 8)
    (hHead : row 1 depth input = nodeValue 1 [values 0, nodeValue tag [values 1, values 2]])
    (hBad : SchemaBody.check depth input = false)
    (ih : ∀ childDepth child, sizeOf child < sizeOf input → SchemaBody.check childDepth child = false →
      Rejection rules (row 1 childDepth child)) :
    ∃ premise, premise ∈ (binaryRule tag).premises ∧ Rejection rules (premise.eval values) := by
  have hFields := ((nodeValue_eq_iff 1 1 [depth, treeValue input]
    [values 0, nodeValue tag [values 1, values 2]]).mp hHead).2
  have hDepth := (List.cons.inj hFields).1
  have hInput := (List.cons.inj (List.cons.inj hFields).2).1
  obtain_dep ⟨left, right, rfl, hLeft, hRight⟩ := treeValue_node_two hInput
  rw [binary_check tag depth left right hTag, Bool.and_eq_false_iff] at hBad
  rcases hBad with hBad | hBad
  · refine ⟨SchemaObjectGraph.node (n := 3) 1 [.var 0, .var 1] , List.mem_cons_self, ?_⟩
    change Rejection rules (nodeValue 1 [values 0, values 1])
    rw [← hDepth, ← hLeft]
    exact ih depth left (by simp; omega) hBad
  · refine ⟨SchemaObjectGraph.node (n := 3) 1 [.var 0, .var 2] , List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    change Rejection rules (nodeValue 1 [values 0, values 2])
    rw [← hDepth, ← hRight]
    exact ih depth right (by simp; omega) hBad

/-- 对任意原始树递归构造拒绝证书，畸形构造通过全部规则头的反演排除。 -/
theorem check_reject (depth : Nat) (input : Tree) (hBad : SchemaBody.check depth input = false) :
    Rejection rules (row 1 depth input) := by
  apply Rejection.of_rule
  intro rule hRule values _ hHead _
  have ih : ∀ childDepth child, sizeOf child < sizeOf input → SchemaBody.check childDepth child = false →
      Rejection rules (row 1 childDepth child) := by
    intro childDepth child _ hChild
    exact check_reject childDepth child hChild
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hRule
  rcases hRule with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [termRule, constantRule, atomRule, unaryRule, binaryRule] at values hHead ⊢
  · have hTag := ((nodeValue_eq_iff 1 0 [depth, treeValue input]
      [values 0, nodeValue 0 [nodeValue (values 1) []]]).mp hHead).1
    exact False.elim (Nat.one_ne_zero hTag)
  · have hFields := ((nodeValue_eq_iff 1 1 [depth, treeValue input]
      [values 0, nodeValue 0 []]).mp hHead).2
    have hInput := (List.cons.inj (List.cons.inj hFields).2).1
    have hShape := treeValue_node_zero hInput
    subst input
    unfold SchemaBody.check at hBad
    rw [ProjectDecode.formula.eq_def] at hBad
    simp at hBad
  · have hFields := ((nodeValue_eq_iff 1 1 [depth, treeValue input]
      [values 0, nodeValue 1 []]).mp hHead).2
    have hInput := (List.cons.inj (List.cons.inj hFields).2).1
    have hShape := treeValue_node_zero hInput
    subst input
    unfold SchemaBody.check at hBad
    rw [ProjectDecode.formula.eq_def] at hBad
    simp at hBad
  · exact reject_atom_matched 2 depth input values (by simp) hHead hBad
  · exact reject_atom_matched 3 depth input values (by simp) hHead hBad
  · exact reject_unary_matched 4 depth false input values (by simp) hHead hBad ih
  · exact reject_binary_matched 5 depth input values (by simp) hHead hBad ih
  · exact reject_binary_matched 6 depth input values (by simp) hHead hBad ih
  · exact reject_binary_matched 7 depth input values (by simp) hHead hBad ih
  · exact reject_binary_matched 8 depth input values (by simp) hHead hBad ih
  · exact reject_unary_matched 9 depth true input values (by simp) hHead hBad ih
  · exact reject_unary_matched 10 depth true input values (by simp) hHead hBad ih
  · exact reject_atom_matched 11 depth input values (by simp) hHead hBad
termination_by sizeOf input

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaObjectGraph.Body
end _merged_1_SchemaBodyObjectReject
