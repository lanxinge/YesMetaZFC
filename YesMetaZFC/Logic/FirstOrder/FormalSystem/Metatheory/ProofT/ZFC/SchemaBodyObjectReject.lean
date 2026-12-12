import YesMetaZFC.Tactic.TableMem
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
    ∀ index, index ∈ rule.head.variables :=
  variables_m hRule (by decide +kernel)

private theorem heads_tagged (rule : Rule) (hRule : rule ∈ rules) : rule.head.tag?.isSome :=
  tagged_m hRule rfl

theorem accept_rule (rule : Rule) (hRule : rule ∈ rules) (values : Fin rule.arity → Nat)
    (hGuards : ∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values)
    (hPremises : ∀ premise, premise ∈ rule.premises → Acceptance rules (premise.eval values)) :
    Acceptance rules (rule.head.eval values) :=
  Acceptance.of_rule rule hRule values
    (fun index => rule.head.variable_le values (head_variables rule hRule index)) hGuards hPremises

theorem term_accept (depth : Nat) (input : Tree) (h : SchemaTerm.check depth input = true) :
    Acceptance rules (row 0 depth input) := by
  obtain ⟨index, hIndex, rfl⟩ := (SchemaTerm.check_eq_true_iff depth input).mp h
  have hRule := accept_rule termRule (by table_mem)
    (fun i => if i.val = 0 then depth else index)
    (by
      intro guard hGuard
      have hGuard := List.mem_singleton.mp hGuard
      subst guard
      exact hIndex) (by intro premise hPremise; exact False.elim (List.not_mem_nil hPremise))
  simpa [termRule, row, SchemaObjectGraph.node, boundVar, Expr.eval, leaf] using hRule

theorem constant_accept (tag depth : Nat) (hTag : tag = 0 ∨ tag = 1) :
    Acceptance rules (row 1 depth (.node tag [])) := by
  have hRule : constantRule tag ∈ rules := by rcases hTag with rfl | rfl <;> table_mem
  have h := accept_rule (constantRule tag) hRule (fun _ => depth)
    (by intro entry hEntry; exact False.elim (List.not_mem_nil hEntry)) (by intro entry hEntry; exact False.elim (List.not_mem_nil hEntry))
  simpa [constantRule, row, SchemaObjectGraph.node, Expr.eval] using h

theorem atom_accept (tag depth : Nat) (left right : Tree) (hTag : tag = 2 ∨ tag = 3 ∨ tag = 11)
    (hLeft : SchemaTerm.check depth left = true) (hRight : SchemaTerm.check depth right = true) :
    Acceptance rules (row 1 depth (.node tag [left, right])) := by
  have hRule : atomRule tag ∈ rules := by rcases hTag with rfl | rfl | rfl <;> table_mem
  have h := accept_rule (atomRule tag) hRule
    (fun i => if i.val = 0 then depth else if i.val = 1 then treeValue left else treeValue right)
    (by intro entry hEntry; exact False.elim (List.not_mem_nil hEntry)) (by
      intro premise hPremise
      dsimp only [atomRule] at hPremise
      rcases List.mem_cons.mp hPremise with hPremise | hPremise
      · subst premise
        balance [term_accept depth]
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
  intro result h
  obtain ⟨k, xs⟩ := input
  match k with
  | 0 =>
    cases xs <;> cases h
    exact constant_accept 0 _ (Or.inl rfl)
  | 1 =>
    cases xs <;> cases h
    exact constant_accept 1 _ (Or.inr rfl)
  | 2 | 3 | 11 =>
    rcases xs with _ | ⟨l, _ | ⟨r, _ | _⟩⟩ <;> try contradiction
    obtain_dep ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain_dep ⟨y, hy, _⟩ := Option.bind_eq_some_iff.mp h
    exact atom_accept _ depth l r (by simp) (Option.isSome_iff_exists.mpr ⟨x, hx⟩)
      (Option.isSome_iff_exists.mpr ⟨y, hy⟩)
  | 4 =>
    rcases xs with _ | ⟨p, _ | _⟩ <;> try contradiction
    obtain_dep ⟨x, hx, _⟩ := Option.bind_eq_some_iff.mp h
    exact unary_accept 4 depth false p (by table_mem) (decode_accept depth p x hx)
  | 9 | 10 =>
    rcases xs with _ | ⟨p, _ | _⟩ <;> try contradiction
    obtain_dep ⟨x, hx, _⟩ := Option.bind_eq_some_iff.mp h
    exact unary_accept _ depth true p (by table_mem) (decode_accept (depth + 1) p x hx)
  | 5 | 6 | 7 | 8 =>
    rcases xs with _ | ⟨l, _ | ⟨r, _ | _⟩⟩ <;> try contradiction
    obtain_dep ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain_dep ⟨y, hy, _⟩ := Option.bind_eq_some_iff.mp h
    exact binary_accept _ depth l r (by table_mem) (decode_accept depth l x hx) (decode_accept depth r y hy)
  | _ + 12 => cases h
termination_by structural input

theorem check_accept (depth : Nat) (input : Tree) (h : SchemaBody.check depth input = true) :
    Acceptance rules (row 1 depth input) := by
  obtain ⟨result, hResult⟩ := Option.isSome_iff_exists.mp h
  balance [decode_accept]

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
  apply Rejection.of_tagged heads_tagged 0 [depth, treeValue input]
  intro rule hRule values _ hHead hGuards
  change rule ∈ [termRule] at hRule
  obtain rfl := List.mem_singleton.mp hRule
  dsimp only [termRule] at values hHead hGuards ⊢
  have hFields : [depth, treeValue input] =
      [values 0, nodeValue 0 [nodeValue (values 1) []]] :=
    ((nodeValue_eq_iff 0 0 [depth, treeValue input]
      [values 0, nodeValue 0 [nodeValue (values 1) []]]).mp hHead).2
  have hDepth := (List.cons.inj hFields).1
  have hInput := (List.cons.inj (List.cons.inj hFields).2).1
  have hIndex := hGuards (.var 1, .var 0) List.mem_cons_self
  change values 1 < values 0 at hIndex
  have hTree : input = .node 0 [leaf (values 1)] := by balance [treeValue_injective]
  have hTrue := (SchemaTerm.check_eq_true_iff depth input).mpr
    ⟨values 1, hDepth.symm ▸ hIndex, hTree⟩
  rw [h] at hTrue
  contradiction

theorem atom_check (tag depth : Nat) (left right : Tree) (hTag : tag = 2 ∨ tag = 3 ∨ tag = 11) :
    SchemaBody.check depth (.node tag [left, right]) =
      (SchemaTerm.check depth left && SchemaTerm.check depth right) := by
  rcases hTag with rfl | rfl | rfl
  all_goals exact SchemaBody.binary_isSome _ _ _

theorem unary_check (tag depth : Nat) (binder : Bool) (body : Tree)
    (hTag : (tag = 4 ∧ binder = false) ∨ (tag = 9 ∧ binder = true) ∨ (tag = 10 ∧ binder = true)) :
    SchemaBody.check depth (.node tag [body]) =
      SchemaBody.check (if binder then depth + 1 else depth) body := by
  rcases hTag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals exact SchemaBody.unary_isSome _ _

theorem binary_check (tag depth : Nat) (left right : Tree) (hTag : tag = 5 ∨ tag = 6 ∨ tag = 7 ∨ tag = 8) :
    SchemaBody.check depth (.node tag [left, right]) =
      (SchemaBody.check depth left && SchemaBody.check depth right) := by
  rcases hTag with rfl | rfl | rfl | rfl
  all_goals exact SchemaBody.binary_isSome _ _ _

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
    balance [term_reject]
  · refine ⟨SchemaObjectGraph.node (n := 3) 0 [.var 0, .var 2] , List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    change Rejection rules (nodeValue 0 [values 0, values 2])
    rw [← hDepth, ← hRight]
    balance [term_reject]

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
  apply Rejection.of_tagged heads_tagged 1 [depth, treeValue input]
  intro rule hRule values _ hHead _
  have ih : ∀ childDepth child, sizeOf child < sizeOf input → SchemaBody.check childDepth child = false →
      Rejection rules (row 1 childDepth child) := by
    intro childDepth child _ hChild
    balance [check_reject]
  change rule ∈ rules.tail at hRule
  simp only [rules, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hRule
  rcases hRule with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [constantRule, atomRule, unaryRule, binaryRule] at values hHead ⊢
  · have hFields := ((nodeValue_eq_iff 1 1 [depth, treeValue input]
      [values 0, nodeValue 0 []]).mp hHead).2
    have hInput := (List.cons.inj (List.cons.inj hFields).2).1
    have hShape := treeValue_node_zero hInput
    subst input
    cases hBad
  · have hFields := ((nodeValue_eq_iff 1 1 [depth, treeValue input]
      [values 0, nodeValue 1 []]).mp hHead).2
    have hInput := (List.cons.inj (List.cons.inj hFields).2).1
    have hShape := treeValue_node_zero hInput
    subst input
    cases hBad
  · balance [reject_atom_matched 2 (hTag := by simp)]
  · balance [reject_atom_matched 3 (hTag := by simp)]
  · balance [reject_unary_matched 4 depth false (hTag := by simp)]
  · balance [reject_binary_matched 5 (hTag := by simp)]
  · balance [reject_binary_matched 6 (hTag := by simp)]
  · balance [reject_binary_matched 7 (hTag := by simp)]
  · balance [reject_binary_matched 8 (hTag := by simp)]
  · balance [reject_unary_matched 9 depth true (hTag := by simp)]
  · balance [reject_unary_matched 10 depth true (hTag := by simp)]
  · balance [reject_atom_matched 11 (hTag := by simp)]
termination_by sizeOf input

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaObjectGraph.Body
end _merged_1_SchemaBodyObjectReject
