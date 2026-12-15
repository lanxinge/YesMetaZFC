import YesMetaZFC.Tactic.TableMem
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectHornValues

/-! # 带固定前缀的连续自然数表：统一对象图 -/
namespace YesMetaZFC.Automation.ObjectRangeTable
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding IntrinsicQuotation
open ObjectHorn
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def range (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: range (start + 1) n

theoremₛ range_ofFn (start n : Nat) : range start n = List.ofFn (fun i : Fin n => i.val + start) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [range, List.ofFn_succ, ih, Nat.add_comm, Nat.add_left_comm]

noncomputable def cons {n : Nat} (head tail : Expr n) : Expr n := .succ (.pair (.literal 1) (.pair head tail))
noncomputable def prepend {n : Nat} (heads : List Nat) (tail : Expr n) : Expr n :=
  heads.foldr (fun head rest => cons (.literal head) rest) tail

noncomputable def prefixValue (heads : List Nat) (tail : Nat) : Nat :=
  heads.foldr (fun head rest => ProofCode.godel_pair_value 1 (ProofCode.godel_pair_value head rest) + 1) tail

@[simp] theoremₛ prefix_eval {n} (heads : List Nat) (tail : Expr n) (env : Fin n → Nat) :
    (prepend heads tail).eval env = prefixValue heads (tail.eval env) := by
  induction heads <;> simp_all [prepend, prefixValue, cons, Expr.eval]

theoremₛ prefix_listValue (heads tail : List Nat) :
    prefixValue heads (listValue tail) = listValue (heads ++ tail) := by
  induction heads <;> simp_all [prefixValue, listValue]

theoremₛ prefix_injective (heads) : Function.Injective (prefixValue heads) := by
  intro a b h
  induction heads with
  | nil => exact h
  | cons head rest ih =>
    apply ih
    exact (ProofCode.godel_pair_value_eq_iff.mp
      (ProofCode.godel_pair_value_eq_iff.mp (Nat.add_right_cancel h)).2).2

@[simp] theoremₛ prefix_variables {n} (heads tail) :
    (prepend heads tail).variables = tail.variables := by
  induction heads <;> simp_all [prepend, cons, Expr.variables]

structure Entry where
  tag : Nat
  start : Nat
  heads : List Nat

noncomputable def base : Rule where
  arity := 1
  head := .node (.literal 0) [.var 0, .literal 0, .list []]

noncomputable def step : Rule where
  arity := 3
  head := .node (.literal 0) [.var 0, .succ (.var 1), cons (.var 0) (.var 2)]
  premises := [.node (.literal 0) [.succ (.var 0), .var 1, .var 2]]

noncomputable def Entry.rule (entry : Entry) : Rule where
  arity := 2
  head := .node (.literal 1) [.literal entry.tag, .var 0, prepend entry.heads (.var 1)]
  premises := [.node (.literal 0) [.literal entry.start, .var 0, .var 1]]

noncomputable def rules (program : List Entry) : List Rule := base :: step :: program.map Entry.rule

theoremₛ heads_tagged (program : List Entry) (rule : Rule) (h : rule ∈ rules program) : rule.head.tag?.isSome := by
  simp only [rules, List.mem_cons, List.mem_map] at h
  rcases h with rfl | rfl | ⟨e, _, rfl⟩ <;> rfl

@[simp] theoremₛ rulesFor_range (program) : rulesFor (rules program) 0 = [base, step] := by
  induction program with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp] theoremₛ rulesFor_table (program) : rulesFor (rules program) 1 = program.map Entry.rule := by
  induction program with
  | nil => rfl
  | cons e _ ih => exact congrArg (e.rule :: ·) ih

theoremₛ range_accept (program start n) :
    Acceptance (rules program) (nodeValue 0 [start, n, listValue (range start n)]) := by
  induction n generalizing start with
  | zero =>
    exact Acceptance.of_rule base (by table_mem) (fun _ => start)
      (fun i => base.head.variable_le (fun _ => start) ((by decide : ∀ i, i ∈ base.head.variables) i))
      nofun nofun
  | succ n ih =>
    let v : Fin 3 → Nat := fun i => [start, n, listValue (range (start + 1) n)][i]
    exact Acceptance.of_rule step (by table_mem) v
      (fun i => step.head.variable_le v ((by decide : ∀ j, j ∈ step.head.variables) i))
      nofun (List.forall_mem_singleton.mpr (ih (start + 1)))

theoremₛ range_reject (program) (start n output : Nat)
    (hBad : listValue (range start n) ≠ output) :
    Rejection (rules program) (nodeValue 0 [start, n, output]) := by
  induction n using Nat.strongRecOn generalizing start output with
  | ind n ih =>
    refine_balance [Rejection.of_tagged, heads_tagged]
    intro rule hRule env _ hHead _
    rw [rulesFor_range] at hRule
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRule
    rcases hRule with rfl | rfl
    · dsimp only [base] at env hHead ⊢
      simp [Expr.eval] at hHead
      exact False.elim (hBad (by rw [hHead.2.1, hHead.2.2]; rfl))
    · dsimp only [step] at env hHead ⊢
      simp [cons, Expr.eval] at hHead
      obtain ⟨rfl, rfl, rfl⟩ := hHead
      refine ⟨_, List.mem_cons_self, ?_⟩
      apply ih (env 1) (Nat.lt_succ_self _) (env 0 + 1) (env 2)
      intro he
      exact hBad (by rw [range, listValue, he])

theoremₛ table_accept (program) (entry : Entry) (hEntry : entry ∈ program) (n) :
    Acceptance (rules program) (nodeValue 1 [entry.tag, n, listValue (entry.heads ++ range entry.start n)]) := by
  let v : Fin 2 → Nat := fun i => [n, listValue (range entry.start n)][i]
  have hv : ∀ i, i ∈ entry.rule.head.variables := by
    dsimp only [Entry.rule]
    simp only [Fin.forall_fin_two, Expr.node, Expr.list, Expr.variables, prefix_variables,
      List.nil_append, List.append_nil]
    exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have h := Acceptance.of_rule (rules := rules program) entry.rule
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨entry, hEntry, rfl⟩)))
    v (fun i => entry.rule.head.variable_le v (hv i)) nofun
    (List.forall_mem_singleton.mpr (range_accept program entry.start n))
  simpa [Entry.rule, v, Expr.eval, prefix_listValue] using h

/-- 未知标签、错误表码和非列表数码均由同一接口排除。 -/
theoremₛ table_reject (program) (tag n output : Nat)
    (hBad : ∀ entry, entry ∈ program → entry.tag = tag →
      listValue (entry.heads ++ range entry.start n) ≠ output) :
    Rejection (rules program) (nodeValue 1 [tag, n, output]) := by
  refine_balance [Rejection.of_tagged, heads_tagged]
  intro rule hRule env _ hHead _
  rw [rulesFor_table] at hRule
  obtain ⟨entry, hEntry, rfl⟩ := List.mem_map.mp hRule
  dsimp only [Entry.rule] at env hHead ⊢
  simp [Expr.eval] at hHead
  obtain ⟨rfl, rfl, rfl⟩ := hHead
  refine ⟨_, List.mem_cons_self, ?_⟩
  apply range_reject program entry.start (env 0) (env 1)
  intro he
  exact hBad entry hEntry rfl (by rw [← prefix_listValue, he])

noncomputable def condition (program : List Entry) {bound free : SetContext} (tag n output : SetTerm bound free) : SetFormula bound free :=
  ObjectHorn.condition (rules program) (IntrinsicQuotation.node 1 [tag, n, output])

theoremₛ condition_delta0 (program) {bound free} (tag n output : SetTerm bound free) :
    Formula.IsDelta0 set_levy_bound (condition program tag n output) := ObjectHorn.condition_delta0 _ _

end YesMetaZFC.Automation.ObjectRangeTable
