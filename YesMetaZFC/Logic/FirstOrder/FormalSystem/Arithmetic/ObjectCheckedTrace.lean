import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectHornCheck

/-! # 带局部检查的完整递归轨迹

公理、语法和单步连接的对象测试可以在行处复用已有表示。
本模块实际构造递归布尔检查、固定 Delta0 轨迹公式及其正负推导。
局部测试自身的正负表示必须已证明；这里不以新增公理代替它们。
-/
namespace YesMetaZFC.Automation.ObjectCheckedTrace
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding ObjectHorn
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
structure LocalTest (T : SetTheory) where
  condition : FormulaTemplate.Unary
  delta0 : Formula.IsDelta0 set_levy_bound condition.body
  checked : Nat → Bool
  positive : ∀ n, checked n = true → Derives T [] (condition (numₘ(n) : Code))
  negative : ∀ n, checked n = false → Derives T [] (¬ₘ condition (numₘ(n) : Code))

noncomputable def step (rules : List Rule) (localCondition : FormulaTemplate.Unary) : FormulaTemplate.Binary where
  body := (ObjectHorn.step rules).body ∧ₘ
    localCondition (.fvar .here)

@[simp] theoremₛ step_apply (rules : List Rule) (localCondition : FormulaTemplate.Unary)
    {bound free} (row trace : SetTerm bound free) :
    step rules localCondition row trace = (ObjectHorn.step rules row trace) ∧ₘ localCondition row := by
  change Formula.substituteMapped _ _ (_ ∧ₘ _) = _
  simp only [Formula.substituteMapped, FormulaTemplate.apply_one_substituteMapped]
  rfl

noncomputable def condition (rules : List Rule) (localCondition : FormulaTemplate.Unary)
    {bound free : SetContext} (root : SetTerm bound free) : SetFormula bound free :=
  ObjectTrace.condition (step rules localCondition) ωₘ root

@[simp] theoremₛ condition_instantiateTop (rules localCondition)
    {free} (point : SetOpenTerm free) :
    (condition rules localCondition (.bvar .here : SetTerm [SetSort.set] free)).instantiateTop point =
      condition rules localCondition point := by balance [ObjectTrace.condition_substituteMapped]

theoremₛ transport {T : SetTheory} (rules localCondition)
    {free : SetContext} {Γ : Context signature free} {left right : SetOpenTerm free}
    (hEq : Derives T Γ (left ≐ₘ right))
    (h : Derives T Γ (condition rules localCondition left)) : Derives T Γ (condition rules localCondition right) := by
  have h := FirstOrder.Derives.eq_subst (body := condition rules localCondition (.bvar .here)) hEq
    (by rw [condition_instantiateTop]; exact h)
  rwa [condition_instantiateTop] at h

theoremₛ transport_negative .. (rules localCondition)
    {free} {Γ} {left right}
    (hEq)
    (h : Derives T Γ (¬ₘ condition rules localCondition left)) :
    Derives T Γ (¬ₘ condition rules localCondition right) := by
  have h := FirstOrder.Derives.eq_subst (body := .neg (condition rules localCondition (.bvar .here))) hEq
    (by rw [Formula.instantiateTop_neg, condition_instantiateTop]; exact h)
  rwa [Formula.instantiateTop_neg, condition_instantiateTop] at h

theoremₛ delta0 (rules localCondition)
    (hLocal : Formula.IsDelta0 set_levy_bound localCondition.body)
    {bound free} (root : SetTerm bound free) :
    Formula.IsDelta0 set_levy_bound (condition rules localCondition root) := by
  apply ObjectTrace.condition_delta0
  exact .conj (ObjectHorn.step_delta0 rules) (localCondition.instantiate_delta0 hLocal _)

/-- 实际接受的递归检查给出所有行都通过局部测试的有限闭合轨迹。 -/
theoremₛ accepted_rows (localCheck : Nat → Bool) (rules) (rank : Nat → Nat)
    (descending : Descending rules rank) (root : Nat)
    (h : check localCheck rules rank root = true) :
    ∃ rows, root ∈ rows ∧ ClosedRows rules rows ∧ ∀ row, row ∈ rows → localCheck row = true := by
  exact check_sound localCheck rules rank descending
    (fun n => ∃ rows, n ∈ rows ∧ ClosedRows rules rows ∧ ∀ x ∈ rows, localCheck x = true)
    (ClosedRows.of_rule (fun x => localCheck x = true)) root h

theoremₛ positive {T} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    (localTest : LocalTest T) (rules rank descending root) (h : check localTest.checked rules rank root = true) :
    Derives T [] (condition rules localTest.condition (numₘ(root) : Code)) := by
  obtain_dep ⟨rows, hRoot, hRows, hLocal⟩ := accepted_rows localTest.checked rules rank descending root h
  apply ObjectTrace.positive S hPower (step rules localTest.condition) ωₘ (numₘ(root))
    (rows.map (fun n => numₘ(n))) (List.mem_map.mpr ⟨root, hRoot, rfl⟩)
  · intro row hRow
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hRow
    exact FirstOrder.Derives.theory_weaken hInfinity (infinity_finite_numeral_mem_omega n)
  · intro row hRow
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hRow
    rw [step_apply]
    exact .conj_intro (hRows.step_derives C S hn) (localTest.positive n (hLocal n hn))

/-- 负向递归直接排除任意对象轨迹中的该行，允许轨迹含非标准对象。 -/
theoremₛ not_member {T} (C) (A : ArithmeticSupport T)
    (localTest rules rank descending root) (h : check localTest.checked rules rank root = false)
    {free} {Γ} (trace : SetOpenTerm free)
    (hClosed : Derives T Γ (ObjectTrace.closed (step rules localTest.condition) trace)) :
    Derives T Γ (¬ₘ ((numₘ(root)) ∈ₘ trace)) := by
  induction root using (measure rank).wf.induction with
  | h root ih =>
    apply FirstOrder.Derives.neg_intro
    have hs := ObjectTrace.closed_elim (step rules localTest.condition) trace (numₘ(root))
      hClosed.context_weaken_cons (.assumption List.mem_cons_self)
    rw [step_apply] at hs
    cases e : localTest.checked root with
    | false =>
      -- 局部测试失败。空替换把闭反驳带到轨迹所在的自由上下文。
      have hn : Derives T [] (¬ₘ localTest.condition (numₘ(root) : SetOpenTerm free)) := by
        simpa [Formula.substituteFree, Formula.substitute, Substitution.free_map, Context.substituteFree,
          Formula.substituteMapped, Term.substituteMapped, Arguments.substituteMapped] using
          FirstOrder.Derives.free_substitution
            (VariableSubstitution.empty : VariableSubstitution signature [] [] free)
            (localTest.negative root e)
      exact .neg_elim hs.conj_elim_right (.of_provable hn)
    | true =>
      -- 局部测试成功。每个匹配规则都必须有一个更低秩的失败前提。
      have hn : Derives T Γ (¬ₘ ObjectHorn.step rules (numₘ(root)) trace) := by
        rw [ObjectHorn.step_apply]
        apply anyOf_negative
        rw [List.forall_mem_map]
        intro r hr
        apply r.negative C A
        intro v hb he hg
        obtain ⟨p, hp, hf⟩ := exists_check_failure r.premises
          (fun p => check localTest.checked rules rank (p.eval v)) (fun hall =>
            Bool.false_ne_true <| h.symm.trans
              ((check_eq_true_iff _ _ _ descending root).mpr ⟨e, r, hr, v, hb, he, hg, hall⟩))
        subst root
        exact ⟨p, hp, ih _ (descending r hr v hb hg p hp) hf⟩
      exact .neg_elim hs.conj_elim_left hn.context_weaken_cons

theoremₛ negative {T} (C A localTest rules rank descending root) (h : check localTest.checked rules rank root = false) :
    Derives T [] (¬ₘ condition rules localTest.condition (numₘ(root) : Code)) :=
  ObjectTrace.negative (step rules localTest.condition) ωₘ root
    (fun _ trace hClosed => not_member C A localTest rules rank descending root h trace hClosed)

end YesMetaZFC.Automation.ObjectCheckedTrace
