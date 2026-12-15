import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectCheckedTrace
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectFiniteJoin

/-! # 有限局部模式与已表示判定的连接

模式的所有中间参数在当前行码内有界。每个查询复用已证明正负表示的固定
一元公式；有限存在连接的否定由数码有界穷尽定理导出，而不加入反射公理。
-/
namespace YesMetaZFC.Automation.ObjectLocalDecision
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding ObjectHorn
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

private theoremₛ transport {T : SetTheory} (condition : FormulaTemplate.Unary)
    {free : SetContext} {Γ : Context signature free} {left right : SetOpenTerm free}
    (hEq : Derives T Γ (left ≐ₘ right)) (h : Derives T Γ (condition left)) :
    Derives T Γ (condition right) := by
  have result := FirstOrder.Derives.eq_subst (body := condition (.bvar .here)) hEq
    (by rw [FormulaTemplate.apply_one_instantiateTop_bvar]; exact h)
  rwa [FormulaTemplate.apply_one_instantiateTop_bvar] at result

structure Rule (T : SetTheory) where
  arity : Nat
  head : Expr arity
  queries : List (ObjectCheckedTrace.LocalTest T × Expr arity)

namespace Rule

noncomputable def checked {T : SetTheory} (rule : Rule T) (root : Nat) : Bool :=
  (environments root rule.arity).any fun values =>
    (root == rule.head.eval values) &&
      rule.queries.all (fun query => query.1.checked (query.2.eval values))

theoremₛ checked_iff {T} (rule : Rule T) (root : Nat) :
    rule.checked root = true ↔ ∃ values : Fin rule.arity → Nat,
      (∀ i, values i ≤ root) ∧ root = rule.head.eval values ∧
      ∀ query, query ∈ rule.queries → query.1.checked (query.2.eval values) = true := by
  simp [checked, List.any_eq_true, mem_environments, List.all_eq_true]

noncomputable def matrix {T : SetTheory} (rule : Rule T) {bound free : SetContext}
    (env : Fin rule.arity → SetTerm bound free) (root : SetTerm bound free) : SetFormula bound free :=
  (root ≐ₘ rule.head.term env) ∧ₘ allOf (rule.queries.map (fun query => query.1.condition (query.2.term env)))

@[simp] theoremₛ matrix_substituteMapped {T : SetTheory} (rule) {sb sf tb tf : SetContext}
    (env : Fin rule.arity → SetTerm sb sf) (root : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (rule.matrix env root).substituteMapped bs fs =
      rule.matrix (fun i => (env i).substituteMapped bs fs) (root.substituteMapped bs fs) := by
  simp only [matrix, Formula.substituteMapped, allOf_substituteMapped, List.map_map,
    Function.comp_def, FormulaTemplate.apply_one_substituteMapped, Expr.term_substituteMapped]

noncomputable def template {T : SetTheory} (rule : Rule T) : FormulaTemplate.Unary where
  body := quantify rule.arity (Sₘ(.fvar .here))
    (rule.matrix (fun i => .bvar (project_bound_variable i)) (.fvar .here))

theoremₛ delta0 .. (rule) :
    Formula.IsDelta0 set_levy_bound rule.template.body := by
  apply quantify_delta0
  apply Formula.IsDelta0.conj (.equal _ _)
  apply allOf_delta0
  rw [List.forall_mem_map]
  exact fun q _ => q.1.condition.instantiate_delta0 q.1.delta0 _

theoremₛ positive {T} (C : CertificateCore T)
    (hSuccessor : ∀ {φ}, successor_operator_theory φ → T φ)
    (rule root) (h : rule.checked root = true) :
    Derives T [] (rule.template (numₘ(root) : Code)) := by
  obtain_dep ⟨values, hBound, hHead, hQueries⟩ := (rule.checked_iff root).mp h
  have hMatrix : Derives T [] (rule.matrix (fun i => (numₘ(values i) : Code)) (numₘ(root))) := by
    refine .conj_intro ?_ (allOf_intro _ ?_)
    · rw [hHead]
      exact .eq_symm (rule.head.evaluate C values)
    · rw [List.forall_mem_map]
      exact fun q hq => transport q.1.condition (.eq_symm (q.2.evaluate C values))
        (q.1.positive _ (hQueries q hq))
  unfold template FormulaTemplate.apply_one FormulaTemplate.instantiate
  apply quantify_positive (values := values)
  · intro i
    simpa [Term.substituteMapped, Arguments.substituteMapped, VariableSubstitution.cons, finite_numeral_term]
      using numeral_mem_of_lt hSuccessor (Nat.lt_succ_of_le (hBound i))
  · simpa [matrix_substituteMapped, Term.substituteMapped, VariableSubstitution.cons] using hMatrix

theoremₛ negative {T} (C rule root) (h : rule.checked root = false) :
    Derives T [] (¬ₘ rule.template (numₘ(root) : Code)) := by
  have hMatrix : ∀ values : Fin rule.arity → Nat, (∀ i, values i ≤ root) →
      Derives T [] (¬ₘ rule.matrix (fun i => (numₘ(values i) : Code)) (numₘ(root))) := by
    intro values hBound
    apply FirstOrder.Derives.neg_intro
    let body := rule.matrix (fun i => (numₘ(values i) : Code)) (numₘ(root))
    have hm : Derives T [body] body := .assumption List.mem_cons_self
    by_cases he : root = rule.head.eval values
    · obtain ⟨q, hq, hf⟩ := exists_check_failure rule.queries
        (fun q => q.1.checked (q.2.eval values)) (fun hall =>
          Bool.false_ne_true <| h.symm.trans ((rule.checked_iff root).mpr ⟨values, hBound, he, hall⟩))
      have hq' := allOf_elim hm.conj_elim_right (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact .neg_elim (transport q.1.condition (q.2.evaluate_open C values) hq')
        (.of_provable (q.1.negative _ hf))
    · exact .neg_elim (.eq_trans hm.conj_elim_left (rule.head.evaluate_open C values))
        (.of_provable (C.numeral_ne he))
  unfold template FormulaTemplate.apply_one FormulaTemplate.instantiate
  apply quantify_negative C.toFiniteCore (limit := root + 1)
  · rfl
  · intro values hValues
    simpa [matrix_substituteMapped, Term.substituteMapped, VariableSubstitution.cons]
      using hMatrix values (fun i => Nat.le_of_lt_succ (hValues i))

end Rule

/-- 有限模式表的总检查；所有分支共享同一个一元对象公式。 -/
noncomputable def checked {T : SetTheory} (rules : List (Rule T)) (root : Nat) : Bool :=
  rules.any (fun rule => rule.checked root)

noncomputable def template {T : SetTheory} (rules : List (Rule T)) : FormulaTemplate.Unary where
  body := anyOf (rules.map (fun rule => rule.template.body))

@[simp] theoremₛ template_apply {T} (rules : List (Rule T)) {bound free}
    (root : SetTerm bound free) : template rules root = anyOf (rules.map (fun rule => rule.template root)) := by
  simp [template, FormulaTemplate.apply_one, FormulaTemplate.instantiate, Function.comp_def]

/-- 有限存在连接保留普通推导的正负表示。 -/
noncomputable def localTest {T : SetTheory} (C : CertificateCore T)
    (hSuccessor : ∀ {φ}, successor_operator_theory φ → T φ) (rules : List (Rule T)) :
    ObjectCheckedTrace.LocalTest T where
  condition := template rules
  delta0 := by
    apply anyOf_delta0
    rw [List.forall_mem_map]
    exact fun r _ => r.delta0
  checked := checked rules
  positive root h := by
    obtain_dep ⟨rule, hRule, h⟩ := List.any_eq_true.mp h
    rw [template_apply]
    exact anyOf_intro (List.mem_map.mpr ⟨rule, hRule, rfl⟩) (rule.positive C hSuccessor root h)
  negative root h := by
    rw [template_apply]
    apply anyOf_negative
    rw [List.forall_mem_map]
    exact fun r hr => r.negative C root (Bool.eq_false_iff.mpr (List.any_eq_false.mp h r hr))

end YesMetaZFC.Automation.ObjectLocalDecision
