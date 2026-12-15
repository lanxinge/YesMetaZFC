import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectHorn
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.IntrinsicSyntaxTransport
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.IntrinsicSchema

/-!
# 有限规则的对象推导编译

量词消去使用有限 numeral 的成员反演，因而不要求对象见证预先具有宿主值。
-/
namespace YesMetaZFC.Automation.ObjectHorn
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

/-- 闭推导沿唯一的空重命名进入自由上下文，再加入局部假设。 -/
private theorem lift_closed {T : SetTheory} {free : SetContext} {Γ : Context signature free}
    {φ : SetSentence} (h : Derives T [] φ) :
    Derives T Γ (φ.renameFree (VariableRenaming.empty : VariableRenaming [] free)) :=
  .of_provable (FirstOrder.Derives.free_renaming (ρ := VariableRenaming.empty) h)

theoremₛ Expr.evaluate_open {T : SetTheory} (C : CertificateCore T)
    {free : SetContext} {Γ : Context signature free}
    {n : Nat} (expr : Expr n) (env : Fin n → Nat) :
    Derives T Γ (expr.term (fun i => numₘ(env i)) ≐ₘ numₘ(expr.eval env)) := by
  simpa [Formula.renameFree, Formula.rename, Renaming.free, Formula.renameMapped] using
    lift_closed (Γ := Γ) (expr.evaluate C env)

theoremₛ allOf_intro {T : SetTheory} {free : SetContext} {Γ : Context signature free}
    (formulas : List (SetOpenFormula free))
    (h : ∀ φ, φ ∈ formulas → Derives T Γ φ) : Derives T Γ (allOf formulas) := by
  induction formulas with
  | nil => exact .truth_intro
  | cons head tail ih =>
    exact .conj_intro (h head List.mem_cons_self)
      (ih (fun φ hφ => h φ (List.mem_cons_of_mem head hφ)))

theoremₛ allOf_elim {T : SetTheory} {free : SetContext} {Γ : Context signature free}
    {formulas : List (SetOpenFormula free)} {φ : SetOpenFormula free}
    (h : Derives T Γ (allOf formulas)) (hφ : φ ∈ formulas) : Derives T Γ φ := by
  induction hφ with
  | head _ => exact h.conj_elim_left
  | tail _ _ ih => exact ih h.conj_elim_right

theoremₛ anyOf_intro {T : SetTheory} {free : SetContext} {Γ : Context signature free}
    {formulas : List (SetOpenFormula free)} {φ : SetOpenFormula free}
    (hφ) (h : Derives T Γ φ) : Derives T Γ (anyOf formulas) := by
  induction hφ with
  | head _ => exact .disj_intro_left h
  | tail _ _ ih => exact .disj_intro_right ih

theoremₛ anyOf_negative {T : SetTheory} {free : SetContext} {Γ : Context signature free}
    (formulas)
    (h : ∀ φ, φ ∈ formulas → Derives T Γ (¬ₘ φ)) : Derives T Γ (¬ₘ anyOf formulas) := by
  induction formulas with
  | nil => exact .neg_intro (FirstOrder.Derives.assumption List.mem_cons_self)
  | cons head tail ih =>
    exact IntrinsicSchema.disj_neg (h head List.mem_cons_self)
      (ih (fun φ hφ => h φ (List.mem_cons_of_mem head hφ)))

noncomputable def numeralSubstitution {n : Nat} {free : SetContext} (values : Fin n → Nat) :
    VariableSubstitution signature (project_bound_context n) [] free :=
  fun {sort} entry => by
    cases sort
    exact numₘ(values (project_bound_index entry))

@[simp] theoremₛ numeralSubstitution_variable {n} {free}
    (values : Fin n → Nat) (index : Fin n) :
    @numeralSubstitution n free values (sort := SetSort.set) (project_bound_variable index) =
      numₘ(values index) := by simp [numeralSubstitution]

theoremₛ numeralSubstitution_cons {n} {free} (values : Fin (n + 1) → Nat) :
    @numeralSubstitution (n + 1) free values =
      (fun {sort} entry => VariableSubstitution.cons (numₘ(values 0))
        (@numeralSubstitution n free (fun i => values i.succ)) (sort := sort) entry) := by
  funext sort entry
  cases entry <;> rfl

@[simp] theoremₛ numeralSubstitution_zero {free} (values : Fin 0 → Nat) :
    @numeralSubstitution 0 free values = (fun {sort} entry => VariableSubstitution.empty (sort := sort) entry) := by
  funext sort entry
  cases entry

theoremₛ quantify_positive {T : SetTheory} {sourceFree free : SetContext}
    {Γ : Context signature free} (n : Nat) (bound : SetOpenTerm sourceFree)
    (body : SetFormula (project_bound_context n) sourceFree)
    (fs : VariableSubstitution signature sourceFree [] free) (values)
    (hBound : ∀ i, Derives T Γ
      ((numₘ(values i)) ∈ₘ bound.substituteMapped VariableSubstitution.empty fs))
    (hBody : Derives T Γ (body.substituteMapped (numeralSubstitution values) fs)) :
    Derives T Γ ((quantify n bound body).substituteMapped VariableSubstitution.empty fs) := by
  induction n with
  | zero => simpa only [quantify, numeralSubstitution_zero] using hBody
  | succ n ih =>
    apply ih _ (fun i => values i.succ) (fun i => hBound i.succ)
    let inner := body.substituteMapped
      (VariableSubstitution.liftBound SetSort.set (numeralSubstitution (fun i => values i.succ)))
      (VariableSubstitution.weakenBound SetSort.set fs)
    have hInstance : Derives T Γ (inner.instantiateTop (numₘ(values 0))) := by
      simp only [inner, Formula.substituteMapped_liftBound_instantiateTop]
      rw [← numeralSubstitution_cons]
      exact hBody
    have hExists := bounded_exists_intro
      (bound.substituteMapped VariableSubstitution.empty fs) inner (numₘ(values 0))
      (hBound 0) hInstance
    simpa only [Formula.LevyBound.boundedExists, Formula.substituteMapped,
      Formula.LevyBound.membership_substituteMapped, Term.substituteMapped_weakenBound,
      Term.embedBoundClosed_substituteMapped, inner] using! hExists

theoremₛ quantify_negative {T} (C : FiniteCore T)
    {sourceFree free} {Γ}
    (n bound body fs) (limit : Nat)
    (hBound : bound.substituteMapped VariableSubstitution.empty fs = numₘ(limit))
    (hBody : ∀ values : Fin n → Nat, (∀ i, values i < limit) →
      Derives T Γ (¬ₘ body.substituteMapped (numeralSubstitution values) fs)) :
    Derives T Γ (¬ₘ (quantify n bound body).substituteMapped VariableSubstitution.empty fs) := by
  induction n with
  | zero =>
    simpa only [quantify, numeralSubstitution_zero] using
      hBody Fin.elim0 (fun i => Fin.elim0 i)
  | succ n ih =>
    apply ih
    intro tail hTail
    let inner := body.substituteMapped
      (VariableSubstitution.liftBound SetSort.set (numeralSubstitution tail))
      (VariableSubstitution.weakenBound SetSort.set fs)
    have hReject := bounded_exists_numeral_neg C limit inner (fun value hValue => by
      simp only [inner, Formula.substituteMapped_liftBound_instantiateTop]
      have h := hBody (Fin.cases value tail) (Fin.cases hValue hTail)
      rw [numeralSubstitution_cons] at h
      exact h)
    simpa only [Formula.LevyBound.boundedExists, Formula.substituteMapped,
      Formula.LevyBound.membership_substituteMapped, Term.substituteMapped_weakenBound,
      Term.embedBoundClosed_substituteMapped, hBound, inner] using! hReject

theoremₛ Rule.positive_matrix {T : SetTheory}
    (hSuccessor : ∀ {φ}, successor_operator_theory φ → T φ)
    {free : SetContext} {Γ : Context signature free}
    (rule : Rule) (root : Nat) (trace : SetOpenTerm free) (values : Fin rule.arity → Nat)
    (hBound : ∀ i, values i ≤ root)
    (hMatrix : Derives T Γ (rule.matrix (fun i => numₘ(values i)) (numₘ(root)) trace)) :
    Derives T Γ (rule.template (numₘ(root)) trace) := by
  unfold Rule.template FormulaTemplate.apply_two FormulaTemplate.instantiate
  apply quantify_positive (values := values)
  · intro i
    simpa [Term.substituteMapped, Arguments.substituteMapped, VariableSubstitution.cons,
      finite_numeral_term] using
      FirstOrder.Derives.context_weaken (Γ := []) (Δ := Γ) (by simp)
        (numeral_mem_of_lt hSuccessor (Nat.lt_succ_of_le (hBound i)))
  · simpa [Rule.matrix_substituteMapped, Term.substituteMapped, VariableSubstitution.cons] using hMatrix

theoremₛ Rule.negative_matrix {T} (C : FiniteCore T)
    {free} {Γ}
    (rule root trace)
    (hMatrix : ∀ values : Fin rule.arity → Nat, (∀ i, values i ≤ root) →
      Derives T Γ (¬ₘ rule.matrix (fun i => numₘ(values i)) (numₘ(root)) trace)) :
    Derives T Γ (¬ₘ rule.template (numₘ(root)) trace) := by
  unfold Rule.template FormulaTemplate.apply_two FormulaTemplate.instantiate
  apply quantify_negative C (limit := root + 1)
  · rfl
  · intro values hValues
    simpa [Rule.matrix_substituteMapped, Term.substituteMapped, VariableSubstitution.cons] using
      hMatrix values (fun i => Nat.le_of_lt_succ (hValues i))

private theoremₛ numeral_ne_open {T : SetTheory} (C : NumeralArithmetic T)
    {free : SetContext} {Γ : Context signature free} {left right : Nat} (h : left ≠ right) :
    Derives T Γ (¬ₘ ((numₘ(left)) ≐ₘ numₘ(right))) := by
  simpa [Formula.renameFree, Formula.rename, Renaming.free, Formula.renameMapped] using
    lift_closed (Γ := Γ) (C.numeral_ne h)

private theoremₛ numeral_not_mem_open {T : SetTheory} (A : ArithmeticSupport T)
    {free : SetContext} {Γ : Context signature free} {left right : Nat} (h : ¬ left < right) :
    Derives T Γ (¬ₘ ((numₘ(left)) ∈ₘ numₘ(right))) := by
  simpa [Formula.renameFree, Formula.rename, Renaming.free, Formula.renameMapped,
    Arguments.renameMapped] using lift_closed (Γ := Γ)
      (numeral_not_mem_of_not_lt A.contains_empty_set A.contains_membership_irreflexive
        A.contains_successor h)

/-- 同一条守卫等价式同时用于正向构造和负向反驳。 -/
private theorem guard_iff {T : SetTheory} (C : CertificateCore T)
    {free : SetContext} {Γ : Context signature free} {n : Nat}
    (g : Expr n × Expr n) (v : Fin n → Nat) :
    Derives T Γ ((g.1.term (fun i => numₘ(v i)) ∈ₘ g.2.term (fun i => numₘ(v i))) ↔ₘ
      (numₘ(g.1.eval v) ∈ₘ numₘ(g.2.eval v))) :=
  Metatheory.Derives.iff_trans
    (membership_left_iff_of_equality _ _ _ (g.1.evaluate_open C v))
    (membership_right_iff_of_equality _ _ _ (g.2.evaluate_open C v))

theoremₛ Rule.positive .. (C : CertificateCore T)
    (hSuccessor)
    {free} {Γ}
    (rule root trace) (values : Fin rule.arity → Nat)
    (hBound) (hHead : root = rule.head.eval values)
    (hGuards : ∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values)
    (hPremises : ∀ premise, premise ∈ rule.premises →
      Derives T Γ (numₘ(premise.eval values) ∈ₘ trace)) :
    Derives T Γ (rule.template (numₘ(root)) trace) := by
  apply rule.positive_matrix hSuccessor root trace values hBound
  refine .conj_intro ?_ (.conj_intro (allOf_intro _ ?_) (allOf_intro _ ?_))
  · rw [hHead]
    exact .eq_symm (rule.head.evaluate_open C values)
  · rw [List.forall_mem_map]
    intro g hg
    exact .iff_elim_right (guard_iff C g values)
      (.of_provable (numeral_mem_of_lt hSuccessor (hGuards g hg)))
  · rw [List.forall_mem_map]
    intro p hp
    exact .iff_elim_right (membership_left_iff_of_equality _ _ _ (p.evaluate_open C values))
      (hPremises p hp)

/-- 头码和守卫的有限判定自动消去；调用方只负责真正递归的失败前提。 -/
theoremₛ Rule.negative .. (C : CertificateCore T) (A)
    {free} {Γ}
    (rule root trace)
    (hReject : ∀ values : Fin rule.arity → Nat, (∀ i, values i ≤ root) →
      root = rule.head.eval values →
      (∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values) →
      ∃ premise, premise ∈ rule.premises ∧ Derives T Γ (¬ₘ (numₘ(premise.eval values) ∈ₘ trace))) :
    Derives T Γ (¬ₘ rule.template (numₘ(root)) trace) := by
  apply rule.negative_matrix C.toFiniteCore root trace
  intro values hValues
  apply FirstOrder.Derives.neg_intro
  let matrix := rule.matrix (fun i => numₘ(values i)) (numₘ(root)) trace
  have hMatrix : Derives T (matrix :: Γ) matrix :=
    FirstOrder.Derives.assumption List.mem_cons_self
  by_cases hHead : root = rule.head.eval values
  · cases e : rule.guards.all (fun g => decide (g.1.eval values < g.2.eval values)) with
    | false =>
      obtain ⟨g, hg, hFail⟩ := List.all_eq_false.mp e
      have hMem := allOf_elim hMatrix.conj_elim_right.conj_elim_left
        (List.mem_map.mpr ⟨g, hg, rfl⟩)
      exact .neg_elim (.iff_elim_left (guard_iff C g values) hMem)
        (numeral_not_mem_open A (by simpa using hFail))
    | true =>
      obtain ⟨p, hp, hNeg⟩ := hReject values hValues hHead
        (fun g hg => of_decide_eq_true (List.all_eq_true.mp e g hg))
      have hMem := allOf_elim hMatrix.conj_elim_right.conj_elim_right
        (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact .neg_elim (.iff_elim_left
        (membership_left_iff_of_equality _ _ _ (p.evaluate_open C values)) hMem)
        hNeg.context_weaken_cons
  · exact .neg_elim (.eq_trans hMatrix.conj_elim_left (rule.head.evaluate_open C values))
      (numeral_ne_open C.toNumeralArithmetic hHead)

end YesMetaZFC.Automation.ObjectHorn
