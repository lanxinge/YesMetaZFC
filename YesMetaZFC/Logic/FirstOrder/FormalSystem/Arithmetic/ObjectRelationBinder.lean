import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.IntrinsicQuantifier

section _merged_0_ObjectLeastWitness
/-! # 由标准实例的正负表示得到最小见证的对象唯一性

相对标准正确输出切分码域。较小或相等的候选由有限负实例排除；较大候选
与正确输出已满足正文矛盾。因此不要求原关系在任意模型中预先具有函数性。
-/
namespace YesMetaZFC.Automation.ObjectLeastWitness
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

/-- 闭推导可在任意自由上下文及局部假设下使用。 -/
theorem closed {T : SetTheory} {free : SetContext} {Γ : Context signature free}
    {formula : SetSentence} (h : Derives T [] formula) :
    Derives T Γ (formula.substituteFree (VariableSubstitution.empty : VariableSubstitution signature [] [] free)) := by
  apply FirstOrder.Derives.context_weaken (Γ := []) (by intro φ hφ; cases hφ)
  exact FirstOrder.Derives.free_substitution VariableSubstitution.empty h

/-- 只消费有限个负实例，排除码域内的全部错误最小见证。 -/
theorem unique {T : SetTheory} (C : Core T) {free : SetContext} {Γ : Context signature free}
    (body : SetFormula [SetSort.set] free) (value : Nat) (point : SetOpenTerm free)
    (hDomain : Derives T Γ (C.code_domain.condition point))
    (hPoint : Derives T Γ (body.instantiateTop point))
    (hEarlier : Derives T Γ (set_levy_bound.boundedForall point (¬ₘ body)))
    (hValue : Derives T Γ (body.instantiateTop (numₘ(value))))
    (hWrong : ∀ index, index ≤ value → index ≠ value → Derives T Γ (¬ₘ body.instantiateTop (numₘ(index)))) :
    Derives T Γ (point ≐ₘ numₘ(value)) := by
  apply C.cut_elim value point _ hDomain
  · intro index hIndex
    have hEq : Derives T ((point ≐ₘ numₘ(index)) :: Γ) (point ≐ₘ numₘ(index)) :=
      FirstOrder.Derives.assumption List.mem_cons_self
    by_cases h : index = value
    · simpa only [h] using hEq
    · apply FirstOrder.Derives.falsum_elim
      exact FirstOrder.Derives.neg_elim
        (FirstOrder.Derives.eq_subst (body := body) hEq (FirstOrder.Derives.context_weaken_cons hPoint))
        (FirstOrder.Derives.context_weaken_cons (hWrong index hIndex h))
  · have hMember : Derives T ((numₘ(value) ∈ₘ point) :: Γ) (numₘ(value) ∈ₘ point) :=
      FirstOrder.Derives.assumption List.mem_cons_self
    have hNegative := bounded_forall_elim point (¬ₘ body) (numₘ(value))
      (FirstOrder.Derives.context_weaken_cons hEarlier) hMember
    rw [Formula.instantiateTop_neg] at hNegative
    exact FirstOrder.Derives.falsum_elim (FirstOrder.Derives.neg_elim
      (FirstOrder.Derives.context_weaken_cons hValue) hNegative)

end YesMetaZFC.Automation.ObjectLeastWitness
end _merged_0_ObjectLeastWitness

section _merged_1_ObjectMinimumRelation
/-! # 三元关系按最后一个参数选取最小输出

前两个参数可携带输入及替换项。正文由固定模板生成，实例化自动穿过量词；
标准输入处的正负推导足以给出最小输出的存在及对象唯一性。
-/
namespace YesMetaZFC.Automation.ObjectMinimumRelation
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def condition (D : Delta0CodeDomain) (R : FormulaTemplate.Ternary)
    {bound free : SetContext} (input parameter output : SetTerm bound free) : SetFormula bound free :=
  D.condition output ∧ₘ (R input parameter output ∧ₘ
    set_levy_bound.boundedForall output
      (¬ₘ R (input.weakenBound SetSort.set) (parameter.weakenBound SetSort.set) (.bvar .here)))

@[simp] theorem condition_substituteMapped (D : Delta0CodeDomain) (R : FormulaTemplate.Ternary)
    {sb sf tb tf : SetContext} (input parameter output : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (condition D R input parameter output).substituteMapped bs fs =
      condition D R (input.substituteMapped bs fs) (parameter.substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp [condition, Formula.LevyBound.boundedForall, Formula.LevyBound.membership,
    Formula.substituteMapped, Term.substituteMapped, Arguments.substituteMapped,
    VariableSubstitution.liftBound]

noncomputable def template (D : Delta0CodeDomain) (R : FormulaTemplate.Ternary) : FormulaTemplate.Ternary where
  body := condition D R (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))

@[simp] theorem template_apply (D : Delta0CodeDomain) (R : FormulaTemplate.Ternary)
    {bound free : SetContext} (input parameter output : SetTerm bound free) :
    template D R input parameter output = condition D R input parameter output := by
  simp [template, FormulaTemplate.apply_three, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

@[simp] theorem body_at (R : FormulaTemplate.Ternary) {free : SetContext}
    (input parameter output : SetOpenTerm free) :
    (R (input.weakenBound SetSort.set) (parameter.weakenBound SetSort.set)
      (.bvar .here)).instantiateTop output = R input parameter output := by
  rw [FormulaTemplate.apply_three_instantiateTop_arguments,
    Term.instantiateTop_weakenBound, Term.instantiateTop_weakenBound]
  rfl

theorem positive {T : SetTheory} (C : Core T) (R : FormulaTemplate.Ternary)
    {free : SetContext} {Γ : Context signature free}
    (input parameter : SetOpenTerm free) (value : Nat)
    (hDomain : Derives T Γ (C.code_domain.condition (numₘ(value))))
    (hValue : Derives T Γ (R input parameter (numₘ(value))))
    (hEarlier : ∀ index, index < value → Derives T Γ (¬ₘ R input parameter (numₘ(index)))) :
    Derives T Γ (template C.code_domain R input parameter (numₘ(value))) := by
  rw [template_apply, condition]
  apply FirstOrder.Derives.conj_intro hDomain
  apply FirstOrder.Derives.conj_intro hValue
  apply bounded_forall_numeral_intro C.toFiniteCore
  intro index hIndex
  rw [Formula.instantiateTop_neg, body_at R input parameter (numₘ(index))]
  exact hEarlier index hIndex

theorem unique {T : SetTheory} (C : Core T) (R : FormulaTemplate.Ternary)
    {free : SetContext} {Γ : Context signature free}
    (input parameter point : SetOpenTerm free) (value : Nat)
    (hMinimum : Derives T Γ (template C.code_domain R input parameter point))
    (hValue : Derives T Γ (R input parameter (numₘ(value))))
    (hWrong : ∀ index, index ≤ value → index ≠ value → Derives T Γ (¬ₘ R input parameter (numₘ(index)))) :
    Derives T Γ (point ≐ₘ numₘ(value)) := by
  rw [template_apply, condition] at hMinimum
  have hDomain := FirstOrder.Derives.conj_elim_left hMinimum
  have hRest := FirstOrder.Derives.conj_elim_right hMinimum
  refine ObjectLeastWitness.unique C
    (R (input.weakenBound SetSort.set) (parameter.weakenBound SetSort.set) (.bvar .here)) value point
    hDomain ?_ (FirstOrder.Derives.conj_elim_right hRest) ?_ ?_
  · rw [body_at R input parameter point]
    exact FirstOrder.Derives.conj_elim_left hRest
  · rw [body_at R input parameter (numₘ(value))]
    exact hValue
  · intro index hIndex hNe
    rw [body_at R input parameter (numₘ(index))]
    exact hWrong index hIndex hNe

end YesMetaZFC.Automation.ObjectMinimumRelation
end _merged_1_ObjectMinimumRelation

section _merged_2_ObjectRelationBinder
/-! # 对象关系的存在连接

固定模板通过 bound 量词连接，开闭变量只使用内核的类型安全变换。
-/
namespace YesMetaZFC.Automation.ObjectRelationBinder
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

/-- 对原始 bound 正文使用规范 fresh 存在消去。 -/
theorem eliminate {T : SetTheory} {free : SetContext} {Γ : Context signature free}
    (body : SetFormula [SetSort.set] free) {conclusion : SetOpenFormula free}
    (h : Derives T Γ (.existsE SetSort.set body))
    (hCase : Derives T (body.openBoundTop SetSort.set :: FreshVariable.extendContext SetSort.set Γ)
      (conclusion.weakenFree SetSort.set)) : Derives T Γ conclusion := by
  apply FirstOrder.Derives.exists_elim (body := body.openBoundTop SetSort.set) _ hCase
  simpa only [Formula.existsFreeTop_openBoundTop] using h

/-- 三元模板与 fresh 自由扩张交换。 -/
@[simp] theorem weaken_three (R : FormulaTemplate.Ternary) {bound free : SetContext}
    (first second third : SetTerm bound free) :
    (R first second third).weakenFree SetSort.set =
      R (first.weakenFree SetSort.set) (second.weakenFree SetSort.set) (third.weakenFree SetSort.set) := by
  rw [Formula.weakenFree_eq_renameMapped, ← Formula.substituteMapped_of_renaming,
    FormulaTemplate.apply_three_substituteMapped]
  congr 1
  · exact Term.substituteMapped_of_renaming (VariableRenaming.weaken SetSort.set) first
  · exact Term.substituteMapped_of_renaming (VariableRenaming.weaken SetSort.set) second
  · exact Term.substituteMapped_of_renaming (VariableRenaming.weaken SetSort.set) third

@[simp] theorem numeral_at {bound free : SetContext} (number : Nat) (point : SetTerm bound free) :
    (numₘ(number) : SetTerm (SetSort.set :: bound) free).instantiateTop point = numₘ(number) := by
  simp only [Term.instantiateTop, Term.substitute, Substitution.instantiateTop, finite_numeral_term_substituteMapped]

/-- 二元模板的第二槽由顶部 bound 变量填充。 -/
theorem second_at (R : FormulaTemplate.Binary) {free : SetContext}
    (left point : SetOpenTerm free) :
    (R (left.weakenBound SetSort.set) (.bvar .here)).instantiateTop point = R left point := by
  change (R.instantiate (VariableSubstitution.cons (left.weakenBound SetSort.set)
    (VariableSubstitution.cons (.bvar .here) VariableSubstitution.empty))).instantiateTop point =
      R.instantiate (VariableSubstitution.cons left (VariableSubstitution.cons point VariableSubstitution.empty))
  rw [FormulaTemplate.instantiate_top]
  congr
  funext sort entry
  cases entry with
  | here => simp [VariableSubstitution.cons]
  | there previous =>
    cases previous with
    | here => rfl
    | there impossible => exact nomatch impossible

/-- 标准参数处的闭三元事实可用于任意自由及局部上下文。 -/
theorem closed_three {T : SetTheory} (R : FormulaTemplate.Ternary) {free : SetContext}
    {Γ : Context signature free} (first second third : Nat)
    (h : Derives T [] (R (numₘ(first)) (numₘ(second)) (numₘ(third) : SetOpenTerm []))) :
    Derives T Γ (R (numₘ(first)) (numₘ(second)) (numₘ(third))) := by
  simpa only [Formula.substituteFree, Formula.substitute, Substitution.free_map,
    FormulaTemplate.apply_three_substituteMapped, finite_numeral_term_substituteMapped]
    using ObjectLeastWitness.closed (free := free) (Γ := Γ) h

theorem closed_three_negative {T : SetTheory} (R : FormulaTemplate.Ternary) {free : SetContext}
    {Γ : Context signature free} (first second third : Nat)
    (h : Derives T [] (¬ₘ R (numₘ(first)) (numₘ(second)) (numₘ(third) : SetOpenTerm []))) :
    Derives T Γ (¬ₘ R (numₘ(first)) (numₘ(second)) (numₘ(third))) := by
  simpa only [Formula.substituteFree, Formula.substitute, Substitution.free_map,
    Formula.substituteMapped, FormulaTemplate.apply_three_substituteMapped,
    finite_numeral_term_substituteMapped]
    using ObjectLeastWitness.closed (free := free) (Γ := Γ) h

end YesMetaZFC.Automation.ObjectRelationBinder
end _merged_2_ObjectRelationBinder
