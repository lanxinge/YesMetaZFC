import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.IntrinsicQuantifier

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
theoremₛ closed {T : SetTheory} {free : SetContext} {Γ : Context signature free}
    {formula : SetSentence} (h : Derives T [] formula) :
    Derives T Γ (formula.substituteFree (VariableSubstitution.empty : VariableSubstitution signature [] [] free)) := by
  exact .of_provable (FirstOrder.Derives.free_substitution
    (VariableSubstitution.empty : VariableSubstitution signature [] [] free) h)

/-- 只消费有限个负实例，排除码域内的全部错误最小见证。 -/
theoremₛ unique {T} (C : Core T) {free} {Γ}
    (body : SetFormula [SetSort.set] free) (value : Nat) (point : SetOpenTerm free)
    (hDomain : Derives T Γ (C.code_domain.condition point))
    (hPoint : Derives T Γ (body.instantiateTop point))
    (hEarlier : Derives T Γ (set_levy_bound.boundedForall point (¬ₘ body)))
    (hValue : Derives T Γ (body.instantiateTop (numₘ(value))))
    (hWrong : ∀ index, index ≤ value → index ≠ value → Derives T Γ (¬ₘ body.instantiateTop (numₘ(index)))) :
    Derives T Γ (point ≐ₘ numₘ(value)) := by
  refine C.cut_elim value point (point ≐ₘ numₘ(value)) hDomain ?_ ?_
  · intro index hIndex
    by_cases he : index = value
    · subst index
      exact .assumption List.mem_cons_self
    · -- 错误的标准数码会同时满足正文及其否定。
      exact .falsum_elim (.neg_elim
        (.eq_subst (body := body) (.assumption List.mem_cons_self) hPoint.context_weaken_cons)
        (hWrong index hIndex he).context_weaken_cons)
  · -- 若候选严格更大，最小性将排除已经给定的正确数码。
    have hn := bounded_forall_elim (Γ := (numₘ(value) ∈ₘ point) :: Γ) point (¬ₘ body) (numₘ(value))
      hEarlier.context_weaken_cons (.assumption List.mem_cons_self)
    rw [Formula.instantiateTop_neg] at hn
    exact .falsum_elim (.neg_elim hValue.context_weaken_cons hn)

end YesMetaZFC.Automation.ObjectLeastWitness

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

@[simp] theoremₛ condition_substituteMapped (D : Delta0CodeDomain) (R : FormulaTemplate.Ternary)
    {sb sf tb tf : SetContext} (input parameter output : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (condition D R input parameter output).substituteMapped bs fs =
      condition D R (input.substituteMapped bs fs) (parameter.substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp [condition, Formula.LevyBound.boundedForall, Formula.LevyBound.membership,
    Formula.substituteMapped, Term.substituteMapped, Arguments.substituteMapped,
    VariableSubstitution.liftBound]

noncomputable def template (D : Delta0CodeDomain) (R : FormulaTemplate.Ternary) : FormulaTemplate.Ternary where
  body := condition D R (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))

@[simp] theoremₛ template_apply (D R)
    {bound free} (input parameter output : SetTerm bound free) :
    template D R input parameter output = condition D R input parameter output := by
  simp [template, FormulaTemplate.apply_three, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

@[simp] theoremₛ body_at (R) {free}
    (input parameter output : SetOpenTerm free) :
    (R (input.weakenBound SetSort.set) (parameter.weakenBound SetSort.set)
      (.bvar .here)).instantiateTop output = R input parameter output := by
  rw [FormulaTemplate.apply_three_instantiateTop_arguments,
    Term.instantiateTop_weakenBound, Term.instantiateTop_weakenBound]
  rfl

theoremₛ positive {T} (C : Core T) (R)
    {free} {Γ}
    (input parameter) (value : Nat)
    (hDomain : Derives T Γ (C.code_domain.condition (numₘ(value))))
    (hValue : Derives T Γ (R input parameter (numₘ(value))))
    (hEarlier : ∀ index, index < value → Derives T Γ (¬ₘ R input parameter (numₘ(index)))) :
    Derives T Γ (template C.code_domain R input parameter (numₘ(value))) := by
  rw [template_apply, condition]
  refine .conj_intro hDomain (.conj_intro hValue ?_)
  apply bounded_forall_numeral_intro C.toFiniteCore
  intro index hIndex
  rw [Formula.instantiateTop_neg, body_at]
  exact hEarlier index hIndex

theoremₛ unique .. (C R)
    (input parameter point : SetOpenTerm free) (value)
    (hMinimum : Derives T Γ (template C.code_domain R input parameter point))
    (hValue)
    (hWrong : ∀ index, index ≤ value → index ≠ value → Derives T Γ (¬ₘ R input parameter (numₘ(index)))) :
    Derives T Γ (point ≐ₘ numₘ(value)) := by
  rw [template_apply, condition] at hMinimum
  refine ObjectLeastWitness.unique C
    (R (input.weakenBound SetSort.set) (parameter.weakenBound SetSort.set) (.bvar .here)) value point
    hMinimum.conj_elim_left ?_ hMinimum.conj_elim_right.conj_elim_right ?_ ?_
  · rw [body_at]
    exact hMinimum.conj_elim_right.conj_elim_left
  · rwa [body_at]
  · intro i hi hne
    rw [body_at]
    exact hWrong i hi hne

end YesMetaZFC.Automation.ObjectMinimumRelation

/-! # 对象关系的存在连接

固定模板通过 bound 量词连接，开闭变量只使用内核的类型安全变换。
-/
namespace YesMetaZFC.Automation.ObjectRelationBinder
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

/-- 对原始 bound 正文使用规范 fresh 存在消去。 -/
theoremₛ eliminate {T : SetTheory} {free : SetContext} {Γ : Context signature free}
    (body : SetFormula [SetSort.set] free) {conclusion : SetOpenFormula free}
    (h : Derives T Γ (.existsE SetSort.set body))
    (hCase : Derives T (body.openBoundTop SetSort.set :: FreshVariable.extendContext SetSort.set Γ)
      (conclusion.weakenFree SetSort.set)) : Derives T Γ conclusion := by
  rw [← Formula.existsFreeTop_openBoundTop] at h
  exact FirstOrder.Derives.exists_elim h hCase

/-- 三元模板与 fresh 自由扩张交换。 -/
@[simp] theoremₛ weaken_three (R : FormulaTemplate.Ternary) {bound free}
    (first second third : SetTerm bound free) :
    (R first second third).weakenFree SetSort.set =
      R (first.weakenFree SetSort.set) (second.weakenFree SetSort.set) (third.weakenFree SetSort.set) := by
  rw [Formula.weakenFree_eq_renameMapped, ← Formula.substituteMapped_of_renaming,
    FormulaTemplate.apply_three_substituteMapped]
  congr 1 <;> rw [Term.substituteMapped_of_renaming] <;> rfl

@[simp] theoremₛ numeral_at {bound free} (number : Nat) (point : SetTerm bound free) :
    (numₘ(number) : SetTerm (SetSort.set :: bound) free).instantiateTop point = numₘ(number) := by
  simp only [Term.instantiateTop, Term.substitute, Substitution.instantiateTop, finite_numeral_term_substituteMapped]

/-- 二元模板的第二槽由顶部 bound 变量填充。 -/
theoremₛ second_at (R : FormulaTemplate.Binary) {free}
    (left point : SetOpenTerm free) :
    (R (left.weakenBound SetSort.set) (.bvar .here)).instantiateTop point = R left point := by
  change (R.apply_two (left.weakenBound SetSort.set) (.bvar .here)).substituteMapped
    (VariableSubstitution.instantiateTop point) VariableSubstitution.freeId = R.apply_two left point
  rw [FormulaTemplate.apply_two_substituteMapped]
  congr 1
  exact Term.instantiateTop_weakenBound point left

/-- 标准参数闭三元模板在任意自由上下文下的代换化简。 -/
private theoremₛ substituteFree_three (R : FormulaTemplate.Ternary) {free : SetContext}
    (first second third : Nat) :
    (R (numₘ(first)) (numₘ(second)) (numₘ(third) : SetOpenTerm [])).substituteFree
      (VariableSubstitution.empty : VariableSubstitution signature [] [] free) =
      R (numₘ(first)) (numₘ(second)) (numₘ(third)) := by
  simp only [Formula.substituteFree, Formula.substitute, Substitution.free_map,
    FormulaTemplate.apply_three_substituteMapped, finite_numeral_term_substituteMapped]

/-- 标准参数处的闭三元事实可用于任意自由及局部上下文。 -/
theoremₛ closed_three {T : SetTheory} (R) {free : SetContext}
    {Γ : Context signature free} (first second third : Nat)
    (h : Derives T [] (R (numₘ(first)) (numₘ(second)) (numₘ(third) : SetOpenTerm []))) :
    Derives T Γ (R (numₘ(first)) (numₘ(second)) (numₘ(third))) := by
  have hClosed := ObjectLeastWitness.closed (free := free) (Γ := Γ) h
  rwa [substituteFree_three] at hClosed

theoremₛ closed_three_negative {T : SetTheory} (R) {free : SetContext}
    {Γ : Context signature free} (first second third)
    (h : Derives T [] (¬ₘ R (numₘ(first)) (numₘ(second)) (numₘ(third) : SetOpenTerm []))) :
    Derives T Γ (¬ₘ R (numₘ(first)) (numₘ(second)) (numₘ(third))) := by
  have hClosed := ObjectLeastWitness.closed (free := free) (Γ := Γ) h
  rwa [Formula.substituteFree_neg_m, substituteFree_three] at hClosed

end YesMetaZFC.Automation.ObjectRelationBinder
