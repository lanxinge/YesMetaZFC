import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectNumeralSyntax
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectSyntaxTransformConcrete
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectRelationBinder

/-! # 当前 quotation 的保参数数码自代入关系

先构造 numeral 项码，再用完整同时自由代入图替换首槽，尾部参数逐槽恒等。
每个有限参数上下文对应一个三元模板；正负推导与对象唯一性复用原图和最小见证层。
-/
namespace YesMetaZFC.Automation.ObjectDiagonal
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT IntrinsicQuotation QuineEncoding ObjectHorn
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

noncomputable abbrev UnaryFormula := SetOpenFormula [SetSort.set]
noncomputable abbrev ParameterFormula_m (parameters : SetContext) := SetOpenFormula (SetSort.set :: parameters)

/-- 空参数时保留原空替换；非空参数逐槽恒等。 -/
noncomputable def parameterIdentity_m : (parameters : SetContext) → VariableSubstitution signature parameters [] parameters
  | [] => VariableSubstitution.empty
  | _ :: _ => VariableSubstitution.freeId

theoremₛ parameterIdentity_apply_m {parameters : SetContext} {s : SetSort} (v : Variable parameters s) :
    parameterIdentity_m parameters v = .fvar v := by
  cases parameters with
  | nil => cases v
  | cons s ps => rfl

noncomputable def parameterCodes_m (parameters : SetContext) : List Nat :=
  (SyntaxEncode.argumentsList (SyntaxEncode.substitutionArguments parameters
    (parameterIdentity_m parameters))).map treeValue

noncomputable def code {parameters : SetContext} (body : ParameterFormula_m parameters) : Nat :=
  treeValue (SyntaxEncode.formula body)
noncomputable def instantiate {parameters : SetContext} (body : ParameterFormula_m parameters)
    (number : Nat) : SetOpenFormula parameters :=
  body.substituteFree (VariableSubstitution.cons (numₘ(number)) (parameterIdentity_m parameters))
noncomputable def value {parameters : SetContext} (body : ParameterFormula_m parameters) (number : Nat) : Nat :=
  treeValue (SyntaxEncode.formula (instantiate body number))

theoremₛ instantiate_eq_m {parameters} (body : ParameterFormula_m parameters) (number : Nat) :
    instantiate body number = body.instantiateFreeTop (numₘ(number)) := by
  simp only [instantiate, Formula.substituteFree, Formula.substitute,
    Substitution.free_map, Formula.instantiateFreeTop, Substitution.instantiateFreeTop]
  congr 1
  funext s v
  cases v with
  | here => rfl
  | there v => exact parameterIdentity_apply_m v

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 已有支撑公理的具体能力包；没有加入任何额外理论公理。 -/
structure Support (T : SetTheory) where
  certificate : CertificateCore T
  core : Core T
  sequences : FiniteSequenceGraphSupport T
  power : ∀ {φ}, power_set_operator_theory φ → T φ
  infinity : ∀ {φ}, infinity_theory φ → T φ
  numeral_domain : ∀ number, Derives T [] (core.code_domain.condition (numₘ(number) : Code))

noncomputable def numeral : FormulaTemplate.Ternary where
  body := ObjectNumeralSyntax.condition (.fvar .here) (.fvar (.there (.there .here)))
@[simp] theoremₛ numeral_apply {bound free} (input parameter output : SetTerm bound free) :
    numeral input parameter output = ObjectNumeralSyntax.condition input output := by
  simp [numeral, FormulaTemplate.apply_three, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

noncomputable def substitutionCondition {parameters : SetContext} {bound free : SetContext}
    (input parameter output : SetTerm bound free) : SetFormula bound free :=
  ObjectSyntaxTransform.condition (numₘ(3)) (numₘ(0))
    (structural_list_code_term (parameter :: (parameterCodes_m parameters).map (fun n => numₘ(n)))) input output
@[simp] theoremₛ substitutionCondition_substituteMapped {parameters : SetContext} {sb sf tb tf : SetContext}
    (input parameter output : SetTerm sb sf) (bs : VariableSubstitution signature sb tb tf)
    (fs : VariableSubstitution signature sf tb tf) :
    (substitutionCondition (parameters := parameters) input parameter output).substituteMapped bs fs =
      substitutionCondition (parameters := parameters) (input.substituteMapped bs fs)
        (parameter.substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp [substitutionCondition, List.map_map, Function.comp_def]

noncomputable def substitution {parameters : SetContext} : FormulaTemplate.Ternary where
  body := substitutionCondition (parameters := parameters) (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))
@[simp] theoremₛ substitution_apply {parameters} {bound free} (input parameter output) :
    substitution (parameters := parameters) input parameter output =
      substitutionCondition (parameters := parameters) input parameter output := by
  simp [substitution, FormulaTemplate.apply_three, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

/-- 只改写替换表一栏，模式、深度、输入码和候选输出码保持不变。 -/
private theoremₛ substitution_row_m {parameters} {T} (C : CertificateCore T) (input parameter output : Nat) :
    Derives T ([] : Context signature [])
      (IntrinsicQuotation.node 3 [numₘ(3), numₘ(0),
        numₘ(listValue (parameter :: parameterCodes_m parameters)), numₘ(input), numₘ(output)] ≐ₘ
      IntrinsicQuotation.node 3 [numₘ(3), numₘ(0),
        structural_list_code_term ((parameter :: parameterCodes_m parameters).map (fun n => numₘ(n))),
        numₘ(input), numₘ(output)]) :=
  node_congr 3 (.cons (.eq_refl _) (.cons (.eq_refl _)
    (.cons (.eq_symm (numeral_list_evaluate C (parameter :: parameterCodes_m parameters)))
      (.cons (.eq_refl _) (.cons (.eq_refl _) .nil)))))

private theoremₛ substitution_checked .. (body) (number output : Nat) :
    ObjectSyntaxTransform.checked 3 0
      (listValue (ObjectNumeralSyntax.value number :: parameterCodes_m parameters))
      (code body) output = true ↔ value body number = output := by
  simpa only [code, value, instantiate, ← ObjectNumeralSyntax.value_encode_m, SyntaxEncode.substitutionArguments,
    SyntaxEncode.argumentsList, VariableSubstitution.cons, List.map_cons, parameterCodes_m]
    using ObjectSyntaxTransform.checked_substituteFree body
      (VariableSubstitution.cons (numₘ(number) : SetOpenTerm parameters) (parameterIdentity_m parameters)) output

theoremₛ numeral_positive {T} (S : Support T) (number) :
    Derives T [] (numeral (numₘ(number)) (numₘ(0)) (numₘ(ObjectNumeralSyntax.value number) : Code)) := by
  rw [numeral_apply]
  balance [ObjectNumeralSyntax.positive S.certificate S.sequences, S.power, S.infinity]

theoremₛ numeral_negative {T} (S number output) (h : ObjectNumeralSyntax.value number ≠ output) :
    Derives T [] (¬ₘ numeral (numₘ(number)) (numₘ(0)) (numₘ(output) : Code)) := by
  rw [numeral_apply]
  balance [ObjectNumeralSyntax.negative, S.certificate, S.sequences.toArithmeticSupport]

theoremₛ substitution_positive .. {T} (S body number) :
    Derives T [] (substitution (parameters := parameters) (numₘ(code body))
      (numₘ(ObjectNumeralSyntax.value number)) (numₘ(value body number) : Code)) := by
  rw [substitution_apply]
  change Derives T [] (ObjectHorn.condition ObjectSyntaxTransform.rules _)
  have h := ObjectSyntaxTransform.positive S.certificate S.sequences S.power S.infinity _ _ _ _ _
    ((substitution_checked body number _).mpr rfl)
  exact ObjectHorn.transport ObjectSyntaxTransform.rules
    (substitution_row_m (parameters := parameters) S.certificate (code body) (ObjectNumeralSyntax.value number)
      (value body number)) h

theoremₛ substitution_negative .. {T} (S body) (number output : Nat)
    (h : value body number ≠ output) :
    Derives T [] (¬ₘ substitution (parameters := parameters) (numₘ(code body))
      (numₘ(ObjectNumeralSyntax.value number)) (numₘ(output) : Code)) := by
  rw [substitution_apply]
  change Derives T [] (¬ₘ ObjectHorn.condition ObjectSyntaxTransform.rules _)
  have hCheck : ObjectSyntaxTransform.checked 3 0
      (listValue (ObjectNumeralSyntax.value number :: parameterCodes_m parameters)) (code body) output = false :=
    Bool.eq_false_iff.mpr (fun hTrue => h ((substitution_checked body number output).mp hTrue))
  have h := ObjectSyntaxTransform.negative S.certificate S.sequences.toArithmeticSupport _ _ _ _ _ hCheck
  exact ObjectHorn.transport_negative ObjectSyntaxTransform.rules
    (substitution_row_m (parameters := parameters) S.certificate (code body) (ObjectNumeralSyntax.value number) output) h

end YesMetaZFC.Automation.ObjectDiagonal

/-! # 当前 quotation 的具体自代入对象关系

两层最小输出依次确定数码项和保留尾部参数的首槽自由代入结果。唯一性覆盖任意对象见证，
只使用码域切分和标准候选输出的正负推导。
-/
namespace YesMetaZFC.Automation.ObjectDiagonal
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT IntrinsicQuotation QuineEncoding
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false
set_option maxRecDepth 4096
variable {parameters : SetContext}

noncomputable abbrev minimumNumeral (D : Delta0CodeDomain) := ObjectMinimumRelation.template D numeral
noncomputable abbrev minimumSubstitution (D : Delta0CodeDomain) {parameters : SetContext} :=
  ObjectMinimumRelation.template D (substitution (parameters := parameters))

private theoremₛ domain_open {T : SetTheory} (S : Support T) {free : SetContext}
    {Γ : Context signature free} (number : Nat) :
    Derives T Γ (S.core.code_domain.condition (numₘ(number))) := by
  simpa only [Formula.substituteFree, Formula.substitute, Substitution.free_map,
    FormulaTemplate.apply_one_substituteMapped, finite_numeral_term_substituteMapped]
    using ObjectLeastWitness.closed (free := free) (Γ := Γ) (S.numeral_domain number)

theoremₛ minimum_numeral_positive {T : SetTheory} (S) {free : SetContext}
    {Γ : Context signature free} (number) :
    Derives T Γ (minimumNumeral S.core.code_domain (numₘ(number)) (numₘ(0)) (numₘ(ObjectNumeralSyntax.value number))) := by
  apply ObjectMinimumRelation.positive S.core numeral _ _ _ (domain_open S _)
    (ObjectRelationBinder.closed_three numeral _ _ _ (numeral_positive S number))
  intro index hIndex
  balance [ObjectRelationBinder.closed_three_negative, numeral_negative, Nat.ne_of_gt]

theoremₛ minimum_numeral_unique .. (S) {free}
    {Γ} (number) (point : SetOpenTerm free)
    (h : Derives T Γ (minimumNumeral S.core.code_domain (numₘ(number)) (numₘ(0)) point)) :
    Derives T Γ (point ≐ₘ numₘ(ObjectNumeralSyntax.value number)) := by
  apply ObjectMinimumRelation.unique S.core numeral _ _ point _ h
    (ObjectRelationBinder.closed_three numeral _ _ _ (numeral_positive S number))
  intro index _ hNe
  balance [ObjectRelationBinder.closed_three_negative, numeral_negative, Ne.symm]

theoremₛ minimum_substitution_positive {T : SetTheory} (S) {free : SetContext}
    {Γ : Context signature free} (body : ParameterFormula_m parameters) (number) :
    Derives T Γ (minimumSubstitution S.core.code_domain (parameters := parameters) (numₘ(code body))
      (numₘ(ObjectNumeralSyntax.value number)) (numₘ(value body number))) := by
  apply ObjectMinimumRelation.positive S.core (substitution (parameters := parameters)) _ _ _ (domain_open S _)
    (ObjectRelationBinder.closed_three (substitution (parameters := parameters)) _ _ _ (substitution_positive S body number))
  intro index hIndex
  balance [ObjectRelationBinder.closed_three_negative, substitution_negative, Nat.ne_of_gt]

theoremₛ minimum_substitution_unique .. (S) {free}
    {Γ} (body number point)
    (h : Derives T Γ (minimumSubstitution S.core.code_domain (parameters := parameters) (numₘ(code body))
      (numₘ(ObjectNumeralSyntax.value number)) point)) :
    Derives T Γ (point ≐ₘ numₘ(value body number)) := by
  apply ObjectMinimumRelation.unique S.core (substitution (parameters := parameters)) _ _ point _ h
    (ObjectRelationBinder.closed_three (substitution (parameters := parameters)) _ _ _ (substitution_positive S body number))
  intro index _ hNe
  balance [ObjectRelationBinder.closed_three_negative, substitution_negative, Ne.symm]

noncomputable def relationBody (D : Delta0CodeDomain) {parameters : SetContext} {bound free : SetContext}
    (input output : SetTerm bound free) : SetFormula (SetSort.set :: bound) free :=
  minimumNumeral D (input.weakenBound SetSort.set) (numₘ(0)) (.bvar .here) ∧ₘ
    minimumSubstitution D (parameters := parameters) (input.weakenBound SetSort.set) (.bvar .here) (output.weakenBound SetSort.set)

noncomputable def condition (D : Delta0CodeDomain) {parameters : SetContext} {bound free : SetContext}
    (input output : SetTerm bound free) : SetFormula bound free :=
  .existsE SetSort.set (relationBody D (parameters := parameters) input output)

@[simp] theoremₛ condition_substituteMapped (D : Delta0CodeDomain) {sb sf tb tf : SetContext}
    (input output : SetTerm sb sf) (bs : VariableSubstitution signature sb tb tf)
    (fs : VariableSubstitution signature sf tb tf) :
    (condition D (parameters := parameters) input output).substituteMapped bs fs =
      condition D (parameters := parameters) (input.substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp only [condition, relationBody, Formula.substituteMapped,
    FormulaTemplate.apply_three_substituteMapped, Term.substituteMapped_weakenBound,
    finite_numeral_term_substituteMapped, Term.substituteMapped, VariableSubstitution.liftBound]

noncomputable def relation (D : Delta0CodeDomain) {parameters : SetContext} : FormulaTemplate.Binary where
  body := condition D (parameters := parameters) (.fvar .here) (.fvar (.there .here))

@[simp] theoremₛ relation_apply (D) {bound free}
    (input output : SetTerm bound free) :
    relation D (parameters := parameters) input output = condition D (parameters := parameters) input output := by
  simp [relation, FormulaTemplate.apply_two, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

@[simp] theoremₛ relationBody_at (D) {free}
    (input output point : SetOpenTerm free) :
    (relationBody D (parameters := parameters) input output).instantiateTop point =
      (minimumNumeral D input (numₘ(0)) point ∧ₘ minimumSubstitution D (parameters := parameters) input point output) := by
  simp only [relationBody, Formula.instantiateTop_conj,
    FormulaTemplate.apply_three_instantiateTop_arguments, Term.instantiateTop_weakenBound,
    ObjectRelationBinder.numeral_at]
  rfl

@[simp] theoremₛ relationBody_open (D) {free}
    (input output) :
    Formula.openBoundTop (σ := signature) SetSort.set (relationBody D (parameters := parameters) input output) =
      (minimumNumeral D (input.weakenFree SetSort.set) (numₘ(0)) (.fvar .here) ∧ₘ
        minimumSubstitution D (parameters := parameters) (input.weakenFree SetSort.set) (.fvar .here) (output.weakenFree SetSort.set)) := by
  simp only [relationBody, Formula.openBoundTop_eq_instantiateTop_weakenFree,
    Formula.weakenFree_conj, ObjectRelationBinder.weaken_three,
    finite_numeral_term_weakenFree, Term.weakenFree_bvar,
    ← Term.weakenFree_weakenBound SetSort.set SetSort.set input,
    ← Term.weakenFree_weakenBound SetSort.set SetSort.set output,
    Formula.instantiateTop_conj, FormulaTemplate.apply_three_instantiateTop_arguments,
    ObjectRelationBinder.numeral_at, Term.instantiateTop_weakenBound]
  rfl

theoremₛ positive {T : SetTheory} (S) {free : SetContext}
    {Γ : Context signature free} (body) :
    Derives T Γ (relation S.core.code_domain (parameters := parameters) (numₘ(code body)) (numₘ(value body (code body)))) := by
  rw [relation_apply, condition]
  apply FirstOrder.Derives.exists_intro (numₘ(ObjectNumeralSyntax.value (code body)))
  rw [relationBody_at]
  exact FirstOrder.Derives.conj_intro (minimum_numeral_positive S _)
    (minimum_substitution_positive S body _)

theoremₛ unique .. (S) {free}
    {Γ} (body point)
    (h : Derives T Γ (relation S.core.code_domain (parameters := parameters) (numₘ(code body)) point)) :
    Derives T Γ (point ≐ₘ numₘ(value body (code body))) := by
  rw [relation_apply, condition] at h
  apply ObjectRelationBinder.eliminate _ h
  rw [relationBody_open]
  simp only [finite_numeral_term_weakenFree, Formula.weakenFree_equal]
  -- 先由第一分量确定替换项，再把它代入第二分量的唯一性证明。
  let R := minimumSubstitution S.core.code_domain (parameters := parameters)
  let y := point.weakenFree SetSort.set
  let B : SetFormula [SetSort.set] (SetSort.set :: free) :=
    R (numₘ(code body)) (.bvar .here) (y.weakenBound SetSort.set)
  have at_x (x : SetOpenTerm (SetSort.set :: free)) :
      B.instantiateTop x = R (numₘ(code body)) x y := by
    simp only [B, FormulaTemplate.apply_three_instantiateTop_arguments,
      ObjectRelationBinder.numeral_at, Term.instantiateTop_weakenBound]
    rfl
  apply minimum_substitution_unique S body (code body) y
  rw [← at_x]
  apply FirstOrder.Derives.eq_subst (body := B) (left := .fvar .here)
  · exact minimum_numeral_unique S _ _ (.conj_elim_left (.assumption List.mem_cons_self))
  · rw [at_x]
    exact .conj_elim_right (.assumption List.mem_cons_self)

/-- 自代入关系可把存在量词中的任意正文传到实际的 quotation 项上。
消去见证时使用对象唯一性，因此不要求见证来自标准数码。 -/
theorem exists_at_quote_m {T : SetTheory} (S : Support T) (A : ParameterFormula_m parameters)
    {free : SetContext} {Γ : Context signature free} (B : SetFormula [SetSort.set] free)
    (q : SetOpenTerm free) (hq : Derives T Γ (q ≐ₘ numₘ(value A (code A)))) :
    Derives T Γ ((.existsE SetSort.set
      (relation S.core.code_domain (parameters := parameters)
        ((numₘ(code A) : SetOpenTerm free).weakenBound SetSort.set) (.bvar .here) ∧ₘ B)) ↔ₘ
      B.instantiateTop q) := by
  -- 先消去唯一的自代入输出，再沿 q 的求值等式替换。
  refine Metatheory.Derives.iff_trans ?_ (Metatheory.Derives.equality_iff_of_equality B hq.eq_symm)
  apply FirstOrder.Derives.iff_intro
  · apply ObjectRelationBinder.eliminate _ (.assumption List.mem_cons_self)
    rw [Formula.openBoundTop_eq_instantiateTop_weakenFree, Formula.weakenFree_conj,
      FormulaTemplate.apply_two_weakenFree, Term.weakenFree_bvar,
      ← Term.weakenFree_weakenBound, Formula.instantiateTop_conj, ObjectRelationBinder.second_at,
      ← Formula.instantiateTop_weakenFree]
    simp only [finite_numeral_term_weakenFree]
    apply FirstOrder.Derives.eq_subst (body := B.weakenFree SetSort.set) (left := .fvar .here)
    · exact unique S A _ (.conj_elim_left (.assumption List.mem_cons_self))
    · exact .conj_elim_right (.assumption List.mem_cons_self)
  · apply FirstOrder.Derives.exists_intro (numₘ(value A (code A)))
    rw [Formula.instantiateTop_conj, ObjectRelationBinder.second_at]
    exact .conj_intro (positive S A) (.assumption List.mem_cons_self)

end YesMetaZFC.Automation.ObjectDiagonal
