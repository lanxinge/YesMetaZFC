import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectNumeralEvaluation
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.InternalNumeralQuantifiers
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.InternalNumeralOrderRules
import YesMetaZFC.Model.ZFC.Pure.PureSourceArithmeticRecurrence

section _merged_0_InternalNumeralEvaluation
/-! # 二元项求值的可分离数码归纳

固定的二元项只需自然数封闭性、最终阶段对应及实际零／后继证明构造。
三个数码槽位共用受限量词，不使用任意外部性质归纳。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
open Nonlogical.BasicSetTheory PureFinalArithmetic PureSourceCoding PureSourceInfinity PureSourceNumerals
open PureSourceInstantiation ReducedProofCodeSemantics
open _root_.YesMetaZFC.Automation RelationalTranslation
set_option autoImplicit false
set_option maxHeartbeats 30000
attribute [local irreducible] ReducedProofPresentation.presentation
universe x
variable {𝒩 : Structure.{0,0,0,x} signature}

noncomputable abbrev BinaryTerm := ObjectNumeralEvaluation.BinaryTerm

noncomputable def binaryValue (𝒩 : Structure.{0,0,0,x} signature) (operation : BinaryTerm) (left right : 𝒩.Carrier .set) :=
  operation.eval (templateEnv (.cons left (.cons right .nil)) : Env 𝒩 [] [.set,.set])

noncomputable def evaluationValues {α : Type x} (first second result : α) :=
  ObjectCodeInstantiation.prepend result (ObjectCodeInstantiation.prepend first (fun _ => second))

noncomputable def evaluationCode (𝒩 : Structure.{0,0,0,x} signature) (operation : BinaryTerm) (first second result : 𝒩.Carrier .set) :=
  formula 𝒩 (evaluationValues first second result) (ObjectNumeralEvaluation.body operation)

theorem termAt_eval {bound free : SetContext} (env : Env 𝒩 bound free)
    (operation : BinaryTerm) (left right : SetTerm bound free) :
    (ObjectNumeralEvaluation.termAt operation left right).eval env = binaryValue 𝒩 operation (left.eval env) (right.eval env) := by
  change (operation.substitute (.map VariableSubstitution.empty
    (VariableSubstitution.cons left (VariableSubstitution.cons right VariableSubstitution.empty)))).eval env = _
  rw [Term.eval_substitute]
  apply congrArg (fun env => operation.eval env)
  apply Env.ext
  · intro sort entry; cases entry
  · intro sort entry
    cases entry with
    | here => rfl
    | there entry => cases entry with
      | here => rfl
      | there entry => cases entry

theorem evaluationAt_satisfies {bound free : SetContext} (env : Env 𝒩 bound free)
    (operation : BinaryTerm) (left right : SetTerm bound free) :
    (ObjectNumeralEvaluation.atPair ReducedProofPresentation.presentation.graph operation left right).satisfies env ↔
      ∀ first, mem 𝒩 first (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 (left.eval env) first →
      ∀ second, mem 𝒩 second (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 (right.eval env) second →
      ∀ result, mem 𝒩 result (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 (binaryValue 𝒩 operation (left.eval env) (right.eval env)) result →
        ProvableCode 𝒩 (evaluationCode 𝒩 operation first second result) := by
  simp only [ObjectNumeralEvaluation.atPair, forallNumeral_satisfies, provableCode_satisfies,
    termAt_eval, formula_eval, Term.eval_weakenFree, ObjectNumeralReflection.map_prepend]
  rfl

theorem evaluationAll_satisfies {bound free : SetContext} (env : Env 𝒩 bound free)
    (operation : BinaryTerm) (right : SetTerm bound free) :
    (ObjectNumeralEvaluation.atRight ReducedProofPresentation.presentation.graph operation right).satisfies env ↔
      ∀ left, mem 𝒩 left (w 𝒩) →
      ∀ first, mem 𝒩 first (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 left first →
      ∀ second, mem 𝒩 second (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 (right.eval env) second →
      ∀ result, mem 𝒩 result (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 (binaryValue 𝒩 operation left (right.eval env)) result →
        ProvableCode 𝒩 (evaluationCode 𝒩 operation first second result) := by
  simp only [ObjectNumeralEvaluation.atRight, forallNatural_satisfies, evaluationAt_satisfies, Term.eval_weakenFree]
  rfl

theorem evaluationValues_natural {first second result : 𝒩.Carrier .set}
    (hf : mem 𝒩 first (w 𝒩)) (hs : mem 𝒩 second (w 𝒩)) (ho : mem 𝒩 result (w 𝒩)) :
    ∀ i, mem 𝒩 (evaluationValues first second result i) (w 𝒩) := by
  intro i; cases i with
  | zero => exact ho
  | succ i => cases i <;> assumption

theorem evaluationAll_agrees (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory) (operation : BinaryTerm)
    (hClosed : ∀ left right, mem 𝒩 left (w 𝒩) → mem 𝒩 right (w 𝒩) → mem 𝒩 (binaryValue 𝒩 operation left right) (w 𝒩))
    (hAgree : ∀ left right, mem 𝒩 left (w 𝒩) → mem 𝒩 right (w 𝒩) →
      binaryValue 𝒩 operation left right = binaryValue (canonical h𝒩) operation left right)
    {right : 𝒩.Carrier .set} (hr : mem 𝒩 right (w 𝒩)) :
    (ObjectNumeralEvaluation.atRight ReducedProofPresentation.presentation.graph operation (.fvar .here)).satisfies
      (templateEnv (.cons right .nil) : Env 𝒩 [] [.set]) ↔
    (ObjectNumeralEvaluation.atRight ReducedProofPresentation.presentation.graph operation (.fvar .here)).satisfies
      (templateEnv (.cons right .nil) : Env (canonical h𝒩) [] [.set]) := by
  rw [evaluationAll_satisfies, evaluationAll_satisfies]
  apply forall_congr'; intro left
  change (mem 𝒩 left (w 𝒩) → _) ↔ (mem 𝒩 left (w (canonical h𝒩)) → _)
  rw [← omega_agrees h𝒩]
  apply imp_congr_right; intro hl
  apply forall_congr'; intro first
  apply imp_congr_right; intro hf
  apply imp_congr (PureSourceNumeralSyntax.agrees h𝒩 hl hf)
  apply forall_congr'; intro second
  apply imp_congr_right; intro hs
  apply imp_congr (PureSourceNumeralSyntax.agrees h𝒩 hr hs)
  apply forall_congr'; intro result
  apply imp_congr_right; intro ho
  change (PureSourceNumeralSyntax.Graph 𝒩 (binaryValue 𝒩 operation left right) result → _) ↔
    (PureSourceNumeralSyntax.Graph (canonical h𝒩) (binaryValue (canonical h𝒩) operation left right) result → _)
  rw [← hAgree left right hl hr]
  apply imp_congr (PureSourceNumeralSyntax.agrees h𝒩 (hClosed left right hl hr) ho)
  unfold evaluationCode
  exact (PureSourceLocalTests.provableCode_agreement h𝒩
    (formula_natural h𝒩 (evaluationValues_natural hf hs ho) (ObjectNumeralEvaluation.body operation))).trans
      (iff_of_eq (congrArg (fun code : 𝒩.Carrier .set => ProvableCode (canonical h𝒩) code)
        (formula_agrees h𝒩 (evaluationValues_natural hf hs ho) (ObjectNumeralEvaluation.body operation))))

/-- 后继步可使用任意合法的中间值数码，其存在来自已完成的数码图总性。 -/
theorem evaluation_induction (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory) (operation : BinaryTerm)
    (hClosed : ∀ left right, mem 𝒩 left (w 𝒩) → mem 𝒩 right (w 𝒩) → mem 𝒩 (binaryValue 𝒩 operation left right) (w 𝒩))
    (hAgree : ∀ left right, mem 𝒩 left (w 𝒩) → mem 𝒩 right (w 𝒩) →
      binaryValue 𝒩 operation left right = binaryValue (canonical h𝒩) operation left right)
    (hZero : ∀ left first second result, mem 𝒩 left (w 𝒩) → mem 𝒩 first (w 𝒩) →
      PureSourceNumeralSyntax.Graph 𝒩 left first → mem 𝒩 second (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 (z 𝒩) second →
      mem 𝒩 result (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 (binaryValue 𝒩 operation left (z 𝒩)) result →
      ProvableCode 𝒩 (evaluationCode 𝒩 operation first second result))
    (hStep : ∀ left right first second previous result,
      mem 𝒩 left (w 𝒩) → mem 𝒩 right (w 𝒩) → mem 𝒩 first (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 left first →
      mem 𝒩 second (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 right second →
      mem 𝒩 previous (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 (binaryValue 𝒩 operation left right) previous →
      ProvableCode 𝒩 (evaluationCode 𝒩 operation first second previous) →
      mem 𝒩 result (w 𝒩) → PureSourceNumeralSyntax.Graph 𝒩 (binaryValue 𝒩 operation left (suc 𝒩 right)) result →
      ProvableCode 𝒩 (evaluationCode 𝒩 operation first (PureSourceNumeralSyntax.next 𝒩 second) result))
    {left right first second result : 𝒩.Carrier .set} (hl : mem 𝒩 left (w 𝒩)) (hr : mem 𝒩 right (w 𝒩))
    (hf : mem 𝒩 first (w 𝒩)) (hFirst : PureSourceNumeralSyntax.Graph 𝒩 left first)
    (hs : mem 𝒩 second (w 𝒩)) (hSecond : PureSourceNumeralSyntax.Graph 𝒩 right second)
    (ho : mem 𝒩 result (w 𝒩)) (hResult : PureSourceNumeralSyntax.Graph 𝒩 (binaryValue 𝒩 operation left right) result) :
    ProvableCode 𝒩 (evaluationCode 𝒩 operation first second result) := by
  have hAll := PureSourceInduction.induction h𝒩
    (ObjectNumeralEvaluation.atRight ReducedProofPresentation.presentation.graph operation (.fvar .here)) .nil
    (fun _ h => evaluationAll_agrees h𝒩 operation hClosed hAgree h) (by
      apply (evaluationAll_satisfies _ _ _).mpr
      intro left hl first hf hFirst second hs hSecond result ho hResult
      exact hZero left first second result hl hf hFirst hs hSecond ho hResult) (by
      intro right hr hProperty
      apply (evaluationAll_satisfies _ _ _).mpr
      intro left hl first hf hFirst second hs hSecond result ho hResult
      obtain_dep ⟨prior, hp, hPrior, rfl⟩ := (PureSourceNumeralSyntax.successor_iff h𝒩 hr hs).mp hSecond
      obtain_dep ⟨previous, hv, hPrevious⟩ := PureSourceNumeralSyntax.total h𝒩 (hClosed left right hl hr)
      exact hStep left right first prior previous result hl hr hf hFirst hp hPrior hv hPrevious
        ((evaluationAll_satisfies _ _ _).mp hProperty left hl first hf hFirst prior hp hPrior previous hv hPrevious) ho hResult)
  exact (evaluationAll_satisfies _ _ _).mp (hAll right hr) left hl first hf hFirst second hs hSecond result ho hResult

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
end _merged_0_InternalNumeralEvaluation

section _merged_1_InternalArithmeticRules
/-! # 加乘幂求值的源推导与内部后继证明组合 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
open Nonlogical.BasicSetTheory PureFinalArithmetic PureSourceCoding PureSourceInstantiation PureSourceInfinity PureSourceNumerals
open ReducedProofCodeSemantics InternalNumeralProof
open _root_.YesMetaZFC.Automation RelationalTranslation
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false
set_option maxHeartbeats 80000
attribute [local irreducible] ReducedProofPresentation.presentation ReducedProofCodeSemantics.ProvableCode
universe x
variable {𝒩 : Structure.{0,0,0,x} signature}
noncomputable abbrev ArithmeticOperation := PureSourceArithmetic.Operation

noncomputable def operationTerm (operation : ArithmeticOperation) : BinaryTerm :=
  match operation with
  | .addition => natural_addition_term (.fvar .here) (.fvar (.there .here))
  | .multiplication => natural_multiplication_term (.fvar .here) (.fvar (.there .here))
  | .exponentiation => natural_exponentiation_term (.fvar .here) (.fvar (.there .here))

theorem operation_value (operation : ArithmeticOperation) (left right : 𝒩.Carrier .set) :
    binaryValue 𝒩 (operationTerm operation) left right = PureSourceArithmetic.arithmetic 𝒩 operation left right := by
  cases operation <;> rfl

noncomputable def seedTerm (operation : ArithmeticOperation) : SetOpenTerm [.set] :=
  match operation with
  | .addition => .fvar .here
  | .multiplication => ∅ₘ
  | .exponentiation => Sₘ(∅ₘ)

noncomputable def zeroEvaluationBody (operation : ArithmeticOperation) : SetOpenFormula [.set] :=
  ObjectNumeralEvaluation.termAt (operationTerm operation) (.fvar .here) ∅ₘ ≐ₘ seedTerm operation

theorem zero_evaluation_derives (operation : ArithmeticOperation) : Derives intrinsic_zfc_theory []
    (.imp naturalBody (zeroEvaluationBody operation)) := by
  apply source_complete
  intro 𝒩 h𝒩 env hl
  have h := PureSourceArithmetic.at_zero h𝒩 operation hl
  cases operation <;> exact h

noncomputable def previousEvaluationBody (operation : ArithmeticOperation) : SetOpenFormula [.set,.set,.set,.set] :=
  (ObjectNumeralEvaluation.body (operationTerm operation)).weakenFree SetSort.set

noncomputable def stepEvaluationBody (operation : ArithmeticOperation) : SetOpenFormula [.set,.set,.set,.set] :=
  let previous : SetOpenTerm [.set,.set,.set,.set] := .fvar (.there .here)
  let left : SetOpenTerm [.set,.set,.set,.set] := .fvar (.there (.there .here))
  let output : SetOpenTerm [.set,.set,.set,.set] := .fvar .here
  match operation with
  | .addition => Sₘ(previous) ≐ₘ output
  | .multiplication => natural_addition_term previous left ≐ₘ output
  | .exponentiation => natural_multiplication_term previous left ≐ₘ output

noncomputable def nextEvaluationBody (operation : ArithmeticOperation) : SetOpenFormula [.set,.set,.set,.set] :=
  ObjectNumeralEvaluation.termAt (operationTerm operation) (.fvar (.there (.there .here)))
    Sₘ(.fvar (.there (.there (.there .here)))) ≐ₘ (.fvar .here)

noncomputable def evaluationLeftNatural : SetOpenFormula [.set,.set,.set,.set] := (.fvar (.there (.there .here))) ∈ₘ ωₘ
noncomputable def evaluationRightNatural : SetOpenFormula [.set,.set,.set,.set] := (.fvar (.there (.there (.there .here)))) ∈ₘ ωₘ

theorem successor_evaluation_derives (operation : ArithmeticOperation) : Derives intrinsic_zfc_theory []
    (.imp evaluationLeftNatural (.imp evaluationRightNatural
      (.imp (previousEvaluationBody operation) (.imp (stepEvaluationBody operation) (nextEvaluationBody operation))))) := by
  apply source_complete
  intro 𝒩 h𝒩 env hl hr hp hn
  have h := PureSourceArithmetic.at_successor h𝒩 operation hl hr
  cases operation <;> change _ = _ at hp hn ⊢
  · exact h.trans ((congrArg (suc 𝒩) hp).trans hn)
  · exact h.trans ((congrArg (fun v => sum 𝒩 v _) hp).trans hn)
  · exact h.trans ((congrArg (fun v => product 𝒩 v _) hp).trans hn)

theorem evaluation_numeralValues {left right output first second result : 𝒩.Carrier .set}
    (hl : mem 𝒩 left (w 𝒩)) (hr : mem 𝒩 right (w 𝒩)) (ho : mem 𝒩 output (w 𝒩))
    (hf : mem 𝒩 first (w 𝒩)) (hs : mem 𝒩 second (w 𝒩)) (hv : mem 𝒩 result (w 𝒩))
    (hFirst : PureSourceNumeralSyntax.Graph 𝒩 left first) (hSecond : PureSourceNumeralSyntax.Graph 𝒩 right second)
    (hResult : PureSourceNumeralSyntax.Graph 𝒩 output result) : NumeralValues 𝒩 (evaluationValues first second result) :=
  numeralValues_prepend (pair_numeralValues hl hr hf hs hFirst hSecond) ho hv hResult

/-- 递推等式的证明码由四个合法数码的特化及四次 MP 得到。 -/
theorem evaluation_successor (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory) (operation : ArithmeticOperation)
    {left right first second previous result : 𝒩.Carrier .set}
    (hl : mem 𝒩 left (w 𝒩)) (hr : mem 𝒩 right (w 𝒩))
    (hf : mem 𝒩 first (w 𝒩)) (hFirst : PureSourceNumeralSyntax.Graph 𝒩 left first)
    (hs : mem 𝒩 second (w 𝒩)) (hSecond : PureSourceNumeralSyntax.Graph 𝒩 right second)
    (hp : mem 𝒩 previous (w 𝒩)) (hPrevious : PureSourceNumeralSyntax.Graph 𝒩 (PureSourceArithmetic.arithmetic 𝒩 operation left right) previous)
    (ho : mem 𝒩 result (w 𝒩)) (hResult : PureSourceNumeralSyntax.Graph 𝒩 (PureSourceArithmetic.arithmetic 𝒩 operation left (suc 𝒩 right)) result)
    (hProof : ProvableCode 𝒩 (evaluationCode 𝒩 (operationTerm operation) first second previous))
    (hStep : ProvableCode 𝒩 (formula 𝒩 (ObjectCodeInstantiation.prepend result (evaluationValues first second previous)) (stepEvaluationBody operation))) :
    ProvableCode 𝒩 (evaluationCode 𝒩 (operationTerm operation) first (PureSourceNumeralSyntax.next 𝒩 second) result) := by
  let values := ObjectCodeInstantiation.prepend result (evaluationValues first second previous)
  have hv := numeralValues_prepend
    (evaluation_numeralValues hl hr (PureSourceArithmetic.specification h𝒩 operation hl hr).1 hf hs hp hFirst hSecond hPrevious)
    (PureSourceArithmetic.specification h𝒩 operation hl ((omega_closed h𝒩).2 right hr)).1 ho hResult
  have hLeft : ProvableCode 𝒩 (formula 𝒩 values evaluationLeftNatural) := natural h𝒩 hl hf hFirst
  have hRight : ProvableCode 𝒩 (formula 𝒩 values evaluationRightNatural) := natural h𝒩 hr hs hSecond
  have hPrev : ProvableCode 𝒩 (formula 𝒩 values (previousEvaluationBody operation)) := by
    cases operation <;> exact hProof
  have h := values_modus_ponens (values := values) h𝒩 (stepEvaluationBody operation) (nextEvaluationBody operation) hv hStep
    (values_modus_ponens (values := values) h𝒩 (previousEvaluationBody operation) _ hv hPrev
      (values_modus_ponens (values := values) h𝒩 evaluationRightNatural _ hv hRight
        (values_modus_ponens (values := values) h𝒩 evaluationLeftNatural _ hv hLeft
          (specialize_values h𝒩 _ (successor_evaluation_derives operation) hv))))
  have hShape : formula 𝒩 values (nextEvaluationBody operation) =
      evaluationCode 𝒩 (operationTerm operation) first
        (node 𝒩 2 [(node 𝒩 FunctionSymbol.successor.ctorIdx []), second]) result := by
    cases operation <;> rfl
  rw [hShape, successor_symbol h𝒩] at h
  exact h

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
end _merged_1_InternalArithmeticRules
