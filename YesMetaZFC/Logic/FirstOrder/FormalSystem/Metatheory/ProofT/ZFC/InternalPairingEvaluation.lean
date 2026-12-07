import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.InternalTermComposition
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.InternalNumeralOrderReflection

section _merged_0_InternalArithmeticTerms
/-! # 变量、数码和任意复合算术项的求值

后继和加乘幂共享二元项组合，其中后继忽略第二个槽位。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
open Nonlogical.BasicSetTheory PureFinalArithmetic PureSourceCoding PureSourceInstantiation PureSourceInfinity
open ReducedProofCodeSemantics InternalNumeralProof
open _root_.YesMetaZFC.Automation
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false
attribute [local irreducible] ReducedProofPresentation.presentation ReducedProofCodeSemantics.ProvableCode
universe x
variable {𝒩 : Structure.{0,0,0,x} signature}

theorem variable_evaluation (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {free : SetContext} (env : Env 𝒩 [] free) (values : Nat → 𝒩.Carrier .set) (hv : NumeralValues 𝒩 values)
    (entry : Variable free .set) (hi : mem 𝒩 (env.freeVal entry) (w 𝒩))
    (hg : PureSourceNumeralSyntax.Graph 𝒩 (env.freeVal entry) (values entry.index)) :
    TermEvaluates env values (.fvar entry) :=
  ⟨hi, fun _ hn hNamed => equal h𝒩 hi (numeralValues_natural hv entry.index) hn hg hNamed rfl⟩

theorem zero_evaluation (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {free : SetContext} (env : Env 𝒩 [] free) (values : Nat → 𝒩.Carrier .set) (hv : NumeralValues 𝒩 values) :
    TermEvaluates env values (∅ₘ : SetOpenTerm free) := by
  refine ⟨(omega_closed h𝒩).1, ?_⟩
  intro named hn hg
  have h := specialize_values h𝒩 ((∅ₘ : SetOpenTerm free) ≐ₘ ∅ₘ) (Metatheory.Derives.equality_refl _) hv
  change ProvableCode 𝒩 (node 𝒩 3 [(node 𝒩 2 [node 𝒩 FunctionSymbol.emptySet.ctorIdx []]),
    (node 𝒩 2 [node 𝒩 FunctionSymbol.emptySet.ctorIdx []])]) at h
  change ProvableCode 𝒩 (node 𝒩 3 [(node 𝒩 2 [node 𝒩 FunctionSymbol.emptySet.ctorIdx []]), named])
  rw [(PureSourceNumeralSyntax.zero_iff h𝒩 hn).mp hg]
  rw [zero_term_code h𝒩] at h ⊢
  exact h

noncomputable def successorOperation : BinaryTerm := Sₘ(.fvar .here)

theorem successor_binary_evaluation (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory) :
    BinaryEvaluates 𝒩 successorOperation := by
  intro left right hl _
  refine ⟨(omega_closed h𝒩).2 left hl, ?_⟩
  intro first second result hf hFirst _ _ ho hResult
  have h := equal h𝒩 ((omega_closed h𝒩).2 left hl) (PureSourceNumeralSyntax.next_natural h𝒩 hf) ho
    (PureSourceNumeralSyntax.successor h𝒩 hl hf hFirst) hResult rfl
  change ProvableCode 𝒩 (node 𝒩 3 [(node 𝒩 2 [(node 𝒩 FunctionSymbol.successor.ctorIdx []), first]), result])
  rwa [successor_symbol h𝒩]

theorem successor_term_evaluation (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {free : SetContext} (env : Env 𝒩 [] free) (values : Nat → 𝒩.Carrier .set) (hv : NumeralValues 𝒩 values)
    {input : SetOpenTerm free} (hi : TermEvaluates env values input) : TermEvaluates env values Sₘ(input) :=
  binary_term_evaluation h𝒩 env values hv successorOperation (successor_binary_evaluation h𝒩) hi hi

theorem numeral_term_evaluation (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {free : SetContext} (env : Env 𝒩 [] free) (values : Nat → 𝒩.Carrier .set) (hv : NumeralValues 𝒩 values) (n : Nat) :
    TermEvaluates env values (numₘ(n) : SetOpenTerm free) := by
  induction n with
  | zero => exact zero_evaluation h𝒩 env values hv
  | succ n ih => exact successor_term_evaluation h𝒩 env values hv ih

theorem arithmetic_binary_evaluation (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory) (operation : ArithmeticOperation) :
    BinaryEvaluates 𝒩 (operationTerm operation) := by
  intro left right hl hr
  constructor
  · rw [operation_value]; exact (PureSourceArithmetic.specification h𝒩 operation hl hr).1
  · intro first second result hf hFirst hs hSecond ho hResult
    rw [operation_value] at hResult
    exact arithmetic_evaluation h𝒩 operation left right first second result hl hr hf hFirst hs hSecond ho hResult

theorem arithmetic_term_evaluation (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {free : SetContext} (env : Env 𝒩 [] free) (values : Nat → 𝒩.Carrier .set) (hv : NumeralValues 𝒩 values)
    (operation : ArithmeticOperation) {left right : SetOpenTerm free}
    (hl : TermEvaluates env values left) (hr : TermEvaluates env values right) :
    TermEvaluates env values (ObjectNumeralEvaluation.termAt (operationTerm operation) left right) :=
  binary_term_evaluation h𝒩 env values hv _ (arithmetic_binary_evaluation h𝒩 operation) hl hr

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
end _merged_0_InternalArithmeticTerms

section _merged_1_InternalPairingRules
/-! # Gödel 配对的分支多项式与源推导

严格小于时采用右坐标平方分支，其余情况采用左坐标平方分支。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
open Nonlogical.BasicSetTheory PureFinalArithmetic PureSourceCoding PureSourceInstantiation PureSourceInfinity
open ReducedProofCodeSemantics InternalNumeralProof
open _root_.YesMetaZFC.Automation RelationalTranslation
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false
attribute [local irreducible] ReducedProofPresentation.presentation ReducedProofCodeSemantics.ProvableCode
universe x
variable {𝒩 : Structure.{0,0,0,x} signature}

noncomputable def pairingOperation : BinaryTerm := godel_pairₘ(.fvar .here, .fvar (.there .here))
noncomputable def pairingPolynomial (lower : Bool) : BinaryTerm :=
  let left : BinaryTerm := .fvar .here
  let right : BinaryTerm := .fvar (.there .here)
  if lower then natural_addition_term (natural_exponentiation_term right numₘ(2)) left
  else natural_addition_term (natural_addition_term (natural_exponentiation_term left numₘ(2)) left) right

noncomputable def pairingGuard (lower : Bool) : SetOpenFormula [.set,.set] := if lower then orderBody else .neg orderBody

theorem pairing_polynomial_value (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory) (lower : Bool)
    {left right : 𝒩.Carrier .set} (hl : mem 𝒩 left (w 𝒩)) (hr : mem 𝒩 right (w 𝒩))
    (hGuard : if lower then mem 𝒩 left right else ¬ mem 𝒩 left right) :
    pair 𝒩 left right = binaryValue 𝒩 (pairingPolynomial lower) left right := by
  cases lower with
  | true => exact (pairing_spec h𝒩 hl hr).2.1 hGuard
  | false =>
    have hReverse : right = left ∨ mem 𝒩 right left := by
      rcases natural_compare h𝒩 hl hr with h | h | h
      · exact Or.inl h.symm
      · exact False.elim (hGuard h)
      · exact Or.inr h
    exact (pairing_spec h𝒩 hl hr).2.2 hReverse

noncomputable def pairingLeftNatural : SetOpenFormula [.set,.set,.set] := (.fvar (.there .here)) ∈ₘ ωₘ
noncomputable def pairingRightNatural : SetOpenFormula [.set,.set,.set] := (.fvar (.there (.there .here))) ∈ₘ ωₘ

theorem pairing_branch_derives (lower : Bool) : Derives intrinsic_zfc_theory []
    (.imp pairingLeftNatural (.imp pairingRightNatural (.imp ((pairingGuard lower).weakenFree SetSort.set)
      (.imp (ObjectNumeralEvaluation.body (pairingPolynomial lower)) (ObjectNumeralEvaluation.body pairingOperation))))) := by
  apply source_complete
  intro 𝒩 h𝒩 env hl hr hg hp
  have h := pairing_polynomial_value h𝒩 lower hl hr
  cases lower <;> exact (h hg).trans hp

/-- 多项式的复合项求值复用一般同余组合，而非重新建立算术归纳。 -/
theorem pairing_polynomial_evaluation (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory) (lower : Bool)
    {left right first second : 𝒩.Carrier .set} (hl : mem 𝒩 left (w 𝒩)) (hr : mem 𝒩 right (w 𝒩))
    (hf : mem 𝒩 first (w 𝒩)) (hFirst : PureSourceNumeralSyntax.Graph 𝒩 left first)
    (hs : mem 𝒩 second (w 𝒩)) (hSecond : PureSourceNumeralSyntax.Graph 𝒩 right second) :
    TermEvaluates (templateEnv (.cons left (.cons right .nil)) : Env 𝒩 [] [.set,.set])
      (ObjectCodeInstantiation.prepend first (fun _ => second)) (pairingPolynomial lower) := by
  let env : Env 𝒩 [] [.set,.set] := templateEnv (.cons left (.cons right .nil))
  let values := ObjectCodeInstantiation.prepend first (fun _ => second)
  have hv := pair_numeralValues hl hr hf hs hFirst hSecond
  have hL := variable_evaluation h𝒩 env values hv .here hl hFirst
  have hR := variable_evaluation h𝒩 env values hv (.there .here) hr hSecond
  have hTwo := numeral_term_evaluation h𝒩 env values hv 2
  cases lower with
  | true =>
    exact arithmetic_term_evaluation h𝒩 env values hv .addition
      (arithmetic_term_evaluation h𝒩 env values hv .exponentiation hR hTwo) hL
  | false =>
    exact arithmetic_term_evaluation h𝒩 env values hv .addition
      (arithmetic_term_evaluation h𝒩 env values hv .addition
        (arithmetic_term_evaluation h𝒩 env values hv .exponentiation hL hTwo) hL) hR

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
end _merged_1_InternalPairingRules

section _merged_2_InternalPairingEvaluation
/-! # Gödel 配对的数码求值与复合项闭包

正／负序反射选择分支，再将相应多项式的求值证明接入原配对定义。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
open Nonlogical.BasicSetTheory PureFinalArithmetic PureSourceCoding PureSourceInstantiation PureSourceInfinity
open ReducedProofCodeSemantics InternalNumeralProof
open _root_.YesMetaZFC.Automation RelationalTranslation
set_option autoImplicit false
set_option maxHeartbeats 100000
attribute [local irreducible] ReducedProofPresentation.presentation ReducedProofCodeSemantics.ProvableCode
universe x
variable {𝒩 : Structure.{0,0,0,x} signature}

theorem pairing_branch_evaluation (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory) (lower : Bool)
    {left right first second result : 𝒩.Carrier .set} (hl : mem 𝒩 left (w 𝒩)) (hr : mem 𝒩 right (w 𝒩))
    (hf : mem 𝒩 first (w 𝒩)) (hFirst : PureSourceNumeralSyntax.Graph 𝒩 left first)
    (hs : mem 𝒩 second (w 𝒩)) (hSecond : PureSourceNumeralSyntax.Graph 𝒩 right second)
    (ho : mem 𝒩 result (w 𝒩)) (hResult : PureSourceNumeralSyntax.Graph 𝒩 (pair 𝒩 left right) result)
    (hGuard : if lower then mem 𝒩 left right else ¬ mem 𝒩 left right) :
    ProvableCode 𝒩 (evaluationCode 𝒩 pairingOperation first second result) := by
  let values := evaluationValues first second result
  have hv := evaluation_numeralValues hl hr (pairing_spec h𝒩 hl hr).1 hf hs ho hFirst hSecond hResult
  have hL : ProvableCode 𝒩 (formula 𝒩 values pairingLeftNatural) := natural h𝒩 hl hf hFirst
  have hR : ProvableCode 𝒩 (formula 𝒩 values pairingRightNatural) := natural h𝒩 hr hs hSecond
  have hOrder := order h𝒩 hl hr hf hs hFirst hSecond
  have hG : ProvableCode 𝒩 (formula 𝒩 values ((pairingGuard lower).weakenFree SetSort.set)) := by
    cases lower
    · exact hOrder.2 hGuard
    · exact hOrder.1 hGuard
  have hPoly := pairing_polynomial_evaluation h𝒩 lower hl hr hf hFirst hs hSecond
  have hg : PureSourceNumeralSyntax.Graph 𝒩 (binaryValue 𝒩 (pairingPolynomial lower) left right) result :=
    (pairing_polynomial_value h𝒩 lower hl hr hGuard) ▸ hResult
  have hP : ProvableCode 𝒩 (formula 𝒩 values (ObjectNumeralEvaluation.body (pairingPolynomial lower))) := by
    change ProvableCode 𝒩 (evaluationCode 𝒩 (pairingPolynomial lower) first second result)
    rw [evaluationCode_eq]
    exact hPoly.2 result ho hg
  exact values_modus_ponens (values := values) h𝒩 (ObjectNumeralEvaluation.body (pairingPolynomial lower)) _ hv hP
    (values_modus_ponens (values := values) h𝒩 ((pairingGuard lower).weakenFree SetSort.set) _ hv hG
      (values_modus_ponens (values := values) h𝒩 pairingRightNatural _ hv hR
        (values_modus_ponens (values := values) h𝒩 pairingLeftNatural _ hv hL
          (specialize_values h𝒩 _ (pairing_branch_derives lower) hv))))

/-- 包括相等坐标在内的全部内部自然数配对求值。 -/
theorem pairing_evaluation (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory) : BinaryEvaluates 𝒩 pairingOperation := by
  intro left right hl hr
  refine ⟨(pairing_spec h𝒩 hl hr).1, ?_⟩
  intro first second result hf hFirst hs hSecond ho hResult
  classical
  by_cases h : mem 𝒩 left right
  · exact pairing_branch_evaluation h𝒩 true hl hr hf hFirst hs hSecond ho hResult h
  · exact pairing_branch_evaluation h𝒩 false hl hr hf hFirst hs hSecond ho hResult h

theorem pairing_term_evaluation (h𝒩 : Theory.Models 𝒩 intrinsic_zfc_theory)
    {free : SetContext} (env : Env 𝒩 [] free) (values : Nat → 𝒩.Carrier .set) (hv : NumeralValues 𝒩 values)
    {left right : SetOpenTerm free} (hl : TermEvaluates env values left) (hr : TermEvaluates env values right) :
    TermEvaluates env values (godel_pairing_term left right) :=
  binary_term_evaluation h𝒩 env values hv pairingOperation (pairing_evaluation h𝒩) hl hr

theorem pairing_evaluation_derives : Derives intrinsic_zfc_theory []
    (ObjectNumeralReflection.forallNatural
      (ObjectNumeralEvaluation.atRight ReducedProofPresentation.presentation.graph pairingOperation (.fvar .here)) : SetSentence) := by
  apply Completeness.strong_completeness PureRosserSchedule.source
  intro 𝒩 h𝒩
  apply (forallNatural_satisfies _ _).mpr
  intro right hr
  apply (evaluationAll_satisfies _ _ _).mpr
  intro left hl first hf hFirst second hs hSecond result ho hResult
  exact (pairing_evaluation h𝒩 left right hl hr).2 first second result hf hFirst hs hSecond ho hResult

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.InternalNumeralReflection
end _merged_2_InternalPairingEvaluation
