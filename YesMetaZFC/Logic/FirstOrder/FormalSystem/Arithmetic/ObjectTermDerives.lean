import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectTermReject
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SyntaxParameters

section _merged_0_ObjectParameterCertificate
/-! # 原 indexed 参数外壳的正负递归证书 -/
namespace YesMetaZFC.Automation.ObjectTermSyntax
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT NatPacket IntrinsicQuotation ObjectHorn
set_option autoImplicit false

theorem parameter_nil_accept (free : Nat) : Acceptance rules (parameterRow free 0 (leaf 0)) := by
  exact accept_rule parameterNilRule (by simp [rules, parameterRules]) (fun _ => free)
    (by intro guard h; cases h) (by intro premise h; cases h)

theorem parameter_cons_accept (free count : Nat) (head tail : Tree)
    (hHead : Acceptance rules (termRow 0 free head))
    (hTail : Acceptance rules (parameterRow free count tail)) :
    Acceptance rules (parameterRow free (count + 1) (.node 0 [head, tail])) := by
  exact accept_rule parameterConsRule (by simp [rules, parameterRules])
    (fun i : Fin 4 => [free, count, treeValue head, treeValue tail][i])
    (by intro guard h; cases h)
    (by
      intro premise h
      dsimp only [parameterConsRule] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact hHead
      · have h := List.mem_singleton.mp h
        subst premise
        exact hTail)

theorem parameters_accept {free sorts : SetContext} (args : Arguments signature [] free sorts) :
    Acceptance rules (parameterRow free.length sorts.length (SyntaxParameters.encodeTerms args)) := by
  cases args with
  | nil => exact parameter_nil_accept _
  | @cons sort sorts head tail =>
    cases sort
    exact parameter_cons_accept _ _ _ _ (term_accept head) (parameters_accept tail)

theorem envelope_accept {count : Nat} (parameters : SyntaxParameters.Parameters count) :
    Acceptance rules (envelopeRow count (SyntaxParameters.encode parameters)) := by
  have h := accept_rule envelopeRule (by simp [rules, parameterRules])
    (fun i : Fin 3 => [count, parameters.free.length, treeValue (SyntaxParameters.encodeTerms parameters.args)][i])
    (by intro guard h; cases h)
    (by
      intro premise h
      have h := List.mem_singleton.mp h
      subst premise
      change Acceptance rules (parameterRow parameters.free.length count (SyntaxParameters.encodeTerms parameters.args))
      simpa only [List.length_replicate] using parameters_accept parameters.args)
  exact h

theorem parameters_reject (free sorts : SetContext) (input : Tree)
    (hBad : SyntaxParameters.terms free sorts input = none) :
    Rejection rules (parameterRow free.length sorts.length input) := by
  apply Rejection.of_tagged heads_tagged 2 [free.length, sorts.length, treeValue input]
  intro rule hRule values _ hHead _
  rw [rulesFor_two] at hRule
  rcases List.mem_cons.mp hRule with rfl | hRule
  · dsimp only [parameterNilRule] at values hHead ⊢
    have h := ((nodeValue_eq_iff 2 2 [free.length, sorts.length, treeValue input]
      [values 0, 0, nodeValue 0 []]).mp hHead).2
    simp only [List.cons.injEq, and_true] at h
    have hSorts := List.length_eq_zero_iff.mp h.2.1
    have hInput := treeValue_node_zero h.2.2
    subst sorts
    subst input
    cases hBad
  · have hRule := List.mem_singleton.mp hRule
    subst rule
    dsimp only [parameterConsRule] at values hHead ⊢
    have h := ((nodeValue_eq_iff 2 2 [free.length, sorts.length, treeValue input]
      [values 0, values 1 + 1, nodeValue 0 [values 2, values 3]]).mp hHead).2
    simp only [List.cons.injEq, and_true] at h
    obtain_dep ⟨head, tail, rfl, hHeadCode, hTailCode⟩ := treeValue_node_two h.2.2
    cases sorts with
    | nil =>
        have hZero : (0 : Nat) = Nat.succ (values 1) := h.2.1
        cases hZero
    | cons sort sorts =>
      cases sort
      have hCount : sorts.length = values 1 := Nat.succ.inj h.2.1
      cases hTerm : SyntaxDecode.term [] free head with
      | none =>
        refine ⟨node 0 [.literal 0, .var 0, .var 2] , List.mem_cons_self, ?_⟩
        change Rejection rules (nodeValue 0 [0, values 0, values 2])
        rw [← h.1, ← hHeadCode]
        exact term_reject [] free head hTerm
      | some headTerm =>
        refine ⟨node 2 [.var 0, .var 1, .var 3] , List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        change Rejection rules (nodeValue 2 [values 0, values 1, values 3])
        rw [← h.1, ← hCount, ← hTailCode]
        apply parameters_reject free sorts tail
        rw [SyntaxParameters.terms.eq_def] at hBad
        cases hTail : SyntaxParameters.terms free sorts tail with
        | none => rfl
        | some args => simp [hTerm, hTail] at hBad
termination_by sizeOf input

theorem envelope_reject (count : Nat) (input : Tree) (hBad : SyntaxParameters.decode count input = none) :
    Rejection rules (envelopeRow count input) := by
  apply Rejection.of_tagged heads_tagged 3 [count, treeValue input]
  intro rule hRule values _ hHead _
  rw [rulesFor_three] at hRule
  have hRule := List.mem_singleton.mp hRule
  subst rule
  dsimp only [envelopeRule] at values hHead ⊢
  have h := ((nodeValue_eq_iff 3 3 [count, treeValue input]
    [values 0, nodeValue 0 [nodeValue (values 1) [] , values 2]]).mp hHead).2
  simp only [List.cons.injEq, and_true] at h
  obtain_dep ⟨contextTree, termsTree, rfl, hContext, hTermsCode⟩ := treeValue_node_two h.2
  have hContext := treeValue_node_zero hContext
  subst contextTree
  refine ⟨node 2 [.var 1, .var 0, .var 2] , List.mem_cons_self, ?_⟩
  change Rejection rules (nodeValue 2 [values 1, values 0, values 2])
  rw [← h.1, ← hTermsCode]
  have hTermsBad : SyntaxParameters.terms (List.replicate (values 1) SetSort.set)
      (List.replicate count SetSort.set) termsTree = none := by
    cases hTerms : SyntaxParameters.terms (List.replicate (values 1) SetSort.set)
        (List.replicate count SetSort.set) termsTree with
    | none => rfl
    | some args => simp [SyntaxParameters.decode, SyntaxDecode.context, scalar, hTerms] at hBad
  simpa only [parameterRow, List.length_replicate] using parameters_reject _ _ termsTree hTermsBad

end YesMetaZFC.Automation.ObjectTermSyntax
end _merged_0_ObjectParameterCertificate

section _merged_1_ObjectTermDerives
/-! # 实际项与参数解码器的普通正负推导 -/
namespace YesMetaZFC.Automation.ObjectTermSyntax
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding NatPacket IntrinsicQuotation ObjectHorn
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

@[simp] theorem term_substituteMapped {sb sf tb tf : SetContext} (b f input : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (termCondition b f input).substituteMapped bs fs =
      termCondition (b.substituteMapped bs fs) (f.substituteMapped bs fs) (input.substituteMapped bs fs) := by
  simp [termCondition]

@[simp] theorem parameter_substituteMapped {sb sf tb tf : SetContext} (count input : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (parameterCondition count input).substituteMapped bs fs =
      parameterCondition (count.substituteMapped bs fs) (input.substituteMapped bs fs) := by
  simp [parameterCondition]

noncomputable def termTemplate : FormulaTemplate.Ternary where
  body := termCondition (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))

noncomputable def parameterTemplate : FormulaTemplate.Binary where
  body := parameterCondition (.fvar .here) (.fvar (.there .here))

@[simp] theorem term_template_apply {bound free : SetContext} (b f input : SetTerm bound free) :
    termTemplate b f input = termCondition b f input := by
  simp [termTemplate, FormulaTemplate.apply_three, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

@[simp] theorem parameter_template_apply {bound free : SetContext} (count input : SetTerm bound free) :
    parameterTemplate count input = parameterCondition count input := by
  simp [parameterTemplate, FormulaTemplate.apply_two, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

theorem term_template_delta0 : Formula.IsDelta0 set_levy_bound termTemplate.body := term_delta0 _ _ _
theorem parameter_template_delta0 : Formula.IsDelta0 set_levy_bound parameterTemplate.body := parameter_delta0 _ _

theorem term_positive {T : SetTheory} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ) (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    (bound free : SetContext) (input : Tree) (result : SetTerm bound free)
    (h : SyntaxDecode.term bound free input = some result) :
    Derives T [] (termCondition (numₘ(bound.length)) (numₘ(free.length)) (numₘ(treeValue input) : Code)) := by
  rw [← SyntaxDecode.term_encode_of_decode bound free input result h]
  obtain_dep ⟨rows, hRoot, hRows⟩ := term_accept result
  exact ObjectHorn.transport rules (FirstOrder.Derives.eq_symm
    (node_evaluate C 0 [bound.length, free.length, treeValue (SyntaxEncode.term result)]))
    (ObjectHorn.positive C S hPower hInfinity rules _ rows hRoot hRows)

theorem term_negative {T : SetTheory} (C : CertificateCore T) (A : ArithmeticSupport T)
    (bound free : SetContext) (input : Tree) (h : SyntaxDecode.term bound free input = none) :
    Derives T [] (¬ₘ termCondition (numₘ(bound.length)) (numₘ(free.length)) (numₘ(treeValue input) : Code)) :=
  ObjectHorn.transport_negative rules (FirstOrder.Derives.eq_symm
    (node_evaluate C 0 [bound.length, free.length, treeValue input]))
    (ObjectHorn.negative C A (term_reject bound free input h))

theorem term_positive_at_tree {T : SetTheory} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ) (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    (bound free : SetContext) (input : Tree) (result : SetTerm bound free)
    (h : SyntaxDecode.term bound free input = some result) :
    Derives T [] (termCondition (numₘ(bound.length)) (numₘ(free.length)) (IntrinsicQuotation.tree input)) :=
  ObjectHorn.transport rules (node_congr 0 (.cons (Metatheory.Derives.equality_refl _)
    (.cons (Metatheory.Derives.equality_refl _)
      (.cons (FirstOrder.Derives.eq_symm (tree_evaluate C input)) .nil))))
    (term_positive C S hPower hInfinity bound free input result h)

theorem term_negative_at_tree {T : SetTheory} (C : CertificateCore T) (A : ArithmeticSupport T)
    (bound free : SetContext) (input : Tree) (h : SyntaxDecode.term bound free input = none) :
    Derives T [] (¬ₘ termCondition (numₘ(bound.length)) (numₘ(free.length)) (IntrinsicQuotation.tree input)) :=
  ObjectHorn.transport_negative rules (node_congr 0 (.cons (Metatheory.Derives.equality_refl _)
    (.cons (Metatheory.Derives.equality_refl _)
      (.cons (FirstOrder.Derives.eq_symm (tree_evaluate C input)) .nil)))) (term_negative C A bound free input h)

theorem parameter_positive {T : SetTheory} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ) (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    (count : Nat) (input : Tree) (parameters : SyntaxParameters.Parameters count)
    (h : SyntaxParameters.decode count input = some parameters) :
    Derives T [] (parameterCondition (numₘ(count)) (numₘ(treeValue input) : Code)) := by
  rw [← SyntaxParameters.encode_of_decode h]
  obtain_dep ⟨rows, hRoot, hRows⟩ := envelope_accept parameters
  exact ObjectHorn.transport rules (FirstOrder.Derives.eq_symm
    (node_evaluate C 3 [count, treeValue (SyntaxParameters.encode parameters)]))
    (ObjectHorn.positive C S hPower hInfinity rules _ rows hRoot hRows)

theorem parameter_negative {T : SetTheory} (C : CertificateCore T) (A : ArithmeticSupport T)
    (count : Nat) (input : Tree) (h : SyntaxParameters.decode count input = none) :
    Derives T [] (¬ₘ parameterCondition (numₘ(count)) (numₘ(treeValue input) : Code)) :=
  ObjectHorn.transport_negative rules (FirstOrder.Derives.eq_symm (node_evaluate C 3 [count, treeValue input]))
    (ObjectHorn.negative C A (envelope_reject count input h))

theorem parameter_positive_at_tree {T : SetTheory} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ) (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    (count : Nat) (input : Tree) (parameters : SyntaxParameters.Parameters count)
    (h : SyntaxParameters.decode count input = some parameters) :
    Derives T [] (parameterCondition (numₘ(count)) (IntrinsicQuotation.tree input)) :=
  ObjectHorn.transport rules (node_congr 3 (.cons (Metatheory.Derives.equality_refl _)
    (.cons (FirstOrder.Derives.eq_symm (tree_evaluate C input)) .nil)))
    (parameter_positive C S hPower hInfinity count input parameters h)

theorem parameter_negative_at_tree {T : SetTheory} (C : CertificateCore T) (A : ArithmeticSupport T)
    (count : Nat) (input : Tree) (h : SyntaxParameters.decode count input = none) :
    Derives T [] (¬ₘ parameterCondition (numₘ(count)) (IntrinsicQuotation.tree input)) :=
  ObjectHorn.transport_negative rules (node_congr 3 (.cons (Metatheory.Derives.equality_refl _)
    (.cons (FirstOrder.Derives.eq_symm (tree_evaluate C input)) .nil))) (parameter_negative C A count input h)

end YesMetaZFC.Automation.ObjectTermSyntax
end _merged_1_ObjectTermDerives
