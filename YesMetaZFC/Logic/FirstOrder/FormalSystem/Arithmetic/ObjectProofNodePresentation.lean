import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectProjection
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectLocalDecision
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectProofTree
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectProofNodeAccept
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ProofTreePresentation

section _merged_0_ObjectProofRow
/-! # 节点局部表示到递归检查行的封装

根行不调用节点检查。该封装对全部自然数精确实现 rowCheck，
包括零码及非规范外壳，不对图外输入额外作假设。
-/
namespace YesMetaZFC.Automation.ObjectProofRow
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT ProofCode ObjectHorn ObjectCodeProjection
set_option autoImplicit false

noncomputable abbrev raw {n : Nat} (tag payload : Expr n) : Expr n := .succ (.pair tag payload)
noncomputable abbrev zeroRule {T : SetTheory} (test : ObjectCheckedTrace.LocalTest T) : ObjectLocalDecision.Rule T where
  arity := 0
  head := .literal 0
  queries := [(test, .literal 0)]
noncomputable abbrev zeroTagRule {T : SetTheory} (projection test : ObjectCheckedTrace.LocalTest T) : ObjectLocalDecision.Rule T where
  arity := 2
  head := raw (.literal 0) (.var 0)
  queries := [(projection, .node (.literal 2) [raw (.literal 0) (.var 0), .literal 0, .var 1]), (test, .var 1)]
noncomputable abbrev otherTagRule (T : SetTheory) : ObjectLocalDecision.Rule T where
  arity := 2
  head := raw (.succ (.var 0)) (.var 1)
  queries := []
noncomputable def rules {T : SetTheory} (projection test : ObjectCheckedTrace.LocalTest T) : List (ObjectLocalDecision.Rule T) :=
  [zeroRule test, zeroTagRule projection test, otherTagRule T]

theorem checked_iff {T : SetTheory} (projection test : ObjectCheckedTrace.LocalTest T)
    (hProjection : ∀ input output, projection.checked (nodeValue 2 [input, 0, output]) = true ↔ field input 0 = output)
    (root : Nat) : ObjectLocalDecision.checked (rules projection test) root = true ↔
      ObjectProofTree.rowCheck test.checked root = true := by
  constructor
  · intro h
    obtain_dep ⟨rule, hRule, h⟩ := List.any_eq_true.mp h
    obtain_dep ⟨values, _, rfl, hQueries⟩ := (rule.checked_iff root).mp h
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hRule
    rcases hRule with rfl | rfl | rfl
    · simpa [zeroRule, Expr.eval, ObjectProofTree.rowCheck, tag, field, payload, ObjectCodeProjection.get, ObjectCodeProjection.head, godel_unpair_value] using hQueries
    · dsimp only [zeroTagRule] at values hQueries ⊢
      have hPair : field (godel_pair_value 0 (values 0) + 1) 0 = values 1 ∧ test.checked (values 1) = true := by
        simpa [Expr.eval, hProjection] using hQueries
      simpa [raw, Expr.eval, ObjectProofTree.rowCheck, tag, godel_unpair_value_pair, hPair.1] using hPair.2
    · simp [Expr.eval, ObjectProofTree.rowCheck, tag, godel_unpair_value_pair]
  · intro h
    have accept (rule : ObjectLocalDecision.Rule T) (hRule : rule ∈ rules projection test)
        (values : Fin rule.arity → Nat) (hBound : ∀ i, values i ≤ root)
        (hHead : root = rule.head.eval values)
        (hQueries : ∀ query, query ∈ rule.queries → query.1.checked (query.2.eval values) = true) :
        ObjectLocalDecision.checked (rules projection test) root = true :=
      List.any_eq_true.mpr ⟨rule, hRule, (rule.checked_iff root).mpr ⟨values, hBound, hHead, hQueries⟩⟩
    cases root with
    | zero =>
      apply accept (zeroRule test) (by simp [rules]) Fin.elim0 (fun i => Fin.elim0 i) rfl
      simpa [zeroRule, Expr.eval, ObjectProofTree.rowCheck, tag, field, payload, ObjectCodeProjection.get, ObjectCodeProjection.head, godel_unpair_value] using h
    | succ n =>
      obtain ⟨a, b, hParts⟩ : ∃ a b, godel_unpair_value n = (a, b) := ⟨_, _, rfl⟩
      have hn : n = godel_pair_value a b := by simpa [hParts] using (godel_unpair_value_spec n).symm
      subst n
      cases a with
      | zero =>
        apply accept (zeroTagRule projection test) (by simp [rules])
          (fun i : Fin 2 => [b, field (godel_pair_value 0 b + 1) 0][i])
        · intro i
          cases i using Fin.cases with
          | zero => exact Nat.le_succ_of_le (right_le_godel_pair_value _ _)
          | succ i =>
            have hi : i = 0 := Fin.ext (by omega)
            subst i
            exact ObjectProjection.field_le _ _
        · rfl
        · simpa [zeroTagRule, Expr.eval, hProjection, ObjectProofTree.rowCheck, tag, godel_unpair_value_pair] using h
      | succ a =>
        apply accept (otherTagRule T) (by simp [rules]) (fun i : Fin 2 => [a, b][i])
        · intro i
          exact (otherTagRule T).head.variable_le _ (by cases i using Fin.cases <;> simp [otherTagRule, Expr.variables])
        · rfl
        · intro query hQuery
          cases hQuery

noncomputable def localTest {T : SetTheory} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hSuccessor : ∀ {φ}, successor_operator_theory φ → T φ)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    (test : ObjectCheckedTrace.LocalTest T) : ObjectCheckedTrace.LocalTest T :=
  ObjectLocalDecision.localTest C hSuccessor (rules (ObjectProjection.localTest C S hPower hInfinity) test)

theorem localTest_checked {T : SetTheory} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hSuccessor : ∀ {φ}, successor_operator_theory φ → T φ)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    (test : ObjectCheckedTrace.LocalTest T) :
    (localTest C S hSuccessor hPower hInfinity test).checked = ObjectProofTree.rowCheck test.checked := by
  funext root
  have h := checked_iff (ObjectProjection.localTest C S hPower hInfinity) test (fun input output => ObjectProjection.checked_field_iff input 0 output) root
  change ObjectLocalDecision.checked (rules (ObjectProjection.localTest C S hPower hInfinity) test) root = _
  cases hLeft : ObjectLocalDecision.checked (rules (ObjectProjection.localTest C S hPower hInfinity) test) root <;>
    cases hRight : ObjectProofTree.rowCheck test.checked root <;> simp_all

end YesMetaZFC.Automation.ObjectProofRow
end _merged_0_ObjectProofRow

section _merged_1_ObjectProofNodePresentation
/-! # 从具体局部节点表示到完整证明树表示

规范模式通过蕴含连接原核检查，并接受任意实际证明编码。递归外壳同时检查
全部子证明；最后把数值结论传输到当前类型安全内核的 quotation。
-/
namespace YesMetaZFC.Automation.ObjectProofNode
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT IntrinsicQuotation QuineEncoding ObjectHorn ObjectCodeProjection
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

private theorem node_mono (first second : Nat → Bool) (hLocal : ∀ code, first code = true → second code = true)
    (code : Nat) (h : ObjectProofTree.nodeChecked first code = true) : ObjectProofTree.nodeChecked second code = true := by
  obtain_dep ⟨hCheck, shape, hShape, values, hCode, hChildren⟩ := (ObjectProofTree.node_iff first code).mp h
  apply (ObjectProofTree.node_iff second code).mpr
  refine_pack ⟨hLocal code hCheck, shape, hShape, values, hCode, ?_⟩
  intro i hi
  have smaller : values i < code := by
    rw [hCode]
    exact ObjectProofTree.payload_bound shape values i
  exact node_mono first second hLocal (values i) (hChildren i hi)
termination_by code
decreasing_by assumption

/-- 自定义局部对象判定仅需可靠性及编码接受完备性，不要求在非规范外壳上采用同一算法。 -/
noncomputable def ofNodeTest {Traw Thilbert : SetTheory} {axioms : AxiomPresentation Thilbert}
    {decoder : AxiomDecoder axioms} (codec : AxiomCodec decoder)
    (C : CertificateCore Traw) (S : FiniteSequenceGraphSupport Traw)
    (hSuccessor : ∀ {φ}, successor_operator_theory φ → Traw φ)
    (hPower : ∀ {φ}, power_set_operator_theory φ → Traw φ)
    (hInfinity : ∀ {φ}, infinity_theory φ → Traw φ)
    (test : ObjectCheckedTrace.LocalTest Traw)
    (hSound : ∀ code, test.checked code = true → ProofTreeCode.localCheck decoder code = true)
    (hAccept : ∀ {free : SetContext} {formula : SetOpenFormula free}
      (proof : ProofCertificate axioms free formula), test.checked (ProofTreeCode.encode codec proof) = true) :
    Delta1ProofPresentation Traw Thilbert := by
  let rowTest := ObjectProofRow.localTest C S hSuccessor hPower hInfinity test
  have hRow : rowTest.checked = ObjectProofTree.rowCheck test.checked :=
    ObjectProofRow.localTest_checked C S hSuccessor hPower hInfinity test
  let checkProof (code : Nat) (formula : SetSentence) :=
    ObjectProofTree.checked test.checked code (treeValue (SyntaxEncode.formula formula))
  have hCheckSound {code : Nat} {formula : SetSentence} (h : checkProof code formula = true) : Derives Thilbert [] formula := by
    obtain_dep ⟨shape, hShape, values, hCode, hFormula, hZero, hNode⟩ := (ObjectProofTree.root_iff _ _ _).mp h
    have hFree : field code 0 = 0 := by simpa only [hCode, ObjectProofTree.payload_free] using hZero
    have hValue : field code 1 = treeValue (SyntaxEncode.formula formula) := by
      simpa only [hCode, ObjectProofTree.payload_formula] using hFormula.symm
    apply (ProofTreeCode.nodeChecked_sound decoder code (node_mono _ _ hSound code hNode)).use
    simp [ProofTreeCode.readHeader, hFree, hValue, FirstOrder.Context.discharge]
  have hCheckComplete {formula : SetSentence} (h : Derives Thilbert [] formula) : ∃ code, checkProof code formula = true := by
    obtain ⟨certificate, hCertificate⟩ := ClosedProofCertificate.check_complete axioms h
    have hConclusion := (ClosedProofCertificate.check_eq_true_iff certificate formula).mp hCertificate
    refine ⟨ProofTreeCode.encode codec certificate.proof, ?_⟩
    rw [← hConclusion]
    exact ObjectProofTree.checked_of_node test.checked _ _
      (ProofTreeCode.encode_free codec certificate.proof) (ProofTreeCode.encode_formula codec certificate.proof)
      (ProofTreeCode.nodeChecked_encode_with codec test.checked hAccept certificate.proof)
  have hQuote (code : Nat) (formula : SetSentence) : Derives Traw []
      (IntrinsicQuotation.node 1 [numₘ(code), numₘ(treeValue (SyntaxEncode.formula formula))] ≐ₘ
        IntrinsicQuotation.node 1 [numₘ(code), IntrinsicQuotation.quote formula]) :=
    node_congr 1 (.cons (Metatheory.Derives.equality_refl _)
      (.cons (FirstOrder.Derives.eq_symm (quote_evaluate C formula)) .nil))
  exact {
    graph := ObjectProofTree.graph rowTest.condition rowTest.delta0
    checked := checkProof
    checked_sound := hCheckSound
    checked_complete := hCheckComplete
    condition_positive := fun {proofCode} {formula} h => by
      change Derives Traw [] (ObjectProofTree.template rowTest.condition (numₘ(proofCode)) (IntrinsicQuotation.quote formula))
      rw [ObjectProofTree.template_apply]
      exact ObjectCheckedTrace.transport ObjectProofTree.rules rowTest.condition (hQuote proofCode formula)
        (ObjectProofTree.positive C S hPower hInfinity rowTest test.checked hRow _ _ h)
    condition_negative := fun {proofCode} {formula} h => by
      change Derives Traw [] (¬ₘ ObjectProofTree.template rowTest.condition (numₘ(proofCode)) (IntrinsicQuotation.quote formula))
      rw [ObjectProofTree.template_apply]
      exact ObjectCheckedTrace.transport_negative ObjectProofTree.rules rowTest.condition (hQuote proofCode formula)
        (ObjectProofTree.negative C S.toArithmeticSupport rowTest test.checked hRow _ _ h) }

end YesMetaZFC.Automation.ObjectProofNode
end _merged_1_ObjectProofNodePresentation
