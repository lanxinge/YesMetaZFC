import YesMetaZFC.Tactic.TableMem
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectTermReject
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SyntaxParameters

/-! # 原 indexed 参数外壳的正负递归证书 -/
namespace YesMetaZFC.Automation.ObjectTermSyntax
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT NatPacket IntrinsicQuotation ObjectHorn
set_option autoImplicit false

theoremₛ parameter_nil_accept (free : Nat) : Acceptance rules (parameterRow free 0 (leaf 0)) := by
  exact accept_rule parameterNilRule (by table_mem) (fun _ => free)
    nofun nofun

theoremₛ parameter_cons_accept (free count : Nat) (head tail : Tree)
    (hHead : Acceptance rules (termRow 0 free head))
    (hTail : Acceptance rules (parameterRow free count tail)) :
    Acceptance rules (parameterRow free (count + 1) (.node 0 [head, tail])) := by
  exact accept_rule parameterConsRule (by table_mem)
    (fun i : Fin 4 => [free, count, treeValue head, treeValue tail][i])
    nofun (List.forall_mem_cons.mpr ⟨hHead, List.forall_mem_singleton.mpr hTail⟩)

theoremₛ parameters_accept {free sorts : SetContext} (args : Arguments signature [] free sorts) :
    Acceptance rules (parameterRow free.length sorts.length (SyntaxParameters.encodeTerms args)) := by
  cases args with
  | nil => exact parameter_nil_accept _
  | @cons sort sorts head tail =>
    cases sort
    balance [parameter_cons_accept, (term_accept head), (parameters_accept tail)]

theoremₛ envelope_accept {count} (parameters : SyntaxParameters.Parameters count) :
    Acceptance rules (envelopeRow count (SyntaxParameters.encode parameters)) := by
  apply accept_rule envelopeRule (by table_mem)
    (fun i : Fin 3 => [count, parameters.free.length, treeValue (SyntaxParameters.encodeTerms parameters.args)][i])
    nofun
  refine List.forall_mem_singleton.mpr ?_
  change Acceptance rules (parameterRow parameters.free.length count (SyntaxParameters.encodeTerms parameters.args))
  simpa only [List.length_replicate] using parameters_accept parameters.args

theoremₛ parameters_reject (free sorts : SetContext) (input : Tree)
    (hBad : SyntaxParameters.terms free sorts input = none) :
    Rejection rules (parameterRow free.length sorts.length input) := by
  refine_balance [Rejection.of_tagged heads_tagged]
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
  · obtain rfl := List.mem_singleton.mp hRule
    dsimp only [parameterConsRule] at values hHead ⊢
    have h := ((nodeValue_eq_iff 2 2 [free.length, sorts.length, treeValue input]
      [values 0, values 1 + 1, nodeValue 0 [values 2, values 3]]).mp hHead).2
    simp only [List.cons.injEq, and_true] at h
    obtain_dep ⟨head, tail, rfl, hHeadCode, hTailCode⟩ := treeValue_node_two h.2.2
    cases sorts with
    | nil => exact False.elim (Nat.zero_ne_add_one _ h.2.1)
    | cons sort sorts =>
      cases sort
      have hCount : sorts.length = values 1 := Nat.succ.inj h.2.1
      cases hTerm : SyntaxDecode.term [] free head with
      | none =>
        refine ⟨_, List.mem_cons_self, ?_⟩
        change Rejection rules (nodeValue 0 [0, values 0, values 2])
        rw [← h.1, ← hHeadCode]
        exact term_reject [] free head hTerm
      | some headTerm =>
        refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        change Rejection rules (nodeValue 2 [values 0, values 1, values 3])
        rw [← h.1, ← hCount, ← hTailCode]
        refine_balance [parameters_reject]
        rw [SyntaxParameters.terms.eq_def] at hBad
        rw [Option.eq_none_iff_forall_ne_some]
        simpa [hTerm] using hBad
termination_by sizeOf input

theoremₛ envelope_reject (count input) (hBad : SyntaxParameters.decode count input = none) :
    Rejection rules (envelopeRow count input) := by
  refine_balance [Rejection.of_tagged heads_tagged]
  intro rule hRule values _ hHead _
  rw [rulesFor_three] at hRule
  obtain rfl := List.mem_singleton.mp hRule
  dsimp only [envelopeRule] at values hHead ⊢
  have h := ((nodeValue_eq_iff 3 3 [count, treeValue input]
    [values 0, nodeValue 0 [nodeValue (values 1) [] , values 2]]).mp hHead).2
  simp only [List.cons.injEq, and_true] at h
  obtain_dep ⟨contextTree, termsTree, rfl, hContext, hTermsCode⟩ := treeValue_node_two h.2
  have hContext := treeValue_node_zero hContext
  subst contextTree
  refine ⟨_, List.mem_cons_self, ?_⟩
  change Rejection rules (nodeValue 2 [values 1, values 0, values 2])
  rw [← h.1, ← hTermsCode]
  have hTerms : SyntaxParameters.terms (List.replicate (values 1) SetSort.set)
      (List.replicate count SetSort.set) termsTree = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    simpa [SyntaxParameters.decode, SyntaxDecode.context, scalar] using hBad
  simpa only [parameterRow, List.length_replicate] using parameters_reject _ _ termsTree hTerms

/-! ## 实际项与参数解码器的普通正负推导 -/

open QuineEncoding
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols

@[simp] theoremₛ term_substituteMapped {sb sf tb tf : SetContext} (b f input : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (termCondition b f input).substituteMapped bs fs =
      termCondition (b.substituteMapped bs fs) (f.substituteMapped bs fs) (input.substituteMapped bs fs) := by
  simp [termCondition]

@[simp] theoremₛ parameter_substituteMapped .. (count input : SetTerm sb sf)
    (bs fs) :
    (parameterCondition count input).substituteMapped bs fs =
      parameterCondition (count.substituteMapped bs fs) (input.substituteMapped bs fs) := by
  simp [parameterCondition]

noncomputable def termTemplate : FormulaTemplate.Ternary where
  body := termCondition (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))

noncomputable def parameterTemplate : FormulaTemplate.Binary where
  body := parameterCondition (.fvar .here) (.fvar (.there .here))

@[simp] theoremₛ term_template_apply {bound free} (b f input : SetTerm bound free) :
    termTemplate b f input = termCondition b f input := by
  simp [termTemplate, FormulaTemplate.apply_three, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

@[simp] theoremₛ parameter_template_apply {bound free} (count input : SetTerm bound free) :
    parameterTemplate count input = parameterCondition count input := by
  simp [parameterTemplate, FormulaTemplate.apply_two, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

theoremₛ term_template_delta0 : Formula.IsDelta0 set_levy_bound termTemplate.body := term_delta0 _ _ _
theoremₛ parameter_template_delta0 : Formula.IsDelta0 set_levy_bound parameterTemplate.body := parameter_delta0 _ _

theoremₛ term_positive {T} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ) (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    (bound free : SetContext) (input : Tree) (result : SetTerm bound free)
    (h : SyntaxDecode.term bound free input = some result) :
    Derives T [] (termCondition (numₘ(bound.length)) (numₘ(free.length)) (numₘ(treeValue input) : Code)) := by
  rw [← SyntaxDecode.term_encode_of_decode bound free input result h]
  exact ObjectHorn.node_positive C S hPower hInfinity 0 [bound.length, free.length, treeValue (SyntaxEncode.term result)]
    (term_accept result)

theoremₛ term_negative {T} (C) (A : ArithmeticSupport T)
    (bound free input) (h : SyntaxDecode.term bound free input = none) :
    Derives T [] (¬ₘ termCondition (numₘ(bound.length)) (numₘ(free.length)) (numₘ(treeValue input) : Code)) :=
  ObjectHorn.node_negative C A 0 [bound.length, free.length, treeValue input]
    (term_reject bound free input h)

theoremₛ term_positive_at_tree .. (C S hPower hInfinity bound free) (input : Tree) (result)
    (h : SyntaxDecode.term bound free input = some result) :
    Derives T [] (termCondition (numₘ(bound.length)) (numₘ(free.length)) (IntrinsicQuotation.tree input)) :=
  ObjectHorn.transport rules (node_congr 0 (.cons (.eq_refl _)
    (.cons (.eq_refl _)
      (.cons (.eq_symm (tree_evaluate C input)) .nil))))
    (term_positive C S hPower hInfinity bound free input result h)

theoremₛ term_negative_at_tree {T} (C A bound free input h) :
    Derives T [] (¬ₘ termCondition (numₘ(bound.length)) (numₘ(free.length)) (IntrinsicQuotation.tree input)) :=
  ObjectHorn.transport_negative rules (node_congr 0 (.cons (.eq_refl _)
    (.cons (.eq_refl _)
      (.cons (.eq_symm (tree_evaluate C input)) .nil)))) (term_negative C A bound free input h)

theoremₛ parameter_positive {T} (C S hPower hInfinity)
    (count : Nat) (input) (parameters : SyntaxParameters.Parameters count)
    (h : SyntaxParameters.decode count input = some parameters) :
    Derives T [] (parameterCondition (numₘ(count)) (numₘ(treeValue input) : Code)) := by
  rw [← SyntaxParameters.encode_of_decode h]
  exact ObjectHorn.node_positive C S hPower hInfinity 3 [count, treeValue (SyntaxParameters.encode parameters)]
    (envelope_accept parameters)

theoremₛ parameter_negative {T} (C A count input) (h : SyntaxParameters.decode count input = none) :
    Derives T [] (¬ₘ parameterCondition (numₘ(count)) (numₘ(treeValue input) : Code)) :=
  ObjectHorn.node_negative C A 3 [count, treeValue input]
    (envelope_reject count input h)

theoremₛ parameter_positive_at_tree {T} (C S hPower hInfinity count input parameters)
    (h : SyntaxParameters.decode count input = some parameters) :
    Derives T [] (parameterCondition (numₘ(count)) (IntrinsicQuotation.tree input)) :=
  ObjectHorn.transport rules (node_congr 3 (.cons (.eq_refl _)
    (.cons (.eq_symm (tree_evaluate C input)) .nil)))
    (parameter_positive C S hPower hInfinity count input parameters h)

theoremₛ parameter_negative_at_tree {T} (C A count input h) :
    Derives T [] (¬ₘ parameterCondition (numₘ(count)) (IntrinsicQuotation.tree input)) :=
  ObjectHorn.transport_negative rules (node_congr 3 (.cons (.eq_refl _)
    (.cons (.eq_symm (tree_evaluate C input)) .nil))) (parameter_negative C A count input h)

end YesMetaZFC.Automation.ObjectTermSyntax
