import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.FiniteSequenceGraph
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.IntrinsicQuantifier
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.IntrinsicFormulaTemplate

section _merged_0_ObjectFiniteSet
/-!
# 对象有限集合的证明装配

列表只给出有限集合的构造数据；成员消去覆盖任意对象项，允许重复元素。
此层供有限递归轨迹复用，不向目标理论添加解释符号或公理。
-/
namespace YesMetaZFC.Automation.ObjectFiniteSet
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def term {bound free : SetContext} : List (SetTerm bound free) → SetTerm bound free
  | [] => ∅ₘ
  | head :: tail => {head}ₘ ∪ₘ term tail

@[simp] theorem term_substituteMapped {sb sf tb tf : SetContext}
    (elements : List (SetTerm sb sf))
    (bs : VariableSubstitution signature sb tb tf)
    (fs : VariableSubstitution signature sf tb tf) :
    (term elements).substituteMapped bs fs =
      term (elements.map (fun element => element.substituteMapped bs fs)) := by
  induction elements with
  | nil => rfl
  | cons head tail ih =>
      exact congrArg
        (fun rest => {head.substituteMapped bs fs}ₘ ∪ₘ rest) ih

@[simp] theorem term_renameMapped {sb sf tb tf : SetContext}
    (elements : List (SetTerm sb sf)) (bs : VariableRenaming sb tb) (fs : VariableRenaming sf tf) :
    (term elements).renameMapped bs fs =
      term (elements.map (fun element => element.renameMapped bs fs)) := by
  induction elements with
  | nil => rfl
  | cons head tail ih =>
      exact congrArg
        (fun rest => {head.renameMapped bs fs}ₘ ∪ₘ rest) ih

@[simp] theorem term_weakenFree {bound free : SetContext} (elements : List (SetTerm bound free)) :
    (term elements).weakenFree SetSort.set =
      term (elements.map (fun element => element.weakenFree SetSort.set)) :=
  term_renameMapped elements VariableRenaming.id (VariableRenaming.weaken SetSort.set)

@[simp] theorem term_weakenBound {bound free : SetContext} (elements : List (SetTerm bound free)) :
    (term elements).weakenBound SetSort.set =
      term (elements.map (fun element => element.weakenBound SetSort.set)) :=
  term_renameMapped elements (VariableRenaming.weaken SetSort.set) VariableRenaming.id

theorem cons_member_iff {T : SetTheory} (S : FiniteSequenceGraphSupport T)
    {free : SetContext} {Γ : Context signature free}
    (head point : SetOpenTerm free) (tail : List (SetOpenTerm free)) :
    Derives T Γ ((point ∈ₘ term (head :: tail)) ↔ₘ
      ((point ≐ₘ head) ∨ₘ (point ∈ₘ term tail))) := by
  have hUnion := binary_union_spec_membership_iff {head}ₘ (term tail) _ point
    (FirstOrder.Derives.theory_weaken S.contains_binary_union
      (binary_union_term_spec_derives (Γ := Γ) {head}ₘ (term tail)))
  have hSingle := singleton_spec_membership_iff head {head}ₘ point
    (FirstOrder.Derives.theory_weaken
      (fun h => S.contains_ordered_pair (singleton_operator_theory_subset_ordered_pair_operator_theory h))
      (singleton_term_spec_derives (Γ := Γ) head))
  apply FirstOrder.Derives.iff_intro
  · have h := FirstOrder.Derives.iff_elim_left (FirstOrder.Derives.context_weaken_cons hUnion)
      (FirstOrder.Derives.assumption List.mem_cons_self)
    apply FirstOrder.Derives.disj_elim h
    · exact FirstOrder.Derives.disj_intro_left (FirstOrder.Derives.iff_elim_left
        (FirstOrder.Derives.context_weaken_cons (FirstOrder.Derives.context_weaken_cons hSingle))
        (FirstOrder.Derives.assumption List.mem_cons_self))
    · exact FirstOrder.Derives.disj_intro_right (FirstOrder.Derives.assumption List.mem_cons_self)
  · apply FirstOrder.Derives.iff_elim_right (FirstOrder.Derives.context_weaken_cons hUnion)
    apply FirstOrder.Derives.disj_elim (FirstOrder.Derives.assumption List.mem_cons_self)
    · exact FirstOrder.Derives.disj_intro_left (FirstOrder.Derives.iff_elim_right
        (FirstOrder.Derives.context_weaken_cons (FirstOrder.Derives.context_weaken_cons hSingle))
        (FirstOrder.Derives.assumption List.mem_cons_self))
    · exact FirstOrder.Derives.disj_intro_right (FirstOrder.Derives.assumption List.mem_cons_self)

theorem member_intro {T : SetTheory} (S : FiniteSequenceGraphSupport T)
    {free : SetContext} {Γ : Context signature free}
    {elements : List (SetOpenTerm free)} {element : SetOpenTerm free}
    (h : element ∈ elements) : Derives T Γ (element ∈ₘ term elements) := by
  induction elements with
  | nil => cases h
  | cons head tail ih =>
      apply FirstOrder.Derives.iff_elim_right (cons_member_iff S head element tail)
      rcases List.mem_cons.mp h with rfl | h
      · exact FirstOrder.Derives.disj_intro_left (Metatheory.Derives.equality_refl _)
      · exact FirstOrder.Derives.disj_intro_right (ih h)

theorem member_elim {T : SetTheory} (S : FiniteSequenceGraphSupport T)
    {free : SetContext} {Γ : Context signature free}
    (elements : List (SetOpenTerm free)) (point : SetOpenTerm free) (conclusion : SetOpenFormula free)
    (hMember : Derives T Γ (point ∈ₘ term elements))
    (hCases : ∀ element, element ∈ elements → Derives T ((point ≐ₘ element) :: Γ) conclusion) :
    Derives T Γ conclusion := by
  induction elements generalizing Γ with
  | nil =>
      exact FirstOrder.Derives.falsum_elim (FirstOrder.Derives.neg_elim hMember
        (FirstOrder.Derives.theory_weaken S.contains_empty_set
          (empty_set_term_has_no_members (Γ := Γ) point)))
  | cons head tail ih =>
      apply FirstOrder.Derives.disj_elim
        (FirstOrder.Derives.iff_elim_left (cons_member_iff S head point tail) hMember)
      · exact hCases head (List.mem_cons_self)
      · apply ih (FirstOrder.Derives.assumption List.mem_cons_self)
        intro element hElement
        exact FirstOrder.Derives.context_weaken
          (by intro φ hφ; simp only [List.mem_cons] at hφ ⊢; exact hφ.elim Or.inl (Or.inr ∘ Or.inr))
          (hCases element (List.mem_cons_of_mem head hElement))

/-- 有限集合上的全称引入，将任意对象成员反演为给定列表的一个元素。 -/
theorem forall_intro {T : SetTheory} (S : FiniteSequenceGraphSupport T)
    {free : SetContext} {Γ : Context signature free}
    (elements : List (SetOpenTerm free)) (body : SetFormula [SetSort.set] free)
    (hBody : ∀ element, element ∈ elements → Derives T Γ (body.instantiateTop element)) :
    Derives T Γ (Formula.LevyBound.boundedForall set_levy_bound (term elements) body) := by
  apply bounded_forall_intro
  let point : SetOpenTerm (SetSort.set :: free) := FreshVariable.newest (σ := signature) (free := free) SetSort.set
  let lifted := elements.map (fun element => element.weakenFree SetSort.set)
  let Δ := (point ∈ₘ term lifted) :: FreshVariable.extendContext SetSort.set Γ
  have hMember : Derives T Δ (point ∈ₘ term lifted) := FirstOrder.Derives.assumption List.mem_cons_self
  have hResult : Derives T Δ (Formula.openBoundTop (σ := signature) SetSort.set body) := by
    apply member_elim S lifted point _ hMember
    intro element hElement
    obtain ⟨original, hOriginal, rfl⟩ := List.mem_map.mp hElement
    have h := FirstOrder.Derives.context_weaken_cons (assumption := point ≐ₘ original.weakenFree SetSort.set)
      (FirstOrder.Derives.context_weaken_cons (assumption := point ∈ₘ term lifted)
        (fresh_context_weaken (hBody original hOriginal)))
    rw [← Formula.instantiateTop_weakenFree] at h
    have hTransport := FirstOrder.Derives.eq_subst
      (body := body.weakenFree SetSort.set)
      (FirstOrder.Derives.eq_symm (FirstOrder.Derives.assumption List.mem_cons_self)) h
    simpa only [Δ, Formula.openBoundTop_eq_instantiateTop_weakenFree] using hTransport
  simpa only [Δ, lifted, point, term_weakenFree] using hResult

theorem mem_powerSet {T : SetTheory} (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    {free : SetContext} {Γ : Context signature free}
    (elements : List (SetOpenTerm free)) (bound : SetOpenTerm free)
    (hMember : ∀ element, element ∈ elements → Derives T Γ (element ∈ₘ bound)) :
    Derives T Γ (term elements ∈ₘ 𝒫ₘ(bound)) := by
  apply FirstOrder.Derives.iff_elim_right (FirstOrder.Derives.theory_weaken hPower
    (mem_power_set_term_iff_subset bound (term elements)))
  apply FirstOrder.Derives.iff_elim_right (FirstOrder.Derives.theory_weaken
    (fun h => hPower (Or.inr (Or.inr h))) (subset_definition_instance_derives (term elements) bound))
  have hAll : Derives T Γ (Formula.LevyBound.boundedForall set_levy_bound (term elements)
      ((.bvar .here) ∈ₘ bound.weakenBound SetSort.set)) := by
    apply forall_intro S elements
    intro element hElement
    simpa [Formula.instantiateTop, Formula.substitute, Substitution.instantiateTop,
      Formula.substituteMapped, Arguments.substituteMapped, Term.substituteMapped,
      VariableSubstitution.instantiateTop] using hMember element hElement
  simpa [subset_condition, Formula.forallFreeTop, Formula.abstractFreeTop, Formula.substitute,
    Substitution.abstractFreeTop, Formula.substituteMapped, Arguments.substituteMapped,
    Term.substituteMapped, VariableSubstitution.abstractFreeTop,
    Formula.LevyBound.boundedForall, set_levy_bound, Formula.LevyBound.membership,
    Function.comp_def] using hAll

end YesMetaZFC.Automation.ObjectFiniteSet
end _merged_0_ObjectFiniteSet

section _merged_1_ObjectTrace
/-!
# 由固定局部规则定义的统一对象轨迹

轨迹是有界集合的子集；其成员既可以有重复构造来源，也可以包含与根无关的行。
正向证明构造有限闭合轨迹，负向消去接受任意对象轨迹，不要求轨迹来自宿主解析。
-/
namespace YesMetaZFC.Automation.ObjectTrace
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

/-- 局部规则的两个槽位依次为当前行和整个轨迹。 -/
noncomputable def closed (step : FormulaTemplate.Binary) {bound free : SetContext}
    (trace : SetTerm bound free) : SetFormula bound free :=
  Formula.LevyBound.boundedForall set_levy_bound trace
    (step (.bvar .here) (trace.weakenBound SetSort.set))

noncomputable def witnessBody (step : FormulaTemplate.Binary) {bound free : SetContext}
    (root trace : SetTerm bound free) : SetFormula bound free :=
  (root ∈ₘ trace) ∧ₘ closed step trace

/-- 一个固定模板同时约束所有输入，输入只占根行码和载体两个槽位。 -/
noncomputable def condition (step : FormulaTemplate.Binary) {bound free : SetContext}
    (carrier root : SetTerm bound free) : SetFormula bound free :=
  Formula.LevyBound.boundedExists set_levy_bound (𝒫ₘ(carrier))
    (witnessBody step (root.weakenBound SetSort.set) (.bvar .here))

theorem condition_delta0 (step : FormulaTemplate.Binary)
    (hStep : Formula.IsDelta0 set_levy_bound step.body)
    {bound free : SetContext} (carrier root : SetTerm bound free) :
    Formula.IsDelta0 set_levy_bound (condition step carrier root) :=
  Formula.IsDelta0.bounded_exists _ (Formula.IsDelta0.conj
    (Formula.IsDelta0.rel _ _) (Formula.IsDelta0.bounded_forall _
      (step.instantiate_delta0 hStep _)))

@[simp] theorem closed_substituteMapped (step : FormulaTemplate.Binary)
    {sb sf tb tf : SetContext} (trace : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (closed step trace).substituteMapped bs fs =
      closed step (trace.substituteMapped bs fs) := by
  have hTrace := Term.substituteMapped_weakenBound SetSort.set bs fs trace
  dsimp only [closed, Formula.LevyBound.boundedForall, Formula.substituteMapped]
  apply congrArg (Formula.forallE (σ := signature) SetSort.set)
  apply congr
  · exact congrArg Formula.imp (congrArg
      (fun t => (.bvar .here : SetTerm (SetSort.set :: tb) tf) ∈ₘ t) hTrace)
  · exact (FormulaTemplate.apply_two_substituteMapped step (.bvar .here)
      (trace.weakenBound SetSort.set) (VariableSubstitution.liftBound SetSort.set bs)
      (VariableSubstitution.weakenBound SetSort.set fs)).trans
        (congrArg (fun t => step (.bvar .here) t) hTrace)

@[simp] theorem witnessBody_instantiateTop (step : FormulaTemplate.Binary)
    {free : SetContext} (root trace : SetOpenTerm free) :
    (witnessBody step (root.weakenBound SetSort.set) (.bvar .here)).instantiateTop trace =
      witnessBody step root trace := by
  exact congr (congrArg Formula.conj
    (congrArg (fun t : SetOpenTerm free => t ∈ₘ trace)
      (Term.instantiateTop_weakenBound trace root)))
    (closed_substituteMapped step (.bvar .here)
      (VariableSubstitution.instantiateTop trace) VariableSubstitution.freeId)

@[simp] theorem step_instantiateTop (step : FormulaTemplate.Binary)
    {free : SetContext} (trace row : SetOpenTerm free) :
    (step (.bvar .here) (trace.weakenBound SetSort.set)).instantiateTop row = step row trace := by
  exact (FormulaTemplate.apply_two_substituteMapped step (.bvar .here)
    (trace.weakenBound SetSort.set) (VariableSubstitution.instantiateTop row)
    VariableSubstitution.freeId).trans
      (congrArg (fun t => step row t) (Term.instantiateTop_weakenBound row trace))

theorem positive {T : SetTheory} (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    (step : FormulaTemplate.Binary) {free : SetContext} {Γ : Context signature free}
    (carrier root : SetOpenTerm free) (rows : List (SetOpenTerm free))
    (hRoot : root ∈ rows)
    (hBound : ∀ row, row ∈ rows → Derives T Γ (row ∈ₘ carrier))
    (hStep : ∀ row, row ∈ rows → Derives T Γ (step row (ObjectFiniteSet.term rows))) :
    Derives T Γ (condition step carrier root) := by
  apply bounded_exists_intro _ _ (ObjectFiniteSet.term rows)
    (ObjectFiniteSet.mem_powerSet S hPower rows carrier hBound)
  rw [witnessBody_instantiateTop]
  apply FirstOrder.Derives.conj_intro (ObjectFiniteSet.member_intro S hRoot)
  apply ObjectFiniteSet.forall_intro S rows
  intro row hRow
  rw [step_instantiateTop]
  exact hStep row hRow

theorem closed_elim {T : SetTheory} (step : FormulaTemplate.Binary)
    {free : SetContext} {Γ : Context signature free} (trace row : SetOpenTerm free)
    (hClosed : Derives T Γ (closed step trace)) (hMember : Derives T Γ (row ∈ₘ trace)) :
    Derives T Γ (step row trace) := by
  have h := bounded_forall_elim trace
    (step (.bvar .here) (trace.weakenBound SetSort.set)) row hClosed hMember
  rwa [step_instantiateTop] at h

@[simp] theorem witnessBody_substituteMapped (step : FormulaTemplate.Binary)
    {sb sf tb tf : SetContext} (root trace : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (witnessBody step root trace).substituteMapped bs fs =
      witnessBody step (root.substituteMapped bs fs) (trace.substituteMapped bs fs) := by
  exact congrArg (Formula.conj ((root.substituteMapped bs fs) ∈ₘ (trace.substituteMapped bs fs)))
    (closed_substituteMapped step trace bs fs)

@[simp] theorem condition_substituteMapped (step : FormulaTemplate.Binary)
    {sb sf tb tf : SetContext} (carrier root : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (condition step carrier root).substituteMapped bs fs =
      condition step (carrier.substituteMapped bs fs) (root.substituteMapped bs fs) := by
  have hCarrier := Term.substituteMapped_weakenBound SetSort.set bs fs (𝒫ₘ(carrier))
  have hRoot := Term.substituteMapped_weakenBound SetSort.set bs fs root
  dsimp only [condition, Formula.LevyBound.boundedExists, Formula.substituteMapped]
  apply congrArg (Formula.existsE (σ := signature) SetSort.set)
  apply congr
  · exact congrArg Formula.conj (congrArg
      (fun t => (.bvar .here : SetTerm (SetSort.set :: tb) tf) ∈ₘ t) hCarrier)
  · exact (witnessBody_substituteMapped step (root.weakenBound SetSort.set) (.bvar .here)
      (VariableSubstitution.liftBound SetSort.set bs)
      (VariableSubstitution.weakenBound SetSort.set fs)).trans
        (congrArg (fun t => witnessBody step t (.bvar .here)) hRoot)

@[simp] theorem witnessBody_openBoundTop (step : FormulaTemplate.Binary)
    {free : SetContext} (root : SetOpenTerm free) :
    Formula.openBoundTop (σ := signature) SetSort.set
      (witnessBody step (root.weakenBound SetSort.set) (.bvar .here)) =
      witnessBody step (root.weakenFree SetSort.set)
        (FreshVariable.newest (σ := signature) (free := free) SetSort.set) := by
  unfold Formula.openBoundTop
  rw [witnessBody_substituteMapped]
  change witnessBody step
    (Term.openBoundTop (σ := signature) SetSort.set (root.weakenBound SetSort.set))
    (FreshVariable.newest (σ := signature) (free := free) SetSort.set) = _
  rw [Term.openBoundTop_weakenBound]

/-- 只要局部闭合排除根行，就排除所有对象轨迹；不要求见证标准或已经解析。 -/
theorem negative {T : SetTheory} (step : FormulaTemplate.Binary) (carrier : SetTerm [] []) (root : Nat)
    (hRefute : ∀ (Γ : Context signature [SetSort.set]) (trace : SetOpenTerm [SetSort.set]),
      Derives T Γ (closed step trace) → Derives T Γ (¬ₘ ((numₘ(root)) ∈ₘ trace))) :
    Derives T [] (¬ₘ condition step carrier (numₘ(root))) := by
  apply FirstOrder.Derives.neg_intro
  apply bounded_exists_elim (𝒫ₘ(carrier))
    (witnessBody step ((numₘ(root) : SetTerm [] []).weakenBound SetSort.set) (.bvar .here)) Formula.falsum
    (FirstOrder.Derives.assumption List.mem_cons_self)
  let body := witnessBody step ((numₘ(root) : SetTerm [] []).weakenBound SetSort.set) (.bvar .here)
  let Δ : Context signature [SetSort.set] :=
    Formula.openBoundTop (σ := signature) SetSort.set (bounded_exists_body (𝒫ₘ(carrier)) body) ::
      FreshVariable.extendContext SetSort.set [condition step carrier (numₘ(root))]
  have hOpened := FirstOrder.Derives.assumption (T := T) (Γ := Δ)
    (formula := Formula.openBoundTop (σ := signature) SetSort.set
      (bounded_exists_body (𝒫ₘ(carrier)) body)) List.mem_cons_self
  rw [bounded_exists_body_openBoundTop] at hOpened
  have hBody := FirstOrder.Derives.conj_elim_right hOpened
  have hBody' := Eq.mp (congrArg (fun φ : SetOpenFormula [SetSort.set] => Derives T Δ φ)
    (witnessBody_openBoundTop step (numₘ(root) : SetTerm [] []))) hBody
  simp only [finite_numeral_term_weakenFree] at hBody'
  exact FirstOrder.Derives.neg_elim (FirstOrder.Derives.conj_elim_left hBody')
    (hRefute Δ _ (FirstOrder.Derives.conj_elim_right hBody'))

end YesMetaZFC.Automation.ObjectTrace
end _merged_1_ObjectTrace
