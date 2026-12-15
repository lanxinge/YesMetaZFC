import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.FiniteSequenceGraph
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.IntrinsicQuantifier
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.IntrinsicFormulaTemplate
import YesMetaZFC.Tactic.Metatheory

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

@[simp] theoremₛ term_substituteMapped {sb sf tb tf : SetContext}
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

@[simp] theoremₛ term_renameMapped {sb sf tb tf : SetContext}
    (elements) (bs : VariableRenaming sb tb) (fs : VariableRenaming sf tf) :
    (term elements).renameMapped bs fs =
      term (elements.map (fun element => element.renameMapped bs fs)) := by
  induction elements with
  | nil => rfl
  | cons head tail ih =>
      exact congrArg
        (fun rest => {head.renameMapped bs fs}ₘ ∪ₘ rest) ih

@[simp] theoremₛ term_weakenFree {bound free} (elements : List (SetTerm bound free)) :
    (term elements).weakenFree SetSort.set =
      term (elements.map (fun element => element.weakenFree SetSort.set)) :=
  term_renameMapped elements _ _

@[simp] theoremₛ term_weakenBound {bound free} (elements) :
    (term elements).weakenBound SetSort.set =
      term (elements.map (fun element => element.weakenBound SetSort.set)) :=
  term_renameMapped elements _ _

theoremₛ cons_member_iff {T} (S : FiniteSequenceGraphSupport T)
    {free} {Γ}
    (head point : SetOpenTerm free) (tail : List (SetOpenTerm free)) :
    Derives T Γ ((point ∈ₘ term (head :: tail)) ↔ₘ
      ((point ≐ₘ head) ∨ₘ (point ∈ₘ term tail))) := by
  have hBin : Theory.Extends T binary_union_operator_theory := S.contains_binary_union
  have hSingleExt : Theory.Extends T singleton_operator_theory := fun h =>
    S.contains_ordered_pair (singleton_operator_theory_subset_ordered_pair_operator_theory h)
  rw [term]
  change Derives T Γ _
  deriveₘ [binary_union_spec_membership_iff {head}ₘ (term tail) _ point
      (binary_union_term_spec_derives (Γ := Γ) {head}ₘ (term tail)),
    singleton_spec_membership_iff head {head}ₘ point (singleton_term_spec_derives (Γ := Γ) head)]

theoremₛ member_intro {T : SetTheory} (S)
    {free : SetContext} {Γ : Context signature free}
    {elements : List (SetOpenTerm free)} {element : SetOpenTerm free}
    (h : element ∈ elements) : Derives T Γ (element ∈ₘ term elements) := by
  induction h with
  | head tail => exact .iff_elim_right (cons_member_iff S _ _ tail) (.disj_intro_left (.eq_refl _))
  | tail head _ ih => exact .iff_elim_right (cons_member_iff S head _ _) (.disj_intro_right ih)

theoremₛ member_elim .. (S)
    {free} {Γ}
    (elements : List (SetOpenTerm free)) (point) (conclusion : SetOpenFormula free)
    (hMember : Derives T Γ (point ∈ₘ term elements))
    (hCases : ∀ element, element ∈ elements → Derives T ((point ≐ₘ element) :: Γ) conclusion) :
    Derives T Γ conclusion := by
  induction elements generalizing Γ with
  | nil =>
      rw [term] at hMember
      exact .falsum_elim (.neg_elim hMember
        ((empty_set_term_has_no_members point).theory_weaken S.contains_empty_set))
  | cons head tail ih =>
      refine .disj_elim (.iff_elim_left (cons_member_iff S head point tail) hMember)
        (hCases head List.mem_cons_self) (ih (.assumption List.mem_cons_self) ?_)
      intro x hx
      deriveₘ only [hCases x (List.mem_cons_of_mem head hx)]

/-- 将规范 fresh 槽中的列表成员消去并按元素实例运输到展开体。 -/
private theoremₛ lifted_member_elim {T : SetTheory} (S : FiniteSequenceGraphSupport T)
    {free : SetContext} {Γ : Context signature free}
    (elements : List (SetOpenTerm free))
    (body : SetFormula [SetSort.set] free)
    (hBody : ∀ element, element ∈ elements → Derives T Γ (body.instantiateTop element)) :
    Derives T
      ((FreshVariable.newest (σ := signature) (free := free) SetSort.set ∈ₘ
          (term elements).weakenFree SetSort.set) ::
        FreshVariable.extendContext SetSort.set Γ)
      (Formula.openBoundTop (σ := signature) SetSort.set body) := by
  let point : SetOpenTerm (SetSort.set :: free) :=
    FreshVariable.newest (σ := signature) (free := free) SetSort.set
  rw [term_weakenFree, Formula.openBoundTop_eq_instantiateTop_weakenFree]
  apply member_elim S _ point _ (.assumption List.mem_cons_self)
  intro element hElement
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hElement
  have h := fresh_context_weaken (hBody x hx)
  rw [← Formula.instantiateTop_weakenFree] at h
  exact .eq_subst (body := body.weakenFree SetSort.set)
    (.eq_symm (.assumption List.mem_cons_self)) h.context_weaken_cons.context_weaken_cons

/-- 有限集合上的全称引入，将任意对象成员反演为给定列表的一个元素。 -/
theoremₛ forall_intro {T} (S)
    {free} {Γ}
    (elements) (body : SetFormula [SetSort.set] free)
    (hBody : ∀ element, element ∈ elements → Derives T Γ (body.instantiateTop element)) :
    Derives T Γ (Formula.LevyBound.boundedForall set_levy_bound (term elements) body) :=
  bounded_forall_intro (term elements) body (lifted_member_elim S elements body hBody)

theoremₛ mem_powerSet {T} (S)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    {free} {Γ}
    (elements) (bound : SetOpenTerm free)
    (hMember : ∀ element, element ∈ elements → Derives T Γ (element ∈ₘ bound)) :
    Derives T Γ (term elements ∈ₘ 𝒫ₘ(bound)) := by
  apply FirstOrder.Derives.iff_elim_right
    ((mem_power_set_term_iff_subset (Γ := Γ) bound (term elements)).theory_weaken hPower)
  apply subset_intro (fun h => hPower (Or.inr (Or.inr h)))
  have h := lifted_member_elim S elements ((.bvar .here) ∈ₘ bound.weakenBound SetSort.set)
    (fun x hx => (instantiate_top_membership bound x).symm ▸ hMember x hx)
  change Derives T _ (FreshVariable.newest (σ := signature) (free := free) SetSort.set ∈ₘ
    Term.openBoundTop (σ := signature) SetSort.set (bound.weakenBound SetSort.set)) at h
  rwa [Term.openBoundTop_weakenBound] at h

end YesMetaZFC.Automation.ObjectFiniteSet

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

theoremₛ condition_delta0 (step : FormulaTemplate.Binary)
    (hStep : Formula.IsDelta0 set_levy_bound step.body)
    {bound free} (carrier root : SetTerm bound free) :
    Formula.IsDelta0 set_levy_bound (condition step carrier root) :=
  .bounded_exists (𝒫ₘ(carrier))
    (.conj (.rel _ _) (.bounded_forall (.bvar .here) (step.instantiate_delta0 hStep _)))

@[simp] theoremₛ closed_substituteMapped (step)
    {sb sf tb tf : SetContext} (trace : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (closed step trace).substituteMapped bs fs =
      closed step (trace.substituteMapped bs fs) := by
  simp only [closed, Formula.LevyBound.boundedForall, Formula.substituteMapped,
    Formula.LevyBound.membership_substituteMapped, FormulaTemplate.apply_two_substituteMapped,
    Term.substituteMapped_weakenBound]
  rfl

@[simp] theoremₛ witnessBody_instantiateTop (step)
    {free} (root trace : SetOpenTerm free) :
    (witnessBody step (root.weakenBound SetSort.set) (.bvar .here)).instantiateTop trace =
      witnessBody step root trace := by
  exact congr (congrArg Formula.conj
    (congrArg (fun t : SetOpenTerm free => t ∈ₘ trace)
      (Term.instantiateTop_weakenBound trace root)))
    (closed_substituteMapped step (.bvar .here)
      (VariableSubstitution.instantiateTop trace) VariableSubstitution.freeId)

@[simp] theoremₛ step_instantiateTop (step)
    {free} (trace row : SetOpenTerm free) :
    (step (.bvar .here) (trace.weakenBound SetSort.set)).instantiateTop row = step row trace := by
  exact (FormulaTemplate.apply_two_substituteMapped step (.bvar .here)
    (trace.weakenBound SetSort.set) (VariableSubstitution.instantiateTop row)
    VariableSubstitution.freeId).trans
      (congrArg (fun t => step row t) (Term.instantiateTop_weakenBound row trace))

theoremₛ positive {T} (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    (step) {free} {Γ}
    (carrier root : SetOpenTerm free) (rows : List (SetOpenTerm free))
    (hRoot : root ∈ rows)
    (hBound : ∀ row, row ∈ rows → Derives T Γ (row ∈ₘ carrier))
    (hStep : ∀ row, row ∈ rows → Derives T Γ (step row (ObjectFiniteSet.term rows))) :
    Derives T Γ (condition step carrier root) := by
  apply bounded_exists_intro _ _ (ObjectFiniteSet.term rows)
    (ObjectFiniteSet.mem_powerSet S hPower rows carrier hBound)
  rw [witnessBody_instantiateTop]
  refine .conj_intro (ObjectFiniteSet.member_intro S hRoot) ?_
  apply ObjectFiniteSet.forall_intro S rows
  intro row hRow
  rw [step_instantiateTop]
  exact hStep row hRow

theoremₛ closed_elim {T : SetTheory} (step)
    {free : SetContext} {Γ : Context signature free} (trace row)
    (hClosed : Derives T Γ (closed step trace)) (hMember : Derives T Γ (row ∈ₘ trace)) :
    Derives T Γ (step row trace) := by
  have h := bounded_forall_elim trace
    (step (.bvar .here) (trace.weakenBound SetSort.set)) row hClosed hMember
  rwa [step_instantiateTop] at h

@[simp] theoremₛ witnessBody_substituteMapped (step)
    .. (root trace : SetTerm sb sf)
    (bs fs) :
    (witnessBody step root trace).substituteMapped bs fs =
      witnessBody step (root.substituteMapped bs fs) (trace.substituteMapped bs fs) := by
  exact congrArg (Formula.conj ((root.substituteMapped bs fs) ∈ₘ (trace.substituteMapped bs fs)))
    (closed_substituteMapped step trace bs fs)

@[simp] theoremₛ condition_substituteMapped (step)
    .. (carrier root : SetTerm sb sf)
    (bs fs) :
    (condition step carrier root).substituteMapped bs fs =
      condition step (carrier.substituteMapped bs fs) (root.substituteMapped bs fs) := by
  simp only [condition, Formula.LevyBound.boundedExists, Formula.substituteMapped,
    Formula.LevyBound.membership_substituteMapped, witnessBody_substituteMapped,
    Term.substituteMapped_weakenBound]
  rfl

@[simp] theoremₛ witnessBody_openBoundTop (step)
    {free} (root) :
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
theoremₛ negative {T : SetTheory} (step) (carrier : SetTerm [] []) (root : Nat)
    (hRefute : ∀ (Γ : Context signature [SetSort.set]) (trace : SetOpenTerm [SetSort.set]),
      Derives T Γ (closed step trace) → Derives T Γ (¬ₘ ((numₘ(root)) ∈ₘ trace))) :
    Derives T [] (¬ₘ condition step carrier (numₘ(root))) := by
  let body := witnessBody step ((numₘ(root) : SetTerm [] []).weakenBound SetSort.set) (.bvar .here)
  apply FirstOrder.Derives.neg_intro
  apply bounded_exists_elim (𝒫ₘ(carrier)) body Formula.falsum (.assumption List.mem_cons_self)
  -- 任取轨迹，闭合性排除根行，与见证中的根行成员证明矛盾。
  dsimp only [body]
  rw [bounded_exists_body_openBoundTop, witnessBody_openBoundTop, finite_numeral_term_weakenFree]
  refine .neg_elim ?_ (hRefute _ (FreshVariable.newest (σ := signature) SetSort.set) ?_)
  · exact .conj_elim_left (.conj_elim_right (.assumption List.mem_cons_self))
  · exact .conj_elim_right (.conj_elim_right (.assumption List.mem_cons_self))

end YesMetaZFC.Automation.ObjectTrace
