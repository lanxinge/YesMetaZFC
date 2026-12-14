import YesMetaZFC.Model.ZFC.Pure.PureStructuralCodeBounds
import YesMetaZFC.Logic.FirstOrder.FormalSystem.LogicalRuleEncoding

/-! # 九个独立逻辑公理模式集合

模式参数使用修正后的存在见证。各构造保留原良构性条件，以结构码的内部 ω
封闭性建立集合界，再用纯分离与外延性证明集合存在唯一。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureLogicalSchemaSets
open PureModel PureNaturalInduction PureStructuralCodeBounds
open _root_.YesMetaZFC.Automation.RelationalTranslation
open Nonlogical.BasicSetTheory FormalSystem
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature Expansion.model
universe x
noncomputable abbrev S := Nonlogical.BasicSetTheory.signature
noncomputable abbrev s := SetSort.set
variable {ℳ : Structure.{0,0,0,x} ℒ}

inductive Kind where
  | implicationDistribution
  | selfImplication
  | weakening
  | contradiction
  | classical
  | explosion
  | caseAnalysis
  | quantifierDistribution
  | equalityReflexivity
  deriving DecidableEq

noncomputable def parameters : Kind → SortContext S
  | .implicationDistribution => [s,s,s]
  | .selfImplication => [s]
  | .weakening => [s,s]
  | .contradiction => [s,s]
  | .classical => [s]
  | .explosion => [s,s]
  | .caseAnalysis => [s,s]
  | .quantifierDistribution => [s,s]
  | .equalityReflexivity => [s]

noncomputable def constructor (kind : Kind) : Term S [] (parameters kind) s :=
  match kind with
  | .implicationDistribution => implication_distribution_axiom_code_term (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))
  | .selfImplication => self_implication_axiom_code_term (.fvar .here)
  | .weakening => weakening_axiom_code_term (.fvar .here) (.fvar (.there .here))
  | .contradiction => contradiction_axiom_code_term (.fvar .here) (.fvar (.there .here))
  | .classical => classical_axiom_code_term (.fvar .here)
  | .explosion => explosion_axiom_code_term (.fvar .here) (.fvar (.there .here))
  | .caseAnalysis => case_analysis_axiom_code_term (.fvar .here) (.fvar (.there .here))
  | .quantifierDistribution => quantifier_distribution_axiom_code_term (.fvar .here) (.fvar (.there .here))
  | .equalityReflexivity => equality_reflexivity_axiom_code_term (.fvar .here)

noncomputable def condition (kind : Kind) : Formula S [] [s] :=
  match kind with
  | .implicationDistribution => implication_distribution_axiom_condition (.fvar .here)
  | .selfImplication => self_implication_axiom_condition (.fvar .here)
  | .weakening => weakening_axiom_condition (.fvar .here)
  | .contradiction => contradiction_axiom_condition (.fvar .here)
  | .classical => classical_axiom_condition (.fvar .here)
  | .explosion => explosion_axiom_condition (.fvar .here)
  | .caseAnalysis => case_analysis_axiom_condition (.fvar .here)
  | .quantifierDistribution => quantifier_distribution_axiom_condition (.fvar .here)
  | .equalityReflexivity => equality_reflexivity_axiom_condition (.fvar .here)

noncomputable def member (kind : Kind) : Formula ℒ [] [setSort] := openFormula PureSyntaxStage.interpretation (condition kind)
noncomputable def graph (kind : Kind) : Formula ℒ [] [setSort] := PureFunctionDefinitions.comprehension (member kind)

theoremₛ constructor_natural (hℳ : Theory.Models ℳ theory) (kind : Kind)
    (args : Values (E hℳ).model.Carrier (parameters kind))
    (hArgs : ∀ entry : Variable (parameters kind) s, membership ℳ ((templateEnv args).freeVal entry) (omega hℳ)) :
    membership ℳ ((constructor kind).eval (templateEnv args)) (omega hℳ) := by
  -- 按实际语法树组合封闭性；不让回溯搜索猜测构造子和变量槽。
  cases kind with
  | implicationDistribution =>
    exact binary hℳ _ .implication _ _
      (binary hℳ _ .implication _ _ (hArgs .here)
        (binary hℳ _ .implication _ _ (hArgs (.there .here)) (hArgs (.there (.there .here)))))
      (binary hℳ _ .implication _ _
        (binary hℳ _ .implication _ _ (hArgs .here) (hArgs (.there .here)))
        (binary hℳ _ .implication _ _ (hArgs .here) (hArgs (.there (.there .here)))))
  | selfImplication | weakening | equalityReflexivity =>
    balance [binary, hArgs]
  | contradiction =>
    exact binary hℳ _ .implication _ _ (hArgs .here)
      (binary hℳ _ .implication _ _
        (unary hℳ _ .negation _ (hArgs .here)) (hArgs (.there .here)))
  | classical =>
    exact binary hℳ _ .implication _ _
      (binary hℳ _ .implication _ _ (unary hℳ _ .negation _ (hArgs .here)) (hArgs .here))
      (hArgs .here)
  | explosion =>
    exact binary hℳ _ .implication _ _ (unary hℳ _ .negation _ (hArgs .here))
      (binary hℳ _ .implication _ _ (hArgs .here) (hArgs (.there .here)))
  | caseAnalysis =>
    exact binary hℳ _ .implication _ _
      (binary hℳ _ .implication _ _ (hArgs .here) (hArgs (.there .here)))
      (binary hℳ _ .implication _ _
        (binary hℳ _ .implication _ _
          (unary hℳ _ .negation _ (hArgs .here)) (hArgs (.there .here)))
        (hArgs (.there .here)))
  | quantifierDistribution =>
    exact binary hℳ _ .implication _ _
      (unary hℳ _ .universal _
        (binary hℳ _ .implication _ _ (hArgs .here) (hArgs (.there .here))))
      (binary hℳ _ .implication _ _
        (unary hℳ _ .universal _ (hArgs .here))
        (unary hℳ _ .universal _ (hArgs (.there .here))))

/-- 原模式成员条件本身给出 ω 界，没有在新定义中补加限制。 -/
theoremₛ condition_bounded (hℳ kind) (code : Carrier ℳ)
    (hCondition : (condition kind).satisfies (templateEnv (.cons code .nil) : Env (E hℳ).model [] [s])) :
    membership ℳ code (omega hℳ) := by
  let N (a : Carrier ℳ) := membership ℳ a (omega hℳ)
  let A := (E hℳ).model
  let ρ : Env A [] [s] := templateEnv (.cons code .nil)
  let d₀ : Carrier ℳ := A.funcInterp .emptySet .nil
  let d₁ : Carrier ℳ := A.funcInterp .successor (.cons d₀ .nil)
  let R (d a : Carrier ℳ) := A.relInterp .isFormulaCodeAt (.cons d (.cons a .nil))
  have take {Γ} {e : Env A [] Γ} {φ : Formula S [] (s :: Γ)}
      (h : (φ.existsFreeTop s).satisfies e) := (Formula.satisfies_existsFreeTop e φ).mp h
  -- 先把构造项的自然数界沿变量重命名拉回到任意环境。
  let Closed {Γ : SortContext S} (t : SetTerm [] Γ) :=
    ∀ v : Values A.Carrier Γ, (∀ i : Variable Γ s, N ((templateEnv v).freeVal i)) →
      N (t.eval (templateEnv v))
  have close {Γ Δ : SortContext S} {t : SetTerm [] Γ} (ht : Closed t)
      (e : Env A [] Δ) (r : Renaming S [] Γ [] Δ) (eq : code = (t.rename r).eval e)
      (h : ∀ i : Variable Γ s, N ((e.pullbackRenaming r).freeVal i)) : N code := by
    rw [eq, Term.eval_rename]
    rw [← _root_.YesMetaZFC.Automation.ModelClosure.template_of_env (e.pullbackRenaming r)] at h ⊢
    exact ht _ h
  -- 量词依次引入 a、b、c，环境按 c、b、a 排列，故参数位置反向对应。
  let r₁ : Renaming S [] [s] [] [s,s] :=
    .map VariableRenaming.empty (VariableRenaming.cons .here VariableRenaming.empty)
  let r₂ : Renaming S [] [s,s] [] [s,s,s] :=
    .map VariableRenaming.empty (VariableRenaming.cons (.there .here)
      (VariableRenaming.cons .here VariableRenaming.empty))
  let r₃ : Renaming S [] [s,s,s] [] [s,s,s,s] :=
    .map VariableRenaming.empty (VariableRenaming.cons (.there (.there .here))
      (VariableRenaming.cons (.there .here) (VariableRenaming.cons .here VariableRenaming.empty)))
  have one {p : Carrier ℳ → Prop} (hp : ∀ a, p a → N a) {t : SetTerm [] [s]} (ht : Closed t)
      (h : ∃ a, p a ∧ code = (t.rename r₁).eval (ρ.pushFree a)) : N code := by
    obtain ⟨a, u⟩ := h
    apply close ht _ r₁ u.2
    rintro (_ | i)
    · exact hp a u.1
    · cases i
  have two (d : Carrier ℳ) {t : SetTerm [] [s,s]} (ht : Closed t)
      (h : ∃ a b, (R d a ∧ R d b) ∧ code = (t.rename r₂).eval ((ρ.pushFree a).pushFree b)) :
      N code := by
    obtain ⟨a, b, u⟩ := h
    apply close ht _ r₂ u.2
    rintro (_ | (_ | i))
    · exact formula_at hℳ d a u.1.1
    · exact formula_at hℳ d b u.1.2
    · cases i
  have hk : Closed (constructor kind) := constructor_natural hℳ kind
  cases kind with
  | implicationDistribution =>
    obtain ⟨a, h⟩ := take hCondition
    obtain ⟨b, h⟩ := take h
    obtain ⟨c, u⟩ := take h
    apply close hk (((ρ.pushFree a).pushFree b).pushFree c) r₃ u.2
    rintro (_ | (_ | (_ | i)))
    · exact formula_at hℳ d₀ a u.1.1.1
    · exact formula_at hℳ d₀ b u.1.1.2
    · exact formula_at hℳ d₀ c u.1.2
    · cases i
  | selfImplication | classical => exact one (formula_at hℳ d₀) hk (take hCondition)
  | equalityReflexivity => exact one (term_at hℳ d₀) hk (take hCondition)
  | weakening | contradiction | explosion | caseAnalysis =>
    exact two d₀ hk ((take hCondition).imp fun _ => take)
  | quantifierDistribution => exact two d₁ hk ((take hCondition).imp fun _ => take)

theoremₛ member_bounded (hℳ kind code)
    (hMember : (member kind).satisfies (templateEnv (.cons code .nil))) : membership ℳ code (omega hℳ) := by
  balance [condition_bounded, Iff.mp, openFormula_correct, E, PureSyntaxStage.realizes]

theoremₛ functional (hℳ kind) :
    ∃ output : Carrier ℳ, (graph kind).satisfies (templateEnv (.cons output .nil)) ∧
      ∀ other, (graph kind).satisfies (templateEnv (.cons other .nil)) → other = output := by
  balance [PureSeparation.bounded_functional, member_bounded]

theoremₛ graph_correct (hℳ kind) (output : Carrier ℳ) :
    (graph kind).satisfies (templateEnv (.cons output .nil)) ↔
      ∀ code, membership ℳ code output ↔
        (condition kind).satisfies (templateEnv (.cons code .nil) : Env (E hℳ).model [] [s]) := by
  apply (PureFunctionDefinitions.comprehension_correct (member kind) .nil output).trans
  apply forall_congr'; intro code
  exact iff_congr Iff.rfl (openFormula_correct (E hℳ) (PureSyntaxStage.realizes hℳ) (condition kind) (.cons code .nil))

theoremₛ dependencies_covered (kind) :
    formulaCovered PureSyntaxStage.functionCovered PureSyntaxStage.relationCovered (condition kind) = true := by
  cases kind <;> decide +kernel

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureLogicalSchemaSets
