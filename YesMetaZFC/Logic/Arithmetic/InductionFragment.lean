import YesMetaZFC.Logic.Arithmetic.PA.Axioms
import YesMetaZFC.Logic.FirstOrder.QuantifierFragment

/-! # 由实际公式片段限制一阶算术归纳 -/
namespace YesMetaZFC.Logic.Arithmetic.Fragment
open FirstOrder
set_option autoImplicit false
local_alias "σ" => signature_m
local_alias "N" => sort_m.num

noncomputable abbrev Class_m := {Δ : SortContext σ} → OpenFormula σ (N :: Δ) → Prop

inductive axiom_m (F : Class_m) : Sentence σ → Prop where
  | number {θ : Sentence σ} : Q.theory_m θ → axiom_m F θ
  | induction {Δ : SortContext σ} (φ : OpenFormula σ (N :: Δ)) :
      F φ → axiom_m F (Metatheory.Formula.forall_close (PA.induction_m φ))

noncomputable abbrev theory_m (F : Class_m) : Theory σ := axiom_m F
noncomputable abbrev Open_m {Γ Δ : SortContext σ} (φ : Formula σ Γ Δ) : Prop := φ.quantifier_sorts_m (fun _ => false)
noncomputable abbrev qf_m : Theory σ := theory_m (fun φ => Open_m φ)

theorem extends_q_m (F : Class_m) : Theory.Extends (theory_m F) Q.theory_m := axiom_m.number

theorem pa_extends_m (F : Class_m) : Theory.Extends PA.theory_m (theory_m F) := by
  intro θ h; cases h with | number h => exact .robinson h | induction φ _ => exact .induction φ

theorem extends_m {F G : Class_m} (inc : ∀ {Δ} (φ : OpenFormula σ (N :: Δ)), G φ → F φ) :
    Theory.Extends (theory_m F) (theory_m G) := by
  intro θ h; cases h with | number h => exact .number h | induction φ h => exact .induction φ (inc φ h)

variable {T : Theory σ} {F : Class_m} {Δ : SortContext σ} {Γ : Context σ Δ} {φ : OpenFormula σ (N :: Δ)}

theorem rule_m (hT : Theory.Extends T (theory_m F)) (hφ : F φ)
    (h₀ : Derives T Γ (φ.instantiateFreeTop zero_m))
    (h₁ : Derives T (FreshVariable.extendContext N Γ) (.imp φ (φ.substituteFree PA.next_m))) :
    Derives T Γ (φ.forallFreeTop N) :=
  PA.induction_from_m (Metatheory.Derives.forall_close_open _ (Derives.theory_axiom (hT (.induction φ hφ)))) h₀ h₁

theorem term_m (hT : Theory.Extends T (theory_m F)) (hφ : F φ)
    (h₀ : Derives T Γ (φ.instantiateFreeTop zero_m))
    (h₁ : Derives T (FreshVariable.extendContext N Γ) (.imp φ (φ.substituteFree PA.next_m))) (t : OpenTerm σ Δ N) :
    Derives T Γ (φ.instantiateFreeTop t) := by
  simpa only [Formula.forallFreeTop, Formula.instantiateTop_abstractFreeTop] using Derives.forall_elim t (rule_m hT hφ h₀ h₁)

end YesMetaZFC.Logic.Arithmetic.Fragment
