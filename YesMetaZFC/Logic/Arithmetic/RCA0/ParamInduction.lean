import YesMetaZFC.Logic.Arithmetic.RCA0.Axioms

/-! # 带混合参数的 Σ⁰₁ 归纳子理论 -/
namespace YesMetaZFC.Logic.Arithmetic.RCA0.ParamInd
open FirstOrder
set_option autoImplicit false
local notation "τ" => Z2.signature_m
local notation "N" => Z2.sort_m.num

abbrev Class_m := {Δ : SortContext τ} → OpenFormula τ (N :: Δ) → Prop

inductive axiom_m (F : Class_m) : Sentence τ → Prop where
  | number (k : Robinson.base_m) : axiom_m F (Z2.number_m k)
  | induction {Δ : SortContext τ} (φ : OpenFormula τ (N :: Δ)) :
      F φ → axiom_m F (Metatheory.Formula.forall_close (Z2.induction_m φ))

abbrev fragment_m (F : Class_m) : Theory τ := axiom_m F
abbrev theory_m : Theory τ := fragment_m (fun φ => Sigma1_m φ)
abbrev delta_theory_m : Theory τ := fragment_m (fun φ => Bounded_m φ)

theorem extends_delta_m : Theory.Extends theory_m delta_theory_m := by
  intro θ h; cases h with | number k => exact .number k | induction φ hp => exact .induction φ (.bounded hp)

theorem rca_extends_m : Theory.Extends RCA0.theory_m theory_m := by
  intro θ h; cases h with | number k => exact .number k | induction φ hp => exact .induction φ hp

end YesMetaZFC.Logic.Arithmetic.RCA0.ParamInd
