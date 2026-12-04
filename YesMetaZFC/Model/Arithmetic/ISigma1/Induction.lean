import YesMetaZFC.Logic.Arithmetic.ISigma1.Order
import YesMetaZFC.Model.Arithmetic.Fragment
import YesMetaZFC.Model.Arithmetic.Order

/-! # 一阶归纳片段的模型包含 -/
namespace YesMetaZFC.Model.Arithmetic.ISigma1
open Logic FirstOrder Logic.Arithmetic.ISigma1
set_option autoImplicit false
universe u
local notation "σ" => Logic.Arithmetic.signature_m

theorem delta_m {M : Structure.{0,0,0,u} σ} (h : Theory.Models M theory_m) : Theory.Models M delta_theory_m :=
  fun θ ht => h θ (extends_delta_m ht)

theorem qf_m {M : Structure.{0,0,0,u} σ} (h : Theory.Models M delta_theory_m) : Theory.Models M Logic.Arithmetic.Fragment.qf_m :=
  fun θ ht => h θ (delta_extends_qf_m ht)

variable {M : Structure.{0,0,0,u} σ} {Γ Δ : SortContext σ}
local notation "N" => Logic.Arithmetic.sort_m.num

theorem all_sat_m (η : Env M Γ Δ) (t : Term σ Γ Δ N) (φ : Formula σ (N :: Γ) Δ) :
    (Logic.Arithmetic.ISigma1.all_lt_m t φ).satisfies η ↔ ∀ n : num_l M, lt_l n (t.eval η) → φ.satisfies (η.pushBound n) := by
  simp only [Logic.Arithmetic.ISigma1.all_lt_m, Formula.satisfies, Arithmetic.lt_sat_m, Term.eval_weakenBound]
  rfl

theorem ex_sat_m (η : Env M Γ Δ) (t : Term σ Γ Δ N) (φ : Formula σ (N :: Γ) Δ) :
    (Logic.Arithmetic.ISigma1.ex_lt_m t φ).satisfies η ↔ ∃ n : num_l M, lt_l n (t.eval η) ∧ φ.satisfies (η.pushBound n) := by
  simp only [Logic.Arithmetic.ISigma1.ex_lt_m, Formula.satisfies, Arithmetic.lt_sat_m, Term.eval_weakenBound]
  rfl

end YesMetaZFC.Model.Arithmetic.ISigma1
