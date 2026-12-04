import YesMetaZFC.Logic.Arithmetic.RCA0.Axioms
import YesMetaZFC.Model.Arithmetic.Z2.Comprehension

/-! # ACA₀ 模型中的算术理解和归纳 -/
namespace YesMetaZFC.Model.Arithmetic.ACA0
open Logic FirstOrder Logic.Arithmetic.ACA0
set_option autoImplicit false
universe u
local notation "τ" => Logic.Arithmetic.Z2.signature_m
variable {𝒩 : Structure.{0,0,0,u} τ} {Δ : SortContext τ}

theorem collect_m (hA : Theory.Models 𝒩 theory_m) (φ : OpenFormula τ (.num :: Δ))
    (h : arith_m φ) (η : Env 𝒩 [] Δ) :
    ∃ X : Z2.set_l 𝒩, ∀ n, Z2.mem_l n X ↔ φ.satisfies (η.pushFree n) :=
  (Z2.comprehension_sat_m φ η).mp
    ((Automation.ModelClosure.forall_close_iff _).mp (hA _ (.comprehension φ h)) η)

theorem arith_induct_m (hA : Theory.Models 𝒩 theory_m) (φ : OpenFormula τ (.num :: Δ))
    (h : arith_m φ) (η : Env 𝒩 [] Δ) (P : Z2.num_l 𝒩 → Prop)
    (hp : ∀ n, φ.satisfies (η.pushFree n) ↔ P n) (h₀ : P (Z2.zero_l 𝒩))
    (h₁ : ∀ n, P n → P (Z2.succ_l n)) : ∀ n, P n := by
  have hi := (induction_derives_m (Γ := []) (fun h => h) φ h).sound hA η (by intro χ hχ; cases hχ)
  have k := (Z2.induction_sat_m φ η).mp hi
    ⟨(hp _).mpr h₀, fun n hn => (hp _).mpr (h₁ n ((hp n).mp hn))⟩
  exact fun n => (hp n).mp (k n)

theorem models_rca_m (hA : Theory.Models 𝒩 theory_m) : Theory.Models 𝒩 Logic.Arithmetic.RCA0.theory_m := by
  intro φ hφ
  have p : Derives theory_m [] φ := Logic.Arithmetic.RCA0.aca_axiom_m hφ
  exact p.sound hA Env.empty (by intro χ hχ; cases hχ)

end YesMetaZFC.Model.Arithmetic.ACA0
