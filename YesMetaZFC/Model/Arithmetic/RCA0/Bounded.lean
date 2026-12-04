import YesMetaZFC.Logic.Arithmetic.RCA0.Axioms
import YesMetaZFC.Model.Arithmetic.Standard
import YesMetaZFC.Model.Arithmetic.Z2.SetDomain
import YesMetaZFC.Model.Arithmetic.Z2.Order

/-! # 标准数域上带混合参数的有界数量词 -/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.RCA0
set_option autoImplicit false
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
variable {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}} {Γ Δ : SortContext τ}
local notation "𝒩" => Z2.set_structure_l standard_m C hC

theorem le_nat_m (a b : Nat) : Z2.le_l (ℳ := 𝒩) a b ↔ a ≤ b :=
  ⟨fun ⟨_, hk⟩ => Nat.le.intro hk, Nat.le.dest⟩

theorem lt_nat_m (a b : Nat) : Z2.lt_l (ℳ := 𝒩) a b ↔ a < b := le_nat_m (C := C) (hC := hC) (a+1) b

theorem lt_sat_nat_m (η : Env 𝒩 Γ Δ) (t u : Term τ Γ Δ N) :
    (Logic.Arithmetic.Z2.lt_m t u).satisfies η ↔ Nat.lt (t.eval η) (u.eval η) :=
  (Z2.lt_sat_m η t u).trans (lt_nat_m (C := C) (hC := hC) _ _)

theorem all_lt_sat_m (η : Env 𝒩 Γ Δ) (t : Term τ Γ Δ N) (φ : Formula τ (N :: Γ) Δ) :
    (all_lt_m t φ).satisfies η ↔ ∀ i : Nat, Nat.lt i (t.eval η) →
      φ.satisfies (η.pushBound (show (𝒩).Carrier N from i)) := by
  simp only [all_lt_m, Formula.satisfies, lt_sat_nat_m, Term.eval_weakenBound]
  rfl

theorem ex_lt_sat_m (η : Env 𝒩 Γ Δ) (t : Term τ Γ Δ N) (φ : Formula τ (N :: Γ) Δ) :
    (ex_lt_m t φ).satisfies η ↔ ∃ i : Nat, Nat.lt i (t.eval η) ∧
      φ.satisfies (η.pushBound (show (𝒩).Carrier N from i)) := by
  simp only [ex_lt_m, Formula.satisfies, lt_sat_nat_m, Term.eval_weakenBound]
  rfl

end YesMetaZFC.Model.Arithmetic.RCA0
