import YesMetaZFC.Model.Arithmetic.PA.Walk
import YesMetaZFC.Model.Arithmetic.Standard
import YesMetaZFC.Model.Arithmetic.Z2.SetDomain

/-! # 标准数域上确定步行的终点 -/
namespace YesMetaZFC.Model.Arithmetic.PA.Walk
open Logic FirstOrder
set_option autoImplicit false
variable {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}}
local notation "𝒩" => Z2.set_structure_l standard_m C hC
local notation "M" => Z2.reduct_m 𝒩

theorem standard_pa_m : Theory.Models M Logic.Arithmetic.PA.theory_m := by
  let e : Str_iso standard_m M := Z2.set_reduct_iso_l standard_m
  exact (e.toStr_emb.models_iff e.surjective _).mp pa_models_m

/-- 只需轨迹各点上的后继唯一，其他节点的转移可以任意。 -/
theorem standard_iff_m {E : Nat → Nat → Nat → Prop} (p : Nat → Nat)
    (step : ∀ i a, E i (p i) a ↔ p (i+1)=a) (n y : Nat) : walk_l (ℳ := M) E (p 0) n y ↔ p n=y := by
  have hPA := standard_pa_m (C := C) (hC := hC)
  induction n generalizing y with
  | zero => exact ⟨fun h => (zero_end_m hPA h).symm, fun h => History.zero_m _ _ hPA h.symm⟩
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨a, ha, he⟩ := last_m (n := n) hPA h
      rw [←(ih a).mp ha] at he
      exact (step n y).mp he
    · intro h
      exact History.step_m _ _ hPA ((ih _).mpr rfl) ((step n _).mpr h)

end YesMetaZFC.Model.Arithmetic.PA.Walk
