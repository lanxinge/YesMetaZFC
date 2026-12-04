import YesMetaZFC.Logic.Arithmetic.RCA0.ParamInduction
import YesMetaZFC.Model.Arithmetic.Standard
import YesMetaZFC.Model.Arithmetic.Z2.SetDomain
import YesMetaZFC.Model.Arithmetic.Z2.Comprehension

/-! # 任意标准数域集族满足带参数的数归纳 -/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.RCA0
set_option autoImplicit false

local notation "τ" => Logic.Arithmetic.Z2.signature_m

/-- 数域与标准算术同构时，每个带参数数归纳实例都由自然数归纳给出。 -/
theorem standard_induction_m {L : Structure.{0,0,0,0} τ} (e : Str_iso standard_m (Z2.reduct_m L)) :
    Theory.Models L ParamInd.theory_m := by
  intro θ h
  cases h with
  | number k =>
    rw [←Logic.Arithmetic.PA.Translation.number_image_m]
    have hQ := (e.toStr_emb.models_iff e.surjective Logic.Arithmetic.Q.theory_m).mp q_models_m
    exact (Z2.sentence_sat_m _).mpr (hQ _ (.base k))
  | induction φ _ =>
    apply (Automation.ModelClosure.forall_close_iff _).mpr
    intro η
    apply (Z2.induction_sat_m φ η).mpr
    intro hi n
    obtain ⟨k, rfl⟩ := e.surjective Logic.Arithmetic.sort_m.num n
    induction k with
    | zero =>
      have z : e.map .num 0 = Z2.zero_l L := e.function_eq .zero .nil
      exact z.symm ▸ hi.1
    | succ k ih =>
      have s : e.map .num (k+1) = Z2.succ_l (e.map .num k) := e.function_eq .succ (.cons k .nil)
      exact s.symm ▸ hi.2 _ ih

theorem omega_induction_m (C : (Nat → Prop) → Prop) (hC : Nonempty {P // C P}) :
    Theory.Models (Z2.set_structure_l standard_m C hC) ParamInd.theory_m :=
  standard_induction_m (Z2.set_reduct_iso_l standard_m)

end YesMetaZFC.Model.Arithmetic.RCA0
