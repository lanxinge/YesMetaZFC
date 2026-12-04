import YesMetaZFC.Logic.Arithmetic.InductionFragment
import YesMetaZFC.Model.Arithmetic.PA.Induction

/-! # 受限归纳实例的模型语义 -/
namespace YesMetaZFC.Model.Arithmetic
open Logic FirstOrder
set_option autoImplicit false
universe u
local notation "σ" => Logic.Arithmetic.signature_m

namespace Fragment
open Logic.Arithmetic.Fragment
variable {M : Structure.{0,0,0,u} σ} {F : Class_m} {Δ : SortContext σ}

theorem robinson_m (h : Theory.Models M (theory_m F)) : Theory.Models M Logic.Arithmetic.Q.theory_m :=
  fun θ hθ => h θ (.number hθ)

theorem of_pa_m (h : Theory.Models M Logic.Arithmetic.PA.theory_m) : Theory.Models M (theory_m F) :=
  fun θ hθ => h θ (pa_extends_m F hθ)

theorem induct_m (h : Theory.Models M (theory_m F)) (φ : OpenFormula σ (.num :: Δ)) (hφ : F φ)
    (η : Env M [] Δ) (P : num_l M → Prop) (e : ∀ n, φ.satisfies (η.pushFree n) ↔ P n)
    (zero : P (zero_l M)) (succ : ∀ n, P n → P (succ_l n)) : ∀ n, P n := by
  have ind := (Automation.ModelClosure.forall_close_iff _).mp (h _ (.induction φ hφ)) η
  have all := (induction_sat_m φ η).mp ind ⟨(e _).mpr zero, fun n hn => (e _).mpr (succ n ((e n).mp hn))⟩
  exact fun n => (e n).mp (all n)

end Fragment

end YesMetaZFC.Model.Arithmetic
