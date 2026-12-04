import YesMetaZFC.Logic.Arithmetic.ISigma1.Axioms
import YesMetaZFC.Model.Arithmetic.ISigma1.Induction
import YesMetaZFC.Model.Arithmetic.Z2.Reduct

/-! # 弱归纳的模型解释与 RCA₀ 的数域约化 -/
namespace YesMetaZFC.Model.Arithmetic
open Logic FirstOrder
set_option autoImplicit false
universe u
local notation "σ" => Logic.Arithmetic.signature_m
local notation "τ" => Logic.Arithmetic.Z2.signature_m


namespace ISigma1
open Logic.Arithmetic.ISigma1

theorem reduct_m {L : Structure.{0,0,0,u} τ} (h : Theory.Models L Logic.Arithmetic.RCA0.ParamInd.theory_m) :
    Theory.Models (Z2.reduct_m L) theory_m := fun θ hθ => (Z2.sentence_sat_m θ).mp (h _ (induction_image_m hθ))

theorem delta_reduct_m {L : Structure.{0,0,0,u} τ} (h : Theory.Models L Logic.Arithmetic.RCA0.ParamInd.delta_theory_m) :
    Theory.Models (Z2.reduct_m L) delta_theory_m := fun θ ht => (Z2.sentence_sat_m θ).mp (h _ (delta_image_m ht))

theorem reduct_of_rca_m {L : Structure.{0,0,0,u} τ} (h : Theory.Models L Logic.Arithmetic.RCA0.theory_m) :
    Theory.Models (Z2.reduct_m L) theory_m := reduct_m (fun θ hθ => h θ (Logic.Arithmetic.RCA0.ParamInd.rca_extends_m hθ))

end ISigma1
end YesMetaZFC.Model.Arithmetic
