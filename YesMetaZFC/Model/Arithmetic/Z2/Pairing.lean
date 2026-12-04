import YesMetaZFC.Model.Arithmetic.Z2.Reduct
import YesMetaZFC.Model.Arithmetic.Pairing
import YesMetaZFC.Logic.Arithmetic.Z2.Pairing
import YesMetaZFC.Model.Interpretation.RelationalEnvironment

/-! # 混合参数配对公式在任意数域中的解释 -/
namespace YesMetaZFC.Model.Arithmetic.Z2.Pairing
open Logic FirstOrder Logic.Arithmetic.Z2.Pairing
open Automation.RelationalTranslation (templateEnv applyTemplate_satisfies)
set_option autoImplicit false
universe u
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
variable {L : Structure.{0,0,0,u} τ} {Γ Δ : SortContext τ}

theorem graph_m (η : Env L Γ Δ) (x y z : Term τ Γ Δ N) :
    (pair_m x y z).satisfies η ↔ Arithmetic.Pairing.graph_l (ℳ := reduct_m L) (x.eval η) (y.eval η) (z.eval η) := by
  rw [pair_m, applyTemplate_satisfies]
  let ν := templateEnv (M := L) (sorts := [N,N,N]) (.cons (x.eval η) (.cons (y.eval η) (.cons (z.eval η) .nil)))
  apply (formula_sat_m (ℳ := L) (Γ := []) (Δ := [.num,.num,.num]) ν
    (Logic.Arithmetic.Pairing.graph_m (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here))))).trans
  exact Arithmetic.Pairing.graph_sat_m _ _ _ _

end YesMetaZFC.Model.Arithmetic.Z2.Pairing
