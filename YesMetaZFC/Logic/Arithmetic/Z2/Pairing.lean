import YesMetaZFC.Logic.Arithmetic.PA.Translation
import YesMetaZFC.Logic.Arithmetic.Pairing
import YesMetaZFC.Logic.FirstOrder.Template

/-! # 混合数集上下文中的平方分层配对图 -/
namespace YesMetaZFC.Logic.Arithmetic.Z2.Pairing
open FirstOrder
open Automation.RelationalTranslation (applyTemplate)
set_option autoImplicit false
local_alias "τ" => Z2.signature_m
local_alias "N" => Z2.sort_m.num
variable {Γ Δ : SortContext τ}

noncomputable def pair_body_m : OpenFormula τ [N, N, N] :=
  Logic.Arithmetic.PA.Translation.formula_m (Logic.Arithmetic.Pairing.graph_m
    (Γ := []) (Δ := [.num, .num, .num]) (.fvar .here)
    (.fvar (.there .here)) (.fvar (.there (.there .here))))

noncomputable def pair_m (x y z : Term τ Γ Δ N) : Formula τ Γ Δ :=
  applyTemplate pair_body_m (.cons x (.cons y (.cons z .nil)))

end YesMetaZFC.Logic.Arithmetic.Z2.Pairing
