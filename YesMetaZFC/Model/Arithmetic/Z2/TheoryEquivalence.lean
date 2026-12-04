import YesMetaZFC.Model.Arithmetic.Z2.Completeness
import YesMetaZFC.Model.Henkin.OpenCompleteness

/-! # 同模型的双排序理论具有相同的开放推导 -/
namespace YesMetaZFC.Model.Arithmetic.Z2
open Logic FirstOrder
set_option autoImplicit false
local notation "τ" => Logic.Arithmetic.Z2.signature_m

theorem derives_iff_models_m {U V : Theory τ} (eq : ∀ L : Structure.{0,0,0,0} τ, Theory.Models L U ↔ Theory.Models L V)
    {Δ : SortContext τ} {Γ : Context τ Δ} {φ : OpenFormula τ Δ} : Derives U Γ φ ↔ Derives V Γ φ := by
  have transfer {S T : Theory τ} (inc : ∀ L : Structure.{0,0,0,0} τ, Theory.Models L T → Theory.Models L S)
      (h : Derives S Γ φ) : Derives T Γ φ := by
    let ψ := Context.discharge Γ φ
    have hp : Derives S [] ψ := h
    change Derives T [] ψ
    apply Automation.SemanticTransfer.derives_open_m (Automation.SyntaxNatCoding.schedule Completeness.coding_m)
    intro L ht η
    exact hp.sound (inc L ht) η (by intro χ hc; cases hc)
  exact ⟨transfer (fun L => (eq L).mpr), transfer (fun L => (eq L).mp)⟩

end YesMetaZFC.Model.Arithmetic.Z2
