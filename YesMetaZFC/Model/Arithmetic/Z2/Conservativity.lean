import YesMetaZFC.Model.Arithmetic.Z2.SetDomain
import YesMetaZFC.Model.Arithmetic.Completeness

/-! # 同数域扩张给出的相对一阶保守性

添加同一批纯数公理后模型扩张仍保真。先解除有限假设、闭合自由变量，
再对原数语言应用强完备性，就得到开放公式的结论。
-/
namespace YesMetaZFC.Model.Arithmetic.Z2.NumberExtension
open Logic FirstOrder
open Logic.Arithmetic.PA.Translation renaming formula_m → image_m
set_option autoImplicit false
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "τ" => Logic.Arithmetic.Z2.signature_m

noncomputable def extend_m (V : Theory τ) (T : Theory σ) : Theory τ :=
  Theory.union V (fun ψ => ∃ φ, T φ ∧ image_m φ = ψ)

variable {U : Theory σ} {V : Theory τ}
  (ax : ∀ {θ : Sentence σ}, U θ → Derives V [] (image_m θ))
  (expand : ∀ M : Structure.{0,0,0,0} σ, Theory.Models M U →
    ∃ (C : (Arithmetic.num_l M → Prop) → Prop) (hC : Nonempty {X // C X}), Theory.Models (set_structure_l M C hC) V)

include ax expand

theoremₛ relative_m (T : Theory σ) {Δ : SortContext σ} {Γ : Context σ Δ} {φ : OpenFormula σ Δ} :
    Derives (extend_m V T) (Γ.map image_m) (image_m φ) ↔ Derives (Theory.union U T) Γ φ := by
  constructor
  · intro h
    let ψ := Context.discharge Γ φ
    have hp : Derives (extend_m V T) [] (image_m ψ) := by
      change Provable (extend_m V T) (image_m (Context.discharge Γ φ))
      rw [Logic.Arithmetic.PA.Translation.formula_discharge_m]
      exact h
    have hc : Derives (extend_m V T) [] (image_m (Metatheory.Formula.forall_close ψ)) := by
      rw [Logic.Arithmetic.PA.Translation.formula_close_m]
      exact Metatheory.Derives.forall_close_of_derives hp
    have hd : Derives (Theory.union U T) [] (Metatheory.Formula.forall_close ψ) := by
      apply FirstOrder.Completeness.strong_completeness (Automation.SyntaxNatCoding.schedule Arithmetic.Completeness.coding_m)
      intro M hM
      obtain_dep ⟨C, hC, base⟩ := expand M (fun θ hθ => hM θ (Or.inl hθ))
      have hv : Theory.Models (set_structure_l M C hC) (extend_m V T) := by
        rintro χ (hχ | ⟨θ, hθ, rfl⟩)
        · balance [base]
        · exact (set_image_true_m M θ).mpr (hM θ (Or.inr hθ))
      exact (set_image_true_m M _).mp (hc.sound hv Env.empty (by intro χ hχ; cases hχ))
    exact Metatheory.Derives.forall_close_open ψ hd
  · apply Logic.Arithmetic.PA.Translation.derives_of_axioms_m
    rintro θ (hθ | hθ)
    · exact (ax hθ).theory_union_left
    · exact Provable.theory_axiom (Or.inr ⟨θ, hθ, rfl⟩)

theoremₛ conservative_m {Δ : SortContext σ} {Γ : Context σ Δ} {φ : OpenFormula σ Δ} :
    Derives V (Γ.map image_m) (image_m φ) ↔ Derives U Γ φ := by
  refine ⟨fun h => ?_, Logic.Arithmetic.PA.Translation.derives_of_axioms_m ax⟩
  have hp := (relative_m ax expand Theory.empty).mp (Derives.theory_union_left h)
  exact hp.theory_weaken (fun hθ => hθ.elim id False.elim)

end YesMetaZFC.Model.Arithmetic.Z2.NumberExtension
