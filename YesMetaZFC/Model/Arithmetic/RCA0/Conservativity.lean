import YesMetaZFC.Model.Arithmetic.RCA0.DeltaExpansion
import YesMetaZFC.Model.Arithmetic.Z2.Conservativity

/-! # RCA₀ 对 IΣ₁ 的一阶保守性 -/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.RCA0
open Logic.Arithmetic.PA.Translation renaming formula_m → image_m
set_option autoImplicit false
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local notation "IΣ" => Logic.Arithmetic.ISigma1.theory_m

noncomputable abbrev extend_m (T : Theory σ) : Theory τ := Z2.NumberExtension.extend_m theory_m T

private theorem expand_m (M : Structure.{0,0,0,0} σ) (h : Theory.Models M IΣ) :
    ∃ (C : (num_l M → Prop) → Prop) (hC : Nonempty {X // C X}), Theory.Models (Z2.set_structure_l M C hC) theory_m :=
  ⟨_, _, Delta.of_isigma_m h⟩

private theorem axiom_m {θ : Sentence σ} (h : IΣ θ) : Derives theory_m [] (image_m θ) :=
  Provable.theory_axiom (Logic.Arithmetic.ISigma1.rca_image_m h)

/-- 两侧加上任意纯数公理后，对同一开放算术公式仍有相同推导。 -/
theorem relative_conservative_m (T : Theory σ) {Δ : SortContext σ} {Γ : Context σ Δ} {φ : OpenFormula σ Δ} :
    Derives (extend_m T) (Γ.map image_m) (image_m φ) ↔ Derives (Theory.union IΣ T) Γ φ :=
  Z2.NumberExtension.relative_m axiom_m expand_m T

theorem conservative_m {Δ : SortContext σ} {Γ : Context σ Δ} {φ : OpenFormula σ Δ} :
    Derives theory_m (Γ.map image_m) (image_m φ) ↔ Derives IΣ Γ φ :=
  Z2.NumberExtension.conservative_m axiom_m expand_m

end YesMetaZFC.Model.Arithmetic.RCA0
