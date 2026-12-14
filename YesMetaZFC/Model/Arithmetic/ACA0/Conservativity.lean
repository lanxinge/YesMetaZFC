import YesMetaZFC.Model.Arithmetic.ACA0.Expansion
import YesMetaZFC.Model.Arithmetic.Z2.Conservativity

/-! # ACA₀ 对 PA 的一阶保守性

可定义集扩张保留每条一阶算术句的真值。因此给两侧添加同一批算术公理后，
仍然具有相同的一阶结论。先解除有限局部假设，再全称闭合自由变元，
只对原算术语言使用 Henkin 完备性。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0
open Logic FirstOrder Logic.Arithmetic.ACA0
open Logic.Arithmetic.PA.Translation renaming formula_m → image_m
set_option autoImplicit false
local notation "σ" => Logic.Arithmetic.signature_m
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "PA" => Logic.Arithmetic.PA.theory_m

/-- 在 ACA₀ 上加入附加算术理论的逐句像。 -/
noncomputable abbrev extend_m (T : Theory σ) : Theory τ := Z2.NumberExtension.extend_m theory_m T

private theoremₛ expand_m (M : Structure.{0,0,0,0} σ) (h : Theory.Models M PA) :
    ∃ (C : (num_l M → Prop) → Prop) (hC : Nonempty {X // C X}), Theory.Models (Z2.set_structure_l M C hC) theory_m :=
  ⟨Def_d M, (expansion_l M).nonempty .set, models_m h⟩

theoremₛ relative_conservative_m (T : Theory σ) {Δ : SortContext σ} {Γ : Context σ Δ}
    {φ : OpenFormula σ Δ} :
    Derives (extend_m T) (Γ.map image_m) (image_m φ) ↔ Derives (Theory.union PA T) Γ φ :=
  Z2.NumberExtension.relative_m axiom_derives_m expand_m T

/-- 任意有限局部假设及自由数变量下，ACA₀ 与 PA 的一阶可推导性相同。 -/
theoremₛ conservative_m {Δ : SortContext σ} {Γ : Context σ Δ} {φ : OpenFormula σ Δ} :
    Derives theory_m (Γ.map image_m) (image_m φ) ↔ Derives PA Γ φ :=
  Z2.NumberExtension.conservative_m axiom_derives_m expand_m

end YesMetaZFC.Model.Arithmetic.ACA0
