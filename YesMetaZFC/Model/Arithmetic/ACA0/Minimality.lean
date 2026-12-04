import YesMetaZFC.Model.Arithmetic.ACA0.Expansion
import YesMetaZFC.Model.Arithmetic.Z2.NumberParameters

/-! # 可定义集扩张的最小性

理解所有纯数公式恰好要求集域表示数域的每个带参数可定义子集。
在外延结构中同一子集只有一个表示；整个论证都在命题中取见证。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0
open Logic FirstOrder Logic.Arithmetic.ACA0
open Logic.Arithmetic.PA.Translation (context_m)
open Logic.Arithmetic.PA.Translation renaming formula_m → image_m
set_option autoImplicit false
universe u
local notation "σ" => Logic.Arithmetic.signature_m
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.sort_m.num
variable {𝒩 : Structure.{0,0,0,u} τ}

theorem definable_iff_m :
    (∀ (P : SortContext σ) (φ : OpenFormula σ (N :: P)),
      (Metatheory.Formula.forall_close (Logic.Arithmetic.Z2.comprehension_m (image_m φ))).TrueIn 𝒩) ↔
    ∀ X : Z2.num_l 𝒩 → Prop, Def_d (Z2.reduct_m 𝒩) X →
      ∃ Y : Z2.set_l 𝒩, ∀ n, Z2.mem_l n Y ↔ X n := by
  constructor
  · rintro h X ⟨P, φ, η, hφ⟩
    obtain ⟨ν, rfl⟩ := Z2.lift_env_m η
    have hc := (Automation.ModelClosure.forall_close_iff _).mp (h P φ) ν
    obtain ⟨Y, hY⟩ := (Z2.comprehension_sat_m (image_m φ) ν).mp hc
    exact ⟨Y, fun n => (hY n).trans ((Z2.image_section_m φ ν n).trans (hφ n).symm)⟩
  · intro h P φ
    apply (Automation.ModelClosure.forall_close_iff _).mpr
    intro ν
    apply (Z2.comprehension_sat_m (image_m φ) ν).mpr
    let η := Z2.environment_m (Γ := []) (Δ := P) ν
    obtain ⟨Y, hY⟩ := h (fun n => φ.satisfies (η.pushFree n)) ⟨P, φ, η, fun _ => Iff.rfl⟩
    exact ⟨Y, fun n => (hY n).trans (Z2.image_section_m φ ν n).symm⟩

/-- 任意 ACA₀ 集域都唯一表示可定义集扩张中的每个集合。 -/
theorem least_m (h : Theory.Models 𝒩 theory_m) (X : Z2.set_l (expansion_l (Z2.reduct_m 𝒩))) :
    ∃ Y : Z2.set_l 𝒩, (∀ n, Z2.mem_l n Y ↔ X.val n) ∧
      ∀ Z : Z2.set_l 𝒩, (∀ n, Z2.mem_l n Z ↔ X.val n) → Z = Y := by
  obtain ⟨Y, hY⟩ := definable_iff_m.mp
    (fun _ φ => h _ (.comprehension (image_m φ) (image_arith_m φ))) X.val X.property
  exact ⟨Y, hY, fun Z hZ => h _ .extensionality Z Y (fun n => (hZ n).trans (hY n).symm)⟩

end YesMetaZFC.Model.Arithmetic.ACA0
