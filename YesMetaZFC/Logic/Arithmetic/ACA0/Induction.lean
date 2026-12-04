import YesMetaZFC.Logic.Arithmetic.ACA0.Axioms
import YesMetaZFC.Logic.Arithmetic.PA.Interpretation

/-! # ACA₀ 的算术归纳与 PA 推导嵌入 -/
namespace YesMetaZFC.Logic.Arithmetic.ACA0
open FirstOrder
set_option autoImplicit false
local notation "σ" => Arithmetic.signature_m
local notation "τ" => Z2.signature_m

theorem induction_derives_m {T : Theory τ} (hT : Theory.Extends T theory_m)
    {Δ : SortContext τ} {Γ : Context τ Δ} (φ : OpenFormula τ (.num :: Δ))
    (h : arith_m φ) : Derives T Γ (Z2.induction_m φ) :=
  Z2.induction_of_comprehension_m φ
    (Derives.of_provable (Metatheory.Derives.forall_close_open _
      (Derives.theory_axiom (hT (.comprehension φ h)))))
    (Provable.theory_axiom (hT .set_induction))

theorem image_arith_m {Γ Δ : SortContext σ} (φ : Formula σ Γ Δ) :
    arith_m (PA.Translation.formula_m φ) := by
  induction φ with
  | rel r _ => exact nomatch r
  | forallE s φ ih | existsE s φ ih => exact ih
  | _ => simp_all [PA.Translation.formula_m, arith_m, Formula.quantifier_sorts_m]

theorem axiom_derives_m {φ : Sentence σ} (h : PA.theory_m φ) :
    Provable theory_m (PA.Translation.formula_m φ) := by
  cases h with
  | robinson h =>
    cases h with
    | base k => rw [PA.Translation.number_image_m]; exact Provable.theory_axiom (.number k)
  | induction φ =>
    rw [PA.Translation.formula_close_m, PA.Translation.induction_image_m]
    exact Metatheory.Derives.forall_close_of_derives
      (induction_derives_m (fun h => h) _ (image_arith_m φ))

theorem of_pa_m {Δ : SortContext σ} {Γ : Context σ Δ} {φ : OpenFormula σ Δ}
    (h : Derives PA.theory_m Γ φ) :
    Derives theory_m (Γ.map PA.Translation.formula_m) (PA.Translation.formula_m φ) :=
  PA.Translation.derives_of_axioms_m axiom_derives_m h

end YesMetaZFC.Logic.Arithmetic.ACA0
