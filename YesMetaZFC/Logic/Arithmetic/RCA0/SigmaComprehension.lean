import YesMetaZFC.Logic.Arithmetic.RCA0.Axioms

/-! # 在 RCA₀ 中加入所有 Σ⁰₁ 理解实例 -/
namespace YesMetaZFC.Logic.Arithmetic.RCA0.SigmaComp
open FirstOrder
set_option autoImplicit false
local_alias "τ" => Z2.signature_m
local_alias "N" => Z2.sort_m.num

inductive axiom_m : Sentence τ → Prop where
  | base {θ} : RCA0.theory_m θ → axiom_m θ
  | collect {Δ : SortContext τ} (φ : OpenFormula τ (N :: Δ)) : Sigma1_m φ →
      axiom_m (Metatheory.Formula.forall_close (Z2.comprehension_m φ))

noncomputable abbrev theory_m : Theory τ := axiom_m

theorem aca_derives_m {θ : Sentence τ} (h : theory_m θ) : Provable ACA0.theory_m θ := by
  cases h with
  | base h => exact aca_axiom_m h
  | collect φ h => exact Provable.theory_axiom (.comprehension φ h.arith)

end YesMetaZFC.Logic.Arithmetic.RCA0.SigmaComp
