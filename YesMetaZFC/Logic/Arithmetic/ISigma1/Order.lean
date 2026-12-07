import YesMetaZFC.Logic.Arithmetic.ISigma1.Axioms
import YesMetaZFC.Logic.Arithmetic.Order

/-! # 一阶有界量词在数排序嵌入下的像 -/
namespace YesMetaZFC.Logic.Arithmetic.ISigma1
open FirstOrder PA.Translation
set_option autoImplicit false
local_alias "σ" => Arithmetic.signature_m
local_alias "N" => Arithmetic.sort_m.num
local_alias "N₂" => Z2.sort_m.num
variable {Γ Δ : SortContext σ}

private theorem term_wk_m (t : Term σ Γ Δ N) : term_m (t.weakenFree N) = (term_m t).weakenFree N₂ := by
  change term_m (t.renameMapped _ _) = _
  rw [term_rename_m, renaming_id_m, renaming_weaken_m]
  rfl

theorem le_image_m (s t : Term σ Γ Δ N) : formula_m (Arithmetic.le_m s t) = Z2.le_m (term_m s) (term_m t) := by
  unfold Arithmetic.le_m Arithmetic.le_body_m Z2.le_m
  rw [formula_exists_m]
  change Formula.existsFreeTop («σ» := Z2.signature_m) (bound := context_m Γ) (free := context_m Δ) N₂
    (.equal (Z2.add_m (term_m (s.weakenFree N)) (.fvar .here)) (term_m (t.weakenFree N))) = _
  rw [term_wk_m, term_wk_m]

theorem lt_image_m (s t : Term σ Γ Δ N) : formula_m (Arithmetic.lt_m s t) = Z2.lt_m (term_m s) (term_m t) :=
  le_image_m (Arithmetic.succ_m s) t

noncomputable def all_lt_m (t : Term σ Γ Δ N) (φ : Formula σ (N :: Γ) Δ) : Formula σ Γ Δ :=
  .forallE N (.imp (Arithmetic.lt_m (.bvar .here) (t.weakenBound N)) φ)

noncomputable def ex_lt_m (t : Term σ Γ Δ N) (φ : Formula σ (N :: Γ) Δ) : Formula σ Γ Δ :=
  .existsE N (.conj (Arithmetic.lt_m (.bvar .here) (t.weakenBound N)) φ)

theorem all_image_m (t : Term σ Γ Δ N) (φ : Formula σ (N :: Γ) Δ) :
    formula_m (all_lt_m t φ) = RCA0.all_lt_m (term_m t) (formula_m φ) := by
  change Formula.forallE («σ» := Z2.signature_m) (bound := context_m Γ) (free := context_m Δ) N₂ (.imp (formula_m (Arithmetic.lt_m (.bvar .here) (t.weakenBound N))) (formula_m φ)) = _
  rw [lt_image_m, term_weaken_bound_m]
  rfl

theorem ex_image_m (t : Term σ Γ Δ N) (φ : Formula σ (N :: Γ) Δ) :
    formula_m (ex_lt_m t φ) = RCA0.ex_lt_m (term_m t) (formula_m φ) := by
  change Formula.existsE («σ» := Z2.signature_m) (bound := context_m Γ) (free := context_m Δ) N₂ (.conj (formula_m (Arithmetic.lt_m (.bvar .here) (t.weakenBound N))) (formula_m φ)) = _
  rw [lt_image_m, term_weaken_bound_m]
  rfl

theorem le_bounded_m (a b : Term σ Γ Δ N) : Bounded_m (Arithmetic.le_m a b) := by
  unfold Bounded_m; rw [le_image_m]; exact .le _ _

theorem lt_bounded_m (a b : Term σ Γ Δ N) : Bounded_m (Arithmetic.lt_m a b) := by
  unfold Bounded_m; rw [lt_image_m]; exact .lt _ _

theorem all_bounded_m (t : Term σ Γ Δ N) {φ : Formula σ (N :: Γ) Δ} (hp : Bounded_m φ) : Bounded_m (all_lt_m t φ) := by
  unfold Bounded_m; rw [all_image_m t φ]; exact .all _ hp

theorem ex_bounded_m (t : Term σ Γ Δ N) {φ : Formula σ (N :: Γ) Δ} (hp : Bounded_m φ) : Bounded_m (ex_lt_m t φ) := by
  unfold Bounded_m; rw [ex_image_m t φ]; exact .ex _ hp

end YesMetaZFC.Logic.Arithmetic.ISigma1
