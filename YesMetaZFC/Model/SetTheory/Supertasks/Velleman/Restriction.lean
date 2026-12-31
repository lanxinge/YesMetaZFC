import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.ThreeValues

/-! # 用后段在忙窗内的稳定性控制前段 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

variable {C : Clock} {U : Path} {x y a m b s t i j n : Nat} {e : Rat}

theoremₛ single_l (h : Osc_l (segment_l C U a b) s t e) (p : 0 < e)
    (l : a ≤ m) (r : m ≤ b) (u : s ≤ i) (v : i < t) :
    Near_l e (segment_l C U a m (i+1) - segment_l C U a m i) := by
  by_cases y : ∃ j, a ≤ j ∧ j < m ∧ Event_l C i j
  · obtain ⟨j,_,q,event⟩ := y
    have tail : Still_l C m b i (i+1) := by
      intro n w z k y _ q'
      rw [show n = i by omega] at q'
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le q y) (event.unique_l q')
    have step := h i (i+1) u (Nat.le_succ _) v
    have same := tail.constant_l r (Nat.le_succ _) U
    rw [plus_l _ _ a b m (i+1),plus_l _ _ a b m i,same] at step
    unfold Near_l at *
    grind
  have fixed : Still_l C a m i (i+1) := by
    intro n r t j j1 j2 val
    exact y ⟨j,j1,j2,by rwa [show n = i by omega] at val⟩
  rw [fixed.constant_l l (Nat.le_succ _) U]
  unfold Near_l
  grind

theoremₛ restrict_l (h : Osc_l (segment_l C U a b) s t e) (p : 0 < e)
    (l : a ≤ m) (r : m ≤ b)
    (tail : ∀ i j, s ≤ i → i ≤ j → j ≤ t →
      (∀ n, i ≤ n → n ≤ j → 0 < width_l C n a m) →
      Near_l e (segment_l C U m b j - segment_l C U m b i)) :
    Osc_l (segment_l C U a m) s t (24*e) := by
  let F n := width_l C n a m = 0
  have step i (v : s ≤ i) (w : i < t) :
      Near_l (2*e) (segment_l C U a m (i+1) - segment_l C U a m i) :=
    (single_l h p l r v w).weaken_l (by grind)
  have busy i j (u : s ≤ i) (v : i ≤ j) (w : j ≤ t)
      (y : ∀ n, i ≤ n → n ≤ j → ¬ F n) :
      Near_l (2*e) (segment_l C U a m j - segment_l C U a m i) := by
    have q := h i j u v w
    have d := tail i j u v w (fun n a b => Nat.zero_lt_of_ne_zero (y n a b))
    rw [plus_l _ _ a b m j,plus_l _ _ a b m i] at q
    unfold Near_l at *
    grind
  have br := bridge_l step busy (by grind : 0 < 2*e)
  have v := br.osc_l (z := U m-U a) (by grind)
    (fun _ _ _ zero => flat_values_l (flat_l zero) U l)
  exact v.weaken_l (by grind)

theoremₛ no_sweep_l (h : ∀ m, a ≤ m → m ≤ b → Osc_l (segment_l C U a m) s t e)
    (l : a ≤ x) (r : y ≤ b) (g : x ≤ y) (v : s ≤ t) (sing : Alone_l C x y s t) :
    Near_l (2*e) (U y-U x) := by
  have left := h x l (by omega) s t (Nat.le_refl _) v (Nat.le_refl _)
  have right := h y (by omega) r s t (Nat.le_refl _) v (Nat.le_refl _)
  rw [plus_l _ _ a y x t,plus_l _ _ a y x s] at right
  have d := sing.effect_l U g v
  unfold Near_l at *
  grind

end YesMetaZFC.SetTheory.Supertasks.Velleman
