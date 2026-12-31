import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Tracking

/-! # 一组间距超过 t 的下标，在 t 步中每个已读区间至多占一个 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

variable {f g : Plan} {E P : Bits} {n k i j m : Nat}

theoremₛ inject_count_l (g : Plan) (small : ∀ i, i < n → E i → g i < k)
    (inj : ∀ i j, i < n → j < n → E i → E j → g i = g j → i = j) : tally_l E n ≤ k := by
  let a i := if i < n ∧ E i then g i else k+i
  have apart : Function.Injective a := by
    intro i j e
    unfold a at e
    split at e <;> split at e
    · next u v => exact inj i j u.1 v.1 u.2 v.2 e
    · next u _ => have := small _ u.1 u.2; omega
    · next _ u => have := small _ u.1 u.2; omega
    omega
  obtain ⟨m,w⟩ := finite_bound_l a n
  rw [← selected_count_l apart E w]
  apply Arrival.End_l.bound_l
  rintro x ⟨i,l,v,rfl⟩
  rw [show a i = g i from ite_eq_left ⟨l,v⟩]
  exact small _ l v

theoremₛ tally_run_l (u : i ≤ j) (h : ∀ x, i ≤ x → x ≤ j → P x) :
    j+1 ≤ i+tally_l P (j+1) := by
  induction u with
  | refl =>
    have y := tally_lt_l (j := i+1) (h i (Nat.le_refl _) (Nat.le_refl _)) (Nat.lt_succ_self _)
    omega
  | @step j l ih =>
    have v := ih (fun x a b => h x a (Nat.le_succ_of_le b))
    have yes : P (j+1) := h _ (Nat.le_succ_of_le l) (Nat.le_refl _)
    rw [tally_l,ite_eq_left yes]
    omega

theoremₛ connected_l (a : P i) (u : i ≤ j)
    (same : tally_l (Tip_l P) j ≤ tally_l (Tip_l P) i) : P j := by
  induction u with
  | refl => exact a
  | @step j l ih =>
    have prev := ih (Nat.le_trans (tally_bound_l _ (Nat.le_succ _)) same)
    apply Classical.byContradiction
    intro no
    have t := tally_lt_l (P := Tip_l P) (j := j.succ) (i := j) ⟨prev,no⟩ (Nat.lt_succ_self _)
    have v := tally_bound_l (Tip_l P) l
    omega

theoremₛ tip_rank_lt_l (p : Pieces_l (Gone_l f n) k)
    (a : Gone_l f n i) : tally_l (Tip_l (Gone_l f n)) i < k := by
  obtain ⟨b,h⟩ := finite_bound_l f n
  obtain ⟨j,l,e⟩ := a
  have g : i < b := e ▸ h j l
  have no : ¬ Gone_l f n b := fun ⟨x,d,v⟩ => Nat.ne_of_lt (h x d) v
  exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge fun v =>
    no (connected_l ⟨j,l,e⟩ (Nat.le_of_lt g) v)) (p b)

/-- E 是输出时刻集合。每两个 E 位置的原下标相距至少 n。 -/
theoremₛ sparse_count_l (inj : Function.Injective f) (p : Pieces_l (Gone_l f n) k)
    (far : ∀ i j, i < n → j < n → E i → E j → f i < f j → f i+n ≤ f j) :
    tally_l E n ≤ k := by
  let P := Gone_l f n
  let g i := tally_l (Tip_l P) (f i)
  have apart (i j) (u : i < n) (v : j < n) (a : E i) (b : E j)
      (l : f i < f j) (e : g i = g j) : False := by
    have along x (s : f i ≤ x) (t : x ≤ f j) : P x :=
      connected_l (P := P) ⟨i,u,rfl⟩ s
        (Nat.le_trans (tally_bound_l _ t) (Nat.le_of_eq e.symm))
    have y := tally_run_l (Nat.le_of_lt l) along
    obtain ⟨m,w⟩ := finite_bound_l f n
    have cnt : tally_l P (f j+1) ≤ n := by
      have z := tally_bound_l P (Nat.le_of_lt_succ (Nat.succ_lt_succ (w j v)))
      rw [show tally_l P m = n from gone_count_l inj w] at z
      exact z
    have d := far _ _ u v a b l
    omega
  apply inject_count_l g (fun i u _ => tip_rank_lt_l p ⟨i,u,rfl⟩)
  intro i j u v a b e
  rcases Nat.lt_trichotomy (f i) (f j) with l|l|l
  · exact (apart i j u v a b l e).elim
  · exact inj l
  exact (apart j i v u b a l e.symm).elim

end YesMetaZFC.SetTheory.Supertasks.Velleman
