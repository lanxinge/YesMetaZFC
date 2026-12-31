import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Changes

/-! # 从明显变化提取完整读过而另一份未动的子区间 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

def scale_l (e : Rat) : Nat → Rat
  | 0 => e
  | k+1 => scale_l e k/2

variable {C : Clock} {U : Path} {s t a b i j k : Nat} {e : Rat}

theoremₛ scale_pos_l (p : 0 < e) (k : Nat) : 0 < scale_l e k := by
  induction k with
  | zero => exact p
  | succ k ih => rw [scale_l]; grind

theoremₛ scale_le_l (p : 0 < e) (k : Nat) : scale_l e k ≤ e := by
  induction k with
  | zero => rw [scale_l]; exact Rat.le_refl
  | succ k ih => rw [scale_l]; grind

theoremₛ scale_halves_l (e : Rat) (k : Nat) : scale_l (e/2) k = scale_l e (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [scale_l,ih,scale_l.eq_2 e (k+1)]

theoremₛ scale_anti_l (p : 0 < e) (l : i ≤ j) : scale_l e j ≤ scale_l e i := by
  induction l with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    have := scale_pos_l p k
    rw [scale_l]
    grind

defₛ Witness_l (C : Clock) (U : Path) (s t a b : Nat) (e : Rat) :=
  ∃ x y, a ≤ x ∧ x < y ∧ y ≤ b ∧ Alone_l C x y s t ∧ ¬ Near_l e (U y-U x)

theoremₛ boundary_l (l : a ≤ b) (q : s ≤ t)
    (p : 0 < e) (no : ¬ Near_l e (segment_l C U a b t - segment_l C U a b s))
    (hs : width_l C s a b = 0) (ht : width_l C t a b = 0) :
    Witness_l C U s t a b e := by
  rcases flat_change_l (flat_l hs) (flat_l ht) q l U with z|r
  · rw [z] at no
    unfold Near_l at *
    grind
  have lt : a < b := Nat.lt_of_le_of_ne l (by
    rintro rfl
    unfold Near_l segment_l at no
    grind)
  refine ⟨a,b,Nat.le_refl _,lt,Nat.le_refl _,r,fun h => no ?_⟩
  rcases r.effect_l U l q with z|z
  · rwa [z]
  rw [z]
  exact h.neg_l

theoremₛ split_l (C : Clock) (s t a b k : Nat)
    (big : 0 < width_l C s a b + width_l C t a b)
    (lim : width_l C s a b + width_l C t a b ≤ k+1) :
    ∃ m, a < m ∧ m < b ∧
      width_l C s a m + width_l C t a m ≤ k ∧
      width_l C s m b + width_l C t m b ≤ k := by
  by_cases p : 0 < width_l C s a b
  · obtain ⟨m,u,v,l⟩ := width_split_l p
    have g := width_add_l C t (Nat.le_of_lt u) (Nat.le_of_lt v)
    exact ⟨m,u,v,by omega,by omega⟩
  obtain ⟨m,u,v,l⟩ := width_split_l (show 0 < width_l C t a b by omega)
  have g := width_add_l C s (Nat.le_of_lt u) (Nat.le_of_lt v)
  exact ⟨m,u,v,by omega,by omega⟩

theoremₛ extract_l (l : a ≤ b) (q : s ≤ t)
    (p : 0 < e) (no : ¬ Near_l e (segment_l C U a b t - segment_l C U a b s))
    (lim : width_l C s a b + width_l C t a b ≤ k) :
    Witness_l C U s t a b (scale_l e k) := by
  induction k generalizing a b e with
  | zero => exact boundary_l l q p no (by omega) (by omega)
  | succ k ih =>
    by_cases any : 0 < width_l C s a b + width_l C t a b
    · obtain ⟨m,u,v,x,y⟩ := split_l _ _ _ _ _ k any lim
      have pos : 0 < e/2 := by grind
      by_cases left : Near_l (e/2) (segment_l C U a m t - segment_l C U a m s)
      · have right : ¬ Near_l (e/2) (segment_l C U m b t - segment_l C U m b s) := by
          intro r
          apply no
          rw [plus_l _ _ a b m t,plus_l _ _ a b m s]
          unfold Near_l at *
          grind
        obtain ⟨i,j,z,r,w,h,o⟩ := ih (Nat.le_of_lt v) pos right y
        rw [scale_halves_l] at o
        exact ⟨i,j,Nat.le_trans (Nat.le_of_lt u) z,r,w,h,o⟩
      obtain ⟨i,j,z,r,w,h,o⟩ := ih (Nat.le_of_lt u) pos left x
      rw [scale_halves_l] at o
      exact ⟨i,j,z,r,Nat.le_trans w (Nat.le_of_lt v),h,o⟩
    exact boundary_l l q (scale_pos_l p _) (fun h => no (h.weaken_l (scale_le_l p _)))
      (by omega) (by omega)

end YesMetaZFC.SetTheory.Supertasks.Velleman
