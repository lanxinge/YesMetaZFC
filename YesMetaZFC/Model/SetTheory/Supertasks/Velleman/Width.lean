import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Basic

/-! # 一个区间内部被切开多少次 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

defₛ Same_l (C : Clock) (t i j : Nat) :=
  (C.u i < t ↔ C.u j < t) ∧ (C.v i < t ↔ C.v j < t)

defₛ Edge_l (C : Clock) (t i : Nat) := ¬ Same_l C t i (i+1)
noncomputable def cuts_l (C : Clock) (t n : Nat) := tally_l (Edge_l C t) n
noncomputable def width_l (C : Clock) (t a b : Nat) :=
  cuts_l C t (b-1) - cuts_l C t a

defₛ Budget_l (C : Clock) (a b s t K : Nat) :=
  ∀ n, s ≤ n → n ≤ t → width_l C n a b ≤ K

defₛ Flat_l (C : Clock) (t a b : Nat) := ∀ i, a ≤ i → i < b → Same_l C t i a

variable {C : Clock} {a b m s t i j k K : Nat}

theoremₛ cuts_le_l (C : Clock) (t : Nat) (h : a ≤ b) : cuts_l C t a ≤ cuts_l C t b :=
  tally_bound_l _ h

theoremₛ width_mono_l (C : Clock) (t : Nat) {x y} (l : a ≤ x) (u : y ≤ b) :
    width_l C t x y ≤ width_l C t a b := by
  have h := cuts_le_l C t l
  have v := cuts_le_l C t (Nat.sub_le_sub_right u 1)
  unfold width_l
  omega

theoremₛ width_add_l (C : Clock) (t : Nat) (l : a ≤ m) (u : m ≤ b) :
    width_l C t a m + width_l C t m b ≤ width_l C t a b := by
  have h := width_mono_l C t (x := a) (Nat.le_refl _) u
  have v := width_mono_l C t (y := b) l (Nat.le_refl _)
  have z := cuts_le_l C t (Nat.sub_le m 1)
  unfold width_l at *
  omega

theoremₛ width_split_l (h : 0 < width_l C t a b) :
    ∃ m, a < m ∧ m < b ∧ width_l C t a m + width_l C t m b < width_l C t a b := by
  unfold width_l cuts_l at *
  have u : tally_l (Edge_l C t) a < tally_l (Edge_l C t) (b-1) := by omega
  obtain ⟨j,l,v,e⟩ := rank_l _ u
  have g : a ≤ j := Nat.le_of_not_gt fun q => Nat.ne_of_lt (tally_lt_l v q) e
  refine ⟨j+1,by omega,by omega,?_⟩
  rw [Nat.add_sub_cancel,tally_l.eq_2 (Edge_l C t) j,ite_eq_left v]
  omega

theoremₛ flat_l (h : width_l C t a b = 0) : Flat_l C t a b := by
  intro i l v
  unfold width_l cuts_l at h
  induction l with
  | refl => exact ⟨Iff.rfl,Iff.rfl⟩
  | @step j u ih =>
    have w : Same_l C t j (j+1) := by
      apply Classical.byContradiction
      intro bad
      have e := tally_lt_l (P := Edge_l C t) (i := j) (j := b-1) bad (by omega)
      have r := tally_bound_l (Edge_l C t) u
      omega
    have p := ih (by omega)
    exact ⟨w.1.symm.trans p.1,w.2.symm.trans p.2⟩

theoremₛ Budget_l.restrict_l (u : Budget_l C a b s t K) {x y}
    (l : a ≤ x) (v : y ≤ b) (p : s ≤ i) (q : j ≤ t) : Budget_l C x y i j K :=
  fun n r z => Nat.le_trans (width_mono_l C _ l v) (u n (Nat.le_trans p r) (Nat.le_trans z q))

theoremₛ Budget_l.save_l (u : Budget_l C a b s t (K+1)) (l : a ≤ m) (v : m ≤ b)
    (p : s ≤ i) (q : j ≤ t) (busy : ∀ n, i ≤ n → n ≤ j → 0 < width_l C n a m) :
    Budget_l C m b i j K := by
  intro n r z
  have h := width_add_l C n l v
  have t := busy n r z
  have w := u n (Nat.le_trans p r) (Nat.le_trans z q)
  omega

end YesMetaZFC.SetTheory.Supertasks.Velleman
