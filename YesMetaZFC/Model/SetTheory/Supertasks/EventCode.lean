import YesMetaZFC.Model.SetTheory.Supertasks.SingleUrn

/-! # 用两次换球之间的等待长度记录任意自然数列 -/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Classical

defₛ Events_l (c : Nat → Prop) (a : Nat → Nat) (k : Nat) : Prop :=
  ∀ i, i < k → c (a i) ∧ tally_l c (a i) = i

def gaps_l (a : Nat → Nat) (i : Nat) : Nat := a (i+1) - a i - 1

def times_l (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => times_l p n + 1 + p n

defₛ signals_l (p : Nat → Nat) (n : Nat) : Prop := ∃ i, times_l p i = n

variable {c d : Nat → Prop} {a b : Nat → Nat} {n k : Nat}

theoremₛ tally_agree_l (e : ∀ i, i < n → (c i ↔ d i)) : tally_l c n = tally_l d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally_l,tally_l,ih (fun i l => e i (Nat.lt_succ_of_lt l))]
    by_cases h : c n
    · rw [ite_eq_left h,ite_eq_left ((e _ (Nat.lt_succ_self n)).mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun t => h ((e _ (Nat.lt_succ_self n)).mpr t))]

theoremₛ Events_l.equal_l (x : Events_l c a k) (y : Events_l c b k) :
    ∀ i, i < k → a i = b i :=
  fun i h => same_rank_l (x i h).1 (y _ h).1 ((x _ h).2.trans (y _ h).2.symm)

theoremₛ Events_l.increasing_l (x : Events_l c a k) {i j} (l : i < j) (s : j < k) :
    a i < a j := by
  apply Nat.lt_of_not_ge
  intro rev
  have t := tally_bound_l c rev
  rw [(x _ s).2,(x _ (Nat.lt_trans l s)).2] at t
  exact Nat.not_le_of_lt l t

theoremₛ Infinitely_l.enumerate_l (h : Infinitely_l c) : ∃ a, ∀ n, Events_l c a n := by
  obtain ⟨a,p⟩ := Classical.axiomOfChoice (cofinal_rank_l h)
  exact ⟨a,fun _ i _ => p i⟩

theoremₛ times_strict_l (p : Nat → Nat) {i j} (l : i < j) : times_l p i < times_l p j := by
  induction j with
  | zero => exact (Nat.not_lt_zero _ l).elim
  | succ j ih =>
    have lt : times_l p j < times_l p (j+1) := by rw [times_l]; omega
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | a
    · exact lt
    · exact Nat.lt_trans (ih a) lt

theoremₛ signals_many_l (p : Nat → Nat) : Infinitely_l (signals_l p) := by
  intro n
  refine ⟨times_l p n,?_,n,rfl⟩
  induction n with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [times_l]; omega

theoremₛ times_gaps_l (p : Nat → Nat) : gaps_l (times_l p) = p := by
  funext i
  simp only [gaps_l,times_l]
  omega

private theorem skipped_l (c : Nat → Prop) {i j} (l : i ≤ j)
    (miss : ∀ k, i ≤ k → k < j → ¬ c k) : tally_l c j = tally_l c i := by
  induction l with
  | refl => rfl
  | @step m a ih =>
    rw [tally_l,ite_eq_right (miss m a (Nat.lt_succ_self m)),Nat.add_zero]
    exact ih (fun k ik km => miss k ik (Nat.lt_succ_of_lt km))

theoremₛ signals_events_l (p : Nat → Nat) (k : Nat) : Events_l (signals_l p) (times_l p) k := by
  have rank i : tally_l (signals_l p) (times_l p i) = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [skipped_l _ (times_strict_l p (Nat.lt_succ_self i)),tally_l,
        ite_eq_left (show signals_l p (times_l p i) from ⟨i,rfl⟩),ih]
      rintro x a b ⟨j,rfl⟩
      by_cases l : i < j
      · rcases Nat.eq_or_lt_of_le l with eq | t
        · exact Nat.ne_of_lt b (congrArg (times_l p) eq.symm)
        · exact Nat.not_lt_of_ge (Nat.le_of_lt (times_strict_l p t)) b
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt l) with rfl | t
        · exact Nat.not_succ_le_self _ a
        · exact Nat.not_le_of_lt (Nat.lt_succ_of_lt (times_strict_l p t)) a
  exact fun i _ => ⟨⟨i,rfl⟩,rank i⟩

end YesMetaZFC.SetTheory.Supertasks.Urn
