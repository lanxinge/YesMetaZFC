import YesMetaZFC.Model.SetTheory.Supertasks.GammaSimultaneous

/-! # 在可数多个方向上同时排除下密度零

R_j 为二进制参照列。编号 j 不在允许集 B 时，按可改集合 E 中的秩，在每个 p·2^j·(2k+1)
位置都检查原见证对 R_j 的前缀一致率，过低才改成 R_j 当前值。
判定只用原序列，所有检查互不依赖。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma.Trace
open Urn Masks Energy Classical

defₛ Slot_l (p j n : Nat) := ∃ k, n = p*row_l j k
defₛ Trigger_l (E X B : Bits) (p j n : Nat) :=
  ¬ B j ∧ E n ∧ Slot_l p j (tally_l E n) ∧ p*agree_l X (positive_l j) n ≤ 2*n

defₛ edit_l (E X B : Bits) (p : Nat) : Bits := fun n =>
  if ∃ j, Trigger_l E X B p j n then ∃ j, Trigger_l E X B p j n ∧ positive_l j n else X n

defₛ Marks_l (E X B : Bits) (p n : Nat) := ∃ j, Trigger_l E X B p j n
defₛ Multiple_l (p n : Nat) := ∃ k, 0 < k ∧ n = p*k

variable {p j k n : Nat} {E X B : Bits}

theoremₛ multiples_l (pos : 0 < p) (n : Nat) : p*tally_l (Multiple_l p) n ≤ n := by
  have h m : p*tally_l (Multiple_l p) m < m ∨ m = 0 := by
    induction m with
    | zero => exact Or.inr rfl
    | succ m ih =>
      left
      rw [tally_l,Nat.mul_add]
      split
      · next t =>
        obtain ⟨a,l,e⟩ := t
        have v : 0 < m := e.symm ▸ Nat.mul_pos pos l
        have small : p*tally_l (Multiple_l p) m < p*a := by omega
        have le := Nat.mul_le_mul_left p (Nat.lt_of_mul_lt_mul_left small)
        rw [Nat.mul_succ] at le
        rw [Nat.mul_one]
        omega
      · rw [Nat.mul_zero,Nat.add_zero]
        rcases ih with l|e
        · omega
        · subst m; simp [tally_l]
  cases n with
  | zero => simp [tally_l]
  | succ n => have := h (n+1); omega

defₛ modify_l (X B : Bits) (p : Nat) := edit_l (fun _ => True) X B p

defₛ ranked_l (E P : Bits) : Bits := fun i => E i ∧ P (tally_l E i)

theoremₛ ranked_count_l (E P : Bits) (n : Nat) :
    tally_l (ranked_l E P) n = tally_l P (tally_l E n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally_l,ih,tally_l.eq_2 E n]
    by_cases h : E n
    · simp only [ranked_l,h,true_and,ite_true,tally_l]
    · simp [ranked_l,h]

theoremₛ ranked_multiple_l (E : Bits) (pos : 0 < p) (n : Nat) :
    p*tally_l (ranked_l E (Multiple_l p)) n ≤ tally_l E n := by
  rw [ranked_count_l]
  exact multiples_l pos _

theoremₛ rank_marks_l (E X B : Bits) (pos : 0 < p) (n : Nat) :
    p*tally_l (Marks_l E X B p) n ≤ tally_l E n := by
  apply Nat.le_trans _ (ranked_multiple_l E pos n)
  apply Nat.mul_le_mul_left
  apply tally_mono_l
  rintro a _ ⟨i,_,v,⟨b,e⟩,_⟩
  exact ⟨v,_,Nat.zero_lt_of_lt (row_large_l i b),e⟩

theoremₛ rank_le_l (E : Bits) (n : Nat) : tally_l E n ≤ n := by
  have := tally_compl_l E n
  omega

theoremₛ marks_l (E X B : Bits) (pos : 0 < p) (n : Nat) :
    p*tally_l (Marks_l E X B p) n ≤ n :=
  Nat.le_trans (rank_marks_l E X B pos n) (rank_le_l _ _)

theoremₛ intact_l (h : ¬ Marks_l E X B p n) : edit_l E X B p n ↔ X n := by
  unfold Marks_l at h
  simp [edit_l,h]

theoremₛ count_before_l (E X B Y : Bits) (p n : Nat) :
    agree_l X Y n ≤ agree_l (edit_l E X B p) Y n + tally_l (Marks_l E X B p) n := by
  apply tally_cover_l
  intro i a
  by_cases h : Marks_l E X B p i
  · exact Or.inr h
  · exact Or.inl ((intact_l h).trans a)

theoremₛ count_after_l (E X B Y : Bits) (p n : Nat) :
    agree_l (edit_l E X B p) Y n ≤ agree_l X Y n + tally_l (Marks_l E X B p) n := by
  apply tally_cover_l
  intro i a
  by_cases h : Marks_l E X B p i
  · exact Or.inr h
  · exact Or.inl ((intact_l h).symm.trans a)

theoremₛ changed_l (pos : 0 < p) (t : Trigger_l E X B p j n) :
    edit_l E X B p n ↔ positive_l j n := by
  rw [edit_l,ite_eq_left (show ∃ i, Trigger_l E X B p i n from ⟨j,t⟩)]
  refine ⟨?_,fun v => ⟨_,t,v⟩⟩
  rintro ⟨i,⟨_,_,⟨a,h⟩,_⟩,v⟩
  obtain ⟨b,e⟩ := t.2.2.1
  obtain ⟨rfl,_⟩ := row_unique_l (Nat.mul_left_cancel pos (h.symm.trans e))
  exact v

defₛ Edits_l (E X Z : Bits) := ∀ n, ¬ E n → (Z n ↔ X n)
defₛ fixed_l (E X : Bits) (j : Nat) : Bits := fun n => ¬ E n ∧ (X n ↔ positive_l j n)
defₛ Locked_l (E X : Bits) (j : Nat) :=
  ∀ r : Nat, Often_l (fun n => r*(tally_l (fixed_l E X j) n + tally_l E n) ≤ n)
defₛ Possible_l (E X : Bits) (j : Nat) :=
  ∀ r : Nat, Often_l (fun n => r*tally_l (fixed_l E X j) n ≤ n)

theoremₛ edits_l (E X B : Bits) (p : Nat) : Edits_l E X (edit_l E X B p) :=
  fun _ no => intact_l (fun ⟨_,a⟩ => no a.2.1)

theoremₛ Edits_l.fixed_count_l {Z : Bits} (h : Edits_l E X Z) (j n : Nat) :
    tally_l (fixed_l E X j) n ≤ agree_l Z (positive_l j) n :=
  tally_mono_l (fun i _ b => (h i b.1).trans b.2)

theoremₛ Edits_l.bounds_l {Z : Bits} (h : Edits_l E X Z) (j : Nat) :
    (Locked_l E X j → Zero_l Z (positive_l j)) ∧
      (Zero_l Z (positive_l j) → Possible_l E X j) := by
  constructor
  · intro u r b
    obtain ⟨n,l,g⟩ := u r b
    refine ⟨n,l,Nat.le_trans (Nat.mul_le_mul_left _ (tally_cover_l ?_ n)) g⟩
    intro i a
    by_cases e : E i
    · exact Or.inr e
    exact Or.inl ⟨e,(h i e).symm.trans a⟩
  · intro u r b
    obtain ⟨n,l,g⟩ := u r b
    exact ⟨n,l,Nat.le_trans (Nat.mul_le_mul_left _ (h.fixed_count_l _ _)) g⟩

theoremₛ after_slot_l (X : Bits) (pos : 0 < p) (no : ¬ B j)
    (l : p*row_l j k < tally_l E n) :
    k < agree_l (edit_l E X B p) (positive_l j) n := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    obtain ⟨m,r,q,s⟩ := rank_l _ l
    by_cases test : p*agree_l X (positive_l j) m ≤ 2*m
    · have yes := changed_l pos (j := j) (E := E) (X := X) (B := B) ⟨no,q,⟨k,s⟩,test⟩
      have prev : k ≤ agree_l (edit_l E X B p) (positive_l j) m := by
        cases k with
        | zero => exact Nat.zero_le _
        | succ k =>
          have small : row_l j k < row_l j (k+1) :=
            Nat.mul_lt_mul_of_pos_left (by omega : 2*k+1 < 2*(k+1)+1) (Nat.two_pow_pos _)
          exact ih k (Nat.lt_succ_self _) (n := m) (s.symm ▸ Nat.mul_lt_mul_of_pos_left small pos)
      exact Nat.lt_of_le_of_lt prev (tally_lt_l (P :=
        fun i => edit_l E X B p i ↔ positive_l j i) yes r)
    · have c := Nat.mul_le_mul_left p (count_before_l E X B (positive_l j) p m)
      have b := marks_l E X B pos m
      rw [Nat.mul_add] at c
      have a := Nat.mul_lt_mul_of_pos_left (row_large_l j k) pos
      have e := rank_le_l E m
      have t : p*k < p*agree_l (edit_l E X B p) (positive_l j) m := by omega
      exact Nat.lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left t) (tally_bound_l _ (Nat.le_of_lt r))

theoremₛ locked_of_banned_l {E X B : Bits} (pos : 0 < p) (no : ¬ B j)
    (z : Zero_l (edit_l E X B p) (positive_l j)) : Locked_l E X j := by
  intro r a
  let w := p*2^j
  obtain ⟨n,l,d⟩ := z (2*r*(1+2*w)) (a+2*r*w)
  let k := agree_l (edit_l E X B p) (positive_l j) n
  have small : tally_l E n ≤ p*row_l j k :=
    Nat.le_of_not_lt fun v => Nat.lt_irrefl k (after_slot_l X pos no v)
  rw [row_l,← Nat.mul_assoc] at small
  change tally_l E n ≤ w*(2*k+1) at small
  have h : tally_l (fixed_l E X j) n ≤ k := (edits_l E X B p).fixed_count_l _ _
  have le : tally_l (fixed_l E X j) n + tally_l E n ≤ (1+2*w)*k+w := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm w] at small
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  refine ⟨n,by omega,Nat.le_trans (Nat.mul_le_mul_left _ le) ?_⟩
  change 2*r*(1+2*w)*k ≤ n at d
  rw [Nat.mul_assoc,Nat.mul_assoc 2 r] at d
  rw [Nat.mul_assoc 2 r] at l
  rw [Nat.mul_add]
  omega

end YesMetaZFC.SetTheory.Supertasks.Gamma.Trace
