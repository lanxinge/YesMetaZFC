import YesMetaZFC.Model.SetTheory.Supertasks.Urn

/-! # 一只暂留球

在第 n 轮开始时，编号不超过 n 的球尚有一个未取。可以取走它并暂留
新来的 n+1，也可以取 n+1 继续保留原球。编号从零开始。全部推理只用
普通自然数。 -/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Classical

defₛ Infinitely_l (c : Nat → Prop) : Prop := ∀ m, ∃ i, m ≤ i ∧ c i

noncomputable def hold_l (c : Nat → Prop) : Nat → Nat
  | 0 => 0
  | i+1 => if c i then i+1 else hold_l c i

noncomputable def take_l (c : Nat → Prop) (i : Nat) : Nat :=
  if c i then hold_l c i else i+1

theoremₛ hold_le_l (c : Nat → Prop) (n : Nat) : hold_l c n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [hold_l]; split <;> omega

theoremₛ hold_mono_l (c : Nat → Prop) {m n} (l : m ≤ n) : hold_l c m ≤ hold_l c n := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step n l ih =>
    have a := hold_le_l c n
    rw [hold_l]
    split <;> omega

theoremₛ changed_l {c : Nat → Prop} {i} (h : c i) {n} (l : i < n) : i < hold_l c n := by
  have a := hold_mono_l c l
  rwa [hold_l,ite_eq_left h] at a

theoremₛ hold_gone_l (c : Nat → Prop) (n x : Nat) :
    Gone_l (take_l c) n x ↔ x ≤ n ∧ x ≠ hold_l c n := by
  induction n with
  | zero =>
    exact iff_of_false (fun ⟨_,l,_⟩ => Nat.not_lt_zero _ l) (by simp [hold_l])
  | succ n ih =>
    have b := hold_le_l c n
    rw [gone_succ_l,ih,hold_l,take_l]
    split <;> omega

theoremₛ hold_legal_l (c : Nat → Prop) : Legal_l 10 (take_l c) := by
  have no n : ¬ Gone_l (take_l c) n (take_l c n) := by
    rw [hold_gone_l,take_l]
    split <;> omega
  constructor
  · intro i j e
    rcases Nat.lt_trichotomy i j with l | a | l
    · exact (no j ⟨i,l,e⟩).elim
    · exact a
    · exact (no i ⟨j,l,e.symm⟩).elim
  · intro i
    have b := hold_le_l c i
    rw [take_l]
    split <;> omega

/-- 正数步后，低编号部分恰一球，其余为不依赖选择的共同尾段。 -/
theoremₛ hold_state_l (c : Nat → Prop) {n} (p : 0 < n) (x : Nat) :
    State_l 10 (take_l c) n x ↔ x = hold_l c n ∨ (n < x ∧ x < 10*n) := by
  have t := hold_le_l c n
  unfold State_l
  rw [hold_gone_l]
  omega

theoremₛ hold_count_l (c : Nat → Prop) (n : Nat) :
    tally_l (State_l 10 (take_l c) n) (10*n) = 9*n := by
  have h := (hold_legal_l c).balance_l n
  omega

theoremₛ finite_switch_l {c : Nat → Prop} {m} (stop : ∀ i, m ≤ i → ¬ c i) :
    ∀ n, m ≤ n → hold_l c n = hold_l c m := by
  intro n l
  induction l with
  | refl => rfl
  | @step n l ih => rwa [hold_l,ite_eq_right (stop n l)]

theoremₛ hold_survivor_l {c : Nat → Prop} {m} (stop : ∀ i, m ≤ i → ¬ c i) :
    ∀ x, Left_l (take_l c) x ↔ x = hold_l c m := by
  intro x
  constructor
  · intro v
    have ng : ¬ Gone_l (take_l c) (m+x) x := fun ⟨i,_,e⟩ => v i e
    rw [hold_gone_l,finite_switch_l stop _ (by omega)] at ng
    omega
  · rintro rfl i e
    have bad := (hold_gone_l c (m+i+1) _).mp ⟨i,by omega,e⟩
    exact bad.2 (finite_switch_l stop _ (by omega)).symm

theoremₛ hold_empty_l (c : Nat → Prop) :
    (∀ x, ¬ Left_l (take_l c) x) ↔ Infinitely_l c := by
  constructor
  · intro empty m
    apply Classical.byContradiction
    intro miss
    have stop i (l : m ≤ i) : ¬ c i := fun h => miss ⟨i,l,h⟩
    exact empty _ ((hold_survivor_l stop _).mpr rfl)
  · intro many x left
    obtain ⟨i,l,v⟩ := many x
    have lt : i < hold_l c (i+1) := changed_l v (Nat.lt_succ_self _)
    obtain ⟨j,_,e⟩ := (hold_gone_l c (i+1) x).mpr ⟨by omega,by omega⟩
    exact left j e

theoremₛ hold_agree_l {c d : Nat → Prop} {n} (e : ∀ i, i < n → (c i ↔ d i)) :
    hold_l c n = hold_l d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hold_l,hold_l,ih (fun i l => e _ (Nat.lt_succ_of_lt l))]
    by_cases b : c n
    · rw [ite_eq_left b,ite_eq_left ((e _ (Nat.lt_succ_self n)).mp b)]
    · rw [ite_eq_right b,ite_eq_right (fun t => b ((e _ (Nat.lt_succ_self n)).mpr t))]

theoremₛ take_agree_l {c d : Nat → Prop} {n} (e : ∀ i, i < n → (c i ↔ d i)) :
    ∀ i, i < n → take_l c i = take_l d i := by
  intro i s
  have a := hold_agree_l (n := i) (fun j l => e _ (Nat.lt_trans l s))
  unfold take_l
  rw [a]
  by_cases b : c i
  · rw [ite_eq_left b,ite_eq_left ((e i s).mp b)]
  · rw [ite_eq_right b,ite_eq_right (fun t => b ((e i s).mpr t))]

theoremₛ switch_recovers_l (c : Nat → Prop) (i : Nat) : c i ↔ take_l c i ≤ i := by
  rw [take_l]
  split
  · exact iff_of_true (by assumption) (hold_le_l _ _)
  · exact iff_of_false (by assumption) (Nat.not_succ_le_self i)

theoremₛ cofinal_rank_l {E : Nat → Prop} (many : Infinitely_l E) (k : Nat) :
    ∃ i, E i ∧ tally_l E i = k := by
  have large m : ∃ n, m ≤ tally_l E n := by
    induction m with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨n,b⟩ := ih
      obtain ⟨i,l,v⟩ := many n
      have g : tally_l E i < tally_l E (i+1) := tally_lt_l v (Nat.lt_succ_self _)
      exact ⟨i+1,Nat.lt_of_le_of_lt (Nat.le_trans b (tally_bound_l _ l)) g⟩
  obtain ⟨n,t⟩ := large (k+1)
  obtain ⟨i,_,v⟩ := rank_l E t
  exact ⟨i,v⟩

end YesMetaZFC.SetTheory.Supertasks.Urn
