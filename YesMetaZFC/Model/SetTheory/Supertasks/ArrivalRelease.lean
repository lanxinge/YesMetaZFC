import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalSums

/-! # 用同号项形成给定质量的待取集合

扫描完前 n 项后，非保留项全部放出。D 中的第 i 项放出的条件为
其后已经又看见至少 c 的 D 质量。因原项趋零，第一个未放出的保留项
决定的超额也趋于零。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Arrival
open Urn Masks Classical Lean.Grind
universe u
variable {M : Type u} [IntModule M] [LE M] [LT M] [Std.LawfulOrderLT M]
  [Std.IsLinearOrder M] [OrderedAdd M]

defₛ Unlimited_l (a : Nat → M) (D : Bits) :=
  ∀ s : M, ∃ n, s < mass_l a D n

defₛ Release_l (a : Nat → M) (D : Bits) (c : M) (n i : Nat) :=
  i < n ∧ (¬ D i ∨ mass_l a D (i+1) + c ≤ mass_l a D n)

variable {a : Nat → M} {D : Bits} {c L : M} {n i m : Nat} {b : Plan}

theoremₛ layers_l (room : Reserve_l b D) (pos : Positive_l a D)
    (large : Unlimited_l a D) (c : M) : Layers_l b (Release_l a D c) := by
  refine ⟨fun _ _ h => h.1,?_,?_,?_⟩
  · intro m n l i h
    refine ⟨Nat.lt_of_lt_of_le h.1 l,h.2.imp_right fun e => ?_⟩
    exact Std.le_trans e (pos.le_l l)
  · intro n
    have x := room n
    have y := tally_compl_l D (b n)
    have d : tally_l (fun i => ¬ D i) (b n) ≤ count_l (Release_l a D c) (b n) :=
      tally_mono_l fun _ u v => ⟨u,Or.inl v⟩
    omega
  · intro i
    obtain ⟨n,h⟩ := large (mass_l a D (i+1) + c)
    have e := pos.le_l (Nat.le_add_right n (i+1))
    exact ⟨n+(i+1),by omega,Or.inr (by grind)⟩

theoremₛ cutoff_l (pos : Positive_l a D) (c0 : 0 < c) (high : c ≤ mass_l a D n) :
    ∃ i, i < n ∧ D i ∧ mass_l a D i + c ≤ mass_l a D n ∧
      mass_l a D n < mass_l a D (i+1) + c ∧
      ∀ j, j < n → (Release_l a D c n j ↔ (j < i ∨ ¬ D j)) := by
  cases n with
  | zero =>
    have e : mass_l a D 0 = 0 := rfl
    grind
  | succ n =>
    obtain ⟨i,l,t,before⟩ := first_l (n := n)
      (P := fun i => mass_l a D (n+1) < mass_l a D (i+1) + c) (by grind)
    have prev : mass_l a D i+c ≤ mass_l a D (n+1) := by
      cases i with
      | zero =>
        have e : mass_l a D 0 = 0 := rfl
        grind
      | succ i =>
        have h := before i (Nat.lt_succ_self _)
        grind
    have yes : D i := by
      apply Classical.byContradiction
      intro no
      rw [mass_next_l a D i,ite_eq_right no] at t
      grind
    refine ⟨i,Nat.lt_succ_of_le l,yes,prev,t,fun j hj => ?_⟩
    by_cases e : j < i
    · have low := before j e
      exact iff_of_true ⟨hj,Or.inr (by grind)⟩ (Or.inl e)
    have u := pos.le_l (Nat.succ_le_succ (Nat.le_of_not_gt e))
    have no : ¬ mass_l a D (j+1)+c ≤ mass_l a D (n+1) := by grind
    simp [Release_l,hj,no,e]

theoremₛ remainder_l (a : Nat → M) (D : Bits) (l : i ≤ n) :
    mass_l a (fun j => j < i ∨ ¬ D j) n + mass_l a D n =
      total_l a n + mass_l a D i := by
  induction l with
  | refl =>
    have e : mass_l a (fun j => j < i ∨ ¬ D j) i = total_l a i :=
      total_eq_l fun _ t => ite_eq_left (Or.inl t)
    rw [e]
  | @step j h ih =>
    rw [mass_next_l,mass_next_l,total_l]
    by_cases q : D j <;> simp only [Nat.not_lt_of_ge h,q,false_or,ite_true,ite_false,
      not_true_eq_false,not_false_eq_true] <;> grind

theoremₛ release_limit_l (shrink : Shrink_l M) (conv : Limit_l (total_l a) L)
    (pos : Positive_l a D) (large : Unlimited_l a D) (pc : 0 < c) :
    Limit_l (fun n => mass_l a (Release_l a D c n) n) (L-c) := by
  intro ε pe
  obtain ⟨δ,pd,v⟩ := shrink ε pe
  obtain ⟨u,g⟩ := conv δ pd
  obtain ⟨b,small⟩ := conv.terms_l shrink δ pd
  obtain ⟨N,high⟩ := large (mass_l a D b + c)
  refine ⟨u+N,fun n l => ?_⟩
  have late := pos.le_l (show N ≤ n by omega)
  have h0 := pos.le_l (Nat.zero_le b)
  have z : mass_l a D 0 = 0 := rfl
  obtain ⟨i,len,yes,low,hi,rule⟩ := cutoff_l (n := n) pos pc (by grind)
  have ib : b ≤ i := by
    apply Nat.le_of_not_gt
    intro t
    have earlier := pos.le_l (show i+1 ≤ b from t)
    grind
  have h := small i ib
  have e := g n (by omega)
  have bound := remainder_l a D (Nat.le_of_lt len)
  rw [mass_next_l a D i,ite_eq_left yes] at hi
  dsimp only
  rw [mass_eq_l a rule]
  grind

end YesMetaZFC.SetTheory.Supertasks.Arrival
