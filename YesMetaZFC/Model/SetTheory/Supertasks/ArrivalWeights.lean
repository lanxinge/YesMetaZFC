import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalEnvelope

/-! # 递减权重下的最大预留质量

每个前缀计数支配另一个集合，就同时支配所有非负递减权重下的前缀和。
特别地，正负交错、相邻项大小可比时，只需检查一条最大计数曲线。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Arrival
open Urn Masks Classical Lean.Grind
universe u
variable {M : Type u} [IntModule M] [LE M] [LT M] [Std.LawfulOrderLT M]
  [Std.IsLinearOrder M] [OrderedAdd M]

defₛ Decreases_l (w : Nat → M) : Prop := ∀ i, 0 ≤ w (i+1) ∧ w (i+1) ≤ w i
defₛ Comparable_l (w : Nat → M) : Prop := ∀ i, w i ≤ w (i+1)+w (i+1)
noncomputable def alternating_l (w : Nat → M) (i : Nat) :=
  if i%2 = 0 then w i else -w i

variable {w : Nat → M} {D P : Bits} {m n : Nat} {b A : Plan}

omit [LT M] [Std.LawfulOrderLT M] [OrderedAdd M] in
theoremₛ Decreases_l.nonneg_l (h : Decreases_l w) (i : Nat) : 0 ≤ w i :=
  Std.le_trans (h i).1 (h i).2

theoremₛ majorize_l (dec : Decreases_l w)
    (order : ∀ i, tally_l D i ≤ tally_l P i) (n : Nat) :
    mass_l w D n ≤ mass_l w P n := by
  let R (i k : Nat) := total_l (fun _ => w i) k
  let gap n := tally_l P n-tally_l D n
  have invariant k : mass_l w D k + R k (gap k) ≤ mass_l w P k := by
    induction k with
    | zero =>
      have v : R 0 (gap 0) = 0 := rfl
      rw [v,AddCommMonoid.add_zero]
      exact Std.le_refl _
    | succ k ih =>
      have monotone : R (k+1) (gap (k+1)) ≤ R k (gap (k+1)) :=
        total_le_l fun _ _ => (dec k).2
      have x := order k
      have y := order (k+1)
      rw [tally_l,tally_l] at y
      have r (t : Nat) : R k (t+1) = R k t + w k := rfl
      have eq : gap (k+1) = (tally_l P k + if P k then 1 else 0) -
          (tally_l D k + if D k then 1 else 0) := rfl
      have old : gap k = tally_l P k - tally_l D k := rfl
      rw [mass_next_l,mass_next_l]
      by_cases e : D k <;> by_cases f : P k <;>
        simp only [e,f,ite_true,ite_false] at eq y ⊢
      · rw [show gap (k+1) = gap k by omega] at monotone ⊢
        grind
      · have t : gap k = gap (k+1)+1 := by omega
        rw [t,r] at ih
        grind
      · rw [show gap (k+1) = gap k+1 by omega,r] at monotone
        rw [show gap (k+1) = gap k+1 by omega]
        grind
      · rw [show gap (k+1) = gap k by omega] at monotone ⊢
        grind
  have positive : 0 ≤ R n (gap n) := by
    have q : total_l (fun _ => (0 : M)) (gap n) ≤ R n (gap n) :=
      total_le_l fun _ _ => dec.nonneg_l _
    rwa [total_zero_l] at q
  have p := invariant n
  grind

theoremₛ Best_l.maximal_l (e : Best_l b A) (front : Front_l b) (dec : Decreases_l w)
    (d : Reserve_l b D) (n : Nat) :
    mass_l w D n ≤ mass_l w (Jumps_l A) n :=
  majorize_l dec (fun i => Nat.le_trans ((e.reserve_iff_l front _).mp d i)
    (Nat.le_of_eq (e.count_l i).symm)) _

defₛ Right_l (D : Bits) (i : Nat) := 0 < i ∧ D (i-1)

theoremₛ right_count_l (D : Bits) (n : Nat) :
    tally_l (Right_l D) (n+1) = tally_l D n := by
  induction n with
  | zero => simp [tally_l,Right_l]
  | succ n ih =>
    rw [tally_l,ih,tally_l.eq_2 D n]
    simp [Right_l]

theoremₛ Reserve_l.right_l (u : Reserve_l b D) : Reserve_l b (Right_l D) := by
  intro n
  have h := u n
  have t := tally_bound_l (Right_l D) (Nat.le_succ (b n))
  rw [right_count_l] at t
  omega

omit [LE M] [LT M] [Std.LawfulOrderLT M] [Std.IsLinearOrder M] [OrderedAdd M] in
theoremₛ right_sum_l (a : Nat → M) (D : Bits) (n : Nat) :
    mass_l a (Right_l D) (n+1) = mass_l (fun i => a (i+1)) D n := by
  induction n with
  | zero => simp [Right_l,mass_l,total_l,AddCommMonoid.add_zero]
  | succ n ih =>
    rw [mass_next_l,ih,mass_next_l]
    simp [Right_l]

variable {a : Nat → M}

omit [OrderedAdd M] in
theoremₛ bound_of_not_l (h : ¬ Unlimited_l a D) :
    ∃ t, ∀ n, mass_l a D n ≤ t := by
  apply Classical.byContradiction
  intro no
  exact h (fun t => Classical.byContradiction fun stop =>
    no ⟨t,fun n => by have u : ¬ t < mass_l a D n := fun v => stop ⟨n,v⟩; grind⟩)

end YesMetaZFC.SetTheory.Supertasks.Arrival
