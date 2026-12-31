import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalAlternating

/-! # 二分尺度上的质量估计

令 W(k) 为第 2^k 个权重，假设 W(k)=2W(k+1)。
记 P(k)=W(k)·|D∩[0,2^k)|，V(k) 为该前缀的真实质量。
则 P 的前缀和加上末项夹在 V 和 2V 之间。只在有序加法群上计算。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Arrival
open Urn Masks Classical Lean.Grind
universe u
variable {M : Type u} [IntModule M] [LE M] [LT M] [Std.LawfulOrderLT M]
  [Std.IsLinearOrder M] [OrderedAdd M]

def unit_l (w : Nat → M) (k : Nat) := w (2^k-1)
defₛ Halves_l (w : Nat → M) := ∀ k, unit_l w k = unit_l w (k+1)+unit_l w (k+1)
def budget_l (w : Nat → M) (A : Plan) (k : Nat) :=
  total_l (fun _ => unit_l w k) (A (2^k))
noncomputable def level_l (w : Nat → M) (D : Bits) (k : Nat) :=
  budget_l w (tally_l D) k

variable {w : Nat → M} {D : Bits} {k : Nat}

omit [LT M] [Std.LawfulOrderLT M] [OrderedAdd M] in
theoremₛ Decreases_l.anti_l (dec : Decreases_l w) {i j : Nat} (l : i ≤ j) :
    w j ≤ w i := by
  induction l with
  | refl => exact Std.le_refl _
  | step _ ih => exact Std.le_trans (dec _).2 ih

omit [LE M] [LT M] [Std.LawfulOrderLT M] [Std.IsLinearOrder M] [OrderedAdd M] in
theoremₛ constant_l (D : Bits) (x : M) (n : Nat) :
    mass_l (fun _ => x) D n = total_l (fun _ => x) (tally_l D n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mass_next_l,ih,tally_l]
    split
    · rw [total_l]
    · rw [Nat.add_zero,AddCommMonoid.add_zero]

theoremₛ budget_le_l (dec : Decreases_l w) {A B : Plan} (l : A (2^k) ≤ B (2^k)) :
    budget_l w A k ≤ budget_l w B k := by
  have mono {m n : Nat} (le : m ≤ n) :
      total_l (fun _ => unit_l w k) m ≤ total_l (fun _ => unit_l w k) n := by
    induction le with
    | refl => exact Std.le_refl _
    | step _ ih =>
      rw [total_l]
      have e : 0 ≤ unit_l w k := dec.nonneg_l _
      grind
  exact mono l

theoremₛ level_pos_l (dec : Decreases_l w) (D : Bits) (k : Nat) :
    0 ≤ level_l w D k := by
  have e : budget_l w (fun _ => 0) k = 0 := rfl
  exact Std.le_trans (Std.le_of_eq e.symm)
    (budget_le_l (A := fun _ => 0) (B := tally_l D) dec (Nat.zero_le _))

theoremₛ interval_l (dec : Decreases_l w) (D : Bits) (k : Nat) :
    let y := unit_l w (k+1)
    let z := unit_l w k
    let V n := mass_l w D n
    let P (v : M) n := total_l (fun _ => v) (tally_l D n)
    ∀ n, 2^k ≤ n → n ≤ 2^(k+1) →
      P y n - P y (2^k) ≤ V n - V (2^k) ∧ V n - V (2^k) ≤ P z n - P z (2^k) := by
  dsimp only
  intro n l
  induction l with
  | refl => intro _; grind
  | @step n v ih =>
    intro u
    obtain ⟨p,q⟩ := ih (Nat.le_of_lt u)
    have lo : unit_l w (k+1) ≤ w n := dec.anti_l (by omega)
    have hi : w n ≤ unit_l w k := dec.anti_l (by change 2^k ≤ n at v; omega)
    rw [mass_next_l,tally_l.eq_2 D n]
    split
    · rw [total_l.eq_2 (fun _ => unit_l w (k+1)),total_l.eq_2 (fun _ => unit_l w k)]
      grind
    · simp only [AddCommMonoid.add_zero]
      exact ⟨p,q⟩

omit [LE M] [LT M] [Std.LawfulOrderLT M] [Std.IsLinearOrder M] [OrderedAdd M] in
theoremₛ double_l (h : Halves_l w) (k n : Nat) :
    total_l (fun _ => unit_l w k) n =
      total_l (fun _ => unit_l w (k+1)) n + total_l (fun _ => unit_l w (k+1)) n := by
  rw [← total_add_l]
  exact total_eq_l fun _ _ => h k

theoremₛ compare_l (dec : Decreases_l w) (half : Halves_l w) (D : Bits) (k : Nat) :
    let V i := mass_l w D (2^i)
    let P := level_l w D
    let S := total_l P (k+1)
    V k ≤ S+P k ∧ S+P k ≤ V k + V k := by
  dsimp only
  induction k with
  | zero =>
    have first : level_l w D 0 = mass_l w D (2^0) := by
      unfold level_l budget_l
      rw [← constant_l]
      exact total_eq_l fun i l => by
        rw [show i=0 by omega]
        rfl
    have pos := level_pos_l dec D 0
    simp only [total_l,first,AddCommMonoid.zero_add] at pos ⊢
    grind
  | succ k ih =>
    have c := interval_l dec D k (2^(k+1))
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) (Nat.le_refl _)
    have d := double_l half k (tally_l D (2^k))
    have e := double_l half k (tally_l D (2^(k+1)))
    rw [total_l.eq_2 (level_l w D) (k+1)]
    unfold level_l budget_l at *
    grind

end YesMetaZFC.SetTheory.Supertasks.Arrival
