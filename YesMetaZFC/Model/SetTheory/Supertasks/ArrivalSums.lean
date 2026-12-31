import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalOrder

/-! # 有序交换群中的有限和与重排

仅使用加法、次序和显式误差界。后续将需要正误差可以再缩小，
以及阿基米德性质。和式从下标零开始，不需要实数库。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Arrival
open Urn Masks Classical Lean.Grind
universe u
variable {M : Type u} [IntModule M]

def total_l (a : Nat → M) : Nat → M
  | 0 => 0
  | n+1 => total_l a n + a n

noncomputable def mass_l (a : Nat → M) (D : Bits) (n : Nat) :=
  total_l (fun i => if D i then a i else 0) n

variable {a : Nat → M} {D X Y : Bits} {n m i : Nat} {b f : Plan} {L : M}

theoremₛ total_eq_l {c : Nat → M} (h : ∀ i, i < n → a i = c i) :
    total_l a n = total_l c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_l,total_l,h n (Nat.lt_succ_self _),ih (fun i l => h i (Nat.lt_succ_of_lt l))]

theoremₛ total_add_l (a c : Nat → M) (n : Nat) :
    total_l (fun i => a i+c i) n = total_l a n + total_l c n := by
  induction n with
  | zero => simp only [total_l]; grind
  | succ n ih => simp only [total_l,ih]; grind

theoremₛ total_neg_l (a : Nat → M) (n : Nat) :
    total_l (fun i => -a i) n = -total_l a n := by
  induction n with
  | zero => simp only [total_l]; grind
  | succ n ih => simp only [total_l,ih]; grind

theoremₛ total_zero_l (n : Nat) : total_l (fun _ => (0 : M)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total_l,ih]; grind

theoremₛ mass_next_l (a : Nat → M) (D : Bits) (n : Nat) :
    mass_l a D (n+1) = mass_l a D n + if D n then a n else 0 := rfl

theoremₛ mass_eq_l (a : Nat → M) (h : ∀ i, i < n → (X i ↔ Y i)) :
    mass_l a X n = mass_l a Y n := by
  refine total_eq_l (fun i l => ?_)
  by_cases e : X i
  · rw [ite_eq_left e,ite_eq_left ((h i l).mp e)]
  · rw [ite_eq_right e,ite_eq_right (fun t => e ((h i l).mpr t))]

theoremₛ mass_append_l (a : Nat → M) {i : Nat} (hi : i < n) (no : ¬ D i) :
    mass_l a (fun x => D x ∨ x = i) n = mass_l a D n + a i := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    rw [mass_next_l,mass_next_l]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|l
    · have v : mass_l a (fun x => D x ∨ x = i) i = mass_l a D i :=
        mass_eq_l _ (fun _ h => or_iff_left (Nat.ne_of_lt h))
      rw [v,ite_eq_left (Or.inr rfl),ite_eq_right no]
      grind
    · rw [ih l,or_iff_left (Nat.ne_of_gt l)]
      grind

theoremₛ prefix_sum_l (a : Nat → M) (inj : Function.Injective f)
    (l : ∀ i, i < m → f i < n) :
    total_l (a ∘ f) m = mass_l a (Gone_l f m) n := by
  induction m with
  | zero =>
    have e : Gone_l f 0 = fun _ => False := funext fun _ => propext
      ⟨fun ⟨_,v,_⟩ => Nat.not_lt_zero _ v,fun t => t.elim⟩
    simp only [e,total_l,mass_l,ite_false,total_zero_l]
  | succ m ih =>
    have e : Gone_l f (m+1) = fun x => Gone_l f m x ∨ x = f m :=
      funext fun x => propext (gone_succ_l _ _ _)
    have no : ¬ Gone_l f m (f m) := fun ⟨i,u,v⟩ => Nat.ne_of_lt u (inj v)
    rw [total_l,ih (fun i u => l i (Nat.lt_succ_of_lt u)),e,
      mass_append_l a (l m (Nat.lt_succ_self _)) no]
    rfl

variable [LE M] [LT M] [Std.LawfulOrderLT M] [Std.IsLinearOrder M] [OrderedAdd M]

defₛ Limit_l (s : Nat → M) (L : M) : Prop :=
  ∀ ε : M, 0 < ε → ∃ b, ∀ n, b ≤ n → L-ε < s n ∧ s n < L+ε

defₛ Shrink_l (M : Type u) [IntModule M] [LT M] :=
  ∀ ε : M, 0 < ε → ∃ δ : M, 0 < δ ∧ δ+δ < ε

defₛ Positive_l (a : Nat → M) (D : Bits) := ∀ i, D i → 0 ≤ a i

theoremₛ total_le_l {c : Nat → M} (h : ∀ i, i < n → a i ≤ c i) :
    total_l a n ≤ total_l c n := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n ih =>
    have v := ih (fun i l => h i (Nat.lt_succ_of_lt l))
    have q := h n (Nat.lt_succ_self _)
    rw [total_l,total_l]
    grind

theoremₛ Positive_l.le_l (pos : Positive_l a D) (l : m ≤ n) :
    mass_l a D m ≤ mass_l a D n := by
  induction l with
  | refl => exact Std.le_refl _
  | @step i _ ih =>
    rw [mass_next_l]
    split
    · next h => have u := pos i h; grind
    · grind

theoremₛ Limit_l.terms_l (shrink : Shrink_l M) (h : Limit_l (total_l a) L) :
    Limit_l a 0 := by
  intro ε pe
  obtain ⟨δ,pd,u⟩ := shrink _ pe
  obtain ⟨b,t⟩ := h δ pd
  refine ⟨b,fun n l => ?_⟩
  have h0 := t n l
  have h1 := t (n+1) (Nat.le_succ_of_le l)
  rw [total_l] at h1
  grind

theoremₛ Limit_l.neg_l (h : Limit_l (total_l a) L) :
    Limit_l (total_l (fun i => -a i)) (-L) := by
  intro ε p
  obtain ⟨b,t⟩ := h ε p
  refine ⟨b,fun n l => ?_⟩
  have s := t n l
  rw [total_neg_l]
  grind

end YesMetaZFC.SetTheory.Supertasks.Arrival
