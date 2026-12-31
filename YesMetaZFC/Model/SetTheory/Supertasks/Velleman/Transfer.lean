import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Preservation

/-! # 同步排列对稠密线序交换群中的一切收敛级数保持原和 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Arrival Lean.Grind
universe u
variable {M : Type u} [IntModule M]
variable {f g p q : Plan} {A B D : Nat}

theoremₛ head_l (a : Nat → M) (h : A ≤ D) :
    mass_l a (fun i => i < A) D = total_l a A := by
  induction h with
  | refl => exact total_eq_l fun _ l => ite_eq_left l
  | @step n l ih =>
    rw [mass_next_l,ite_eq_right (Nat.not_lt_of_ge l),AddCommMonoid.add_zero,ih]

theoremₛ two_sum_l (a : Nat → M) (u : A ≤ B) (v : B ≤ D) :
    mass_l a (TwoPieces_l A B D) D + total_l a B = total_l a A + total_l a D := by
  rw [← head_l a v,← head_l a (Nat.le_trans u v)]
  unfold mass_l
  rw [← total_add_l,← total_add_l]
  apply total_eq_l
  intro i l
  unfold TwoPieces_l
  by_cases x : i < A <;> by_cases y : i < B <;>
    simp only [x,y,ite_true,ite_false,l,true_or,false_or,and_true] <;> grind

theoremₛ Layout_l.identity_l (h : Layout_l g p q) (a : Nat → M) (t : Nat) :
    ∃ A B D, t/2 ≤ A ∧ A ≤ B ∧ B ≤ D ∧
      total_l (a ∘ sync_l p q) t + total_l a B = total_l a A + total_l a D := by
  obtain ⟨A,B,D,x,y,z,e⟩ := h.two_bounds_l t
  have atD i (w : i < t) : sync_l p q i < D := by
    have s : Gone_l (sync_l p q) t (sync_l p q i) := ⟨i,w,rfl⟩
    rw [e] at s
    unfold TwoPieces_l at s
    omega
  refine ⟨A,B,D,x,y,z,?_⟩
  rw [prefix_sum_l _ h.pair_l.full_l.1 atD,e]
  exact two_sum_l a y z

variable [LE M] [LT M] [Std.LawfulOrderLT M] [Std.IsLinearOrder M] [OrderedAdd M]

theoremₛ Layout_l.preserves_l (h : Layout_l g p q) (shrink : Shrink_l M)
    {a : Nat → M} {L : M} (conv : Limit_l (total_l a) L) :
    Limit_l (total_l (a ∘ sync_l p q)) L := by
  intro ε pe
  obtain ⟨d,pd,lo⟩ := shrink ε pe
  obtain ⟨e,p,small⟩ := shrink d pd
  obtain ⟨n,v⟩ := conv e p
  refine ⟨2*n,fun t l => ?_⟩
  obtain ⟨A,B,D,x,y,z,w⟩ := h.identity_l a t
  have h1 := v A (by omega)
  have h2 := v B (by omega)
  have h3 := v D (by omega)
  grind

end YesMetaZFC.SetTheory.Supertasks.Velleman
