import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Blocks

/-! # 原次序发散，同步次序只有两个活跃区间且趋于零 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Arrival

variable {U a : Path} {g p q : Plan} {k n : Nat}

theoremₛ diverges_l (start : Layout_l g p q) (large : UnitBlocks_l U g)
    (copy : Copy_l U a p q) : ¬ Cauchy_l (total_l a) := by
  intro conv
  obtain ⟨k,h⟩ := conv (1/2) (by grind)
  have high := start.1.high_l k
  have order := start.1.2 k
  have e := telescopes_l (Nat.le_of_lt order) (fun i => total_l a (g k+i)) U (by
    intro i l u
    dsimp only [step_l]
    rw [Nat.add_succ,total_l,← (start.2 k i l u).1,copy.1]
    unfold step_l
    grind)
  have r := h (g k+g k) (g k+g (k+1)) (by omega) (by omega)
  rw [large k] at e
  unfold Near_l at r
  grind

theoremₛ even_sum_l (copy : Copy_l U a p q) (m : Nat) :
    total_l (a ∘ sync_l p q) (2*m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,total_l,total_l,ih,
      Function.comp_apply,Function.comp_apply,even_l,odd_l,copy.1,copy.2]
    grind

theoremₛ cancels_l (copy : Copy_l U a p q) (small : Vanish_l (step_l U)) :
    Vanish_l (total_l (a ∘ sync_l p q)) := by
  intro e pos
  obtain ⟨b,v⟩ := small e pos
  refine ⟨2*b,fun i l => ?_⟩
  by_cases even : i%2=0
  · rw [show i = 2*(i/2) by omega,even_sum_l copy]
    exact near_zero_l (Rat.le_of_lt pos)
  have h := v (i/2) (by omega)
  rw [show i = 2*(i/2)+1 by omega,total_l,even_sum_l copy,Function.comp_apply,even_l,copy.1]
  unfold Near_l at *
  grind

theoremₛ Layout_l.before_l (h : Layout_l g p q) (k i : Nat) (l : i < g k) :
    p i < 2*g k ∧ q i < 2*g k := by
  obtain ⟨m,u,v⟩ := h.1.index_l i
  have past : m < k := Nat.lt_of_not_ge (fun a =>
    Nat.not_lt_of_ge (Nat.le_trans (h.1.le_l a) u) l)
  have le : g (m+1) ≤ g k := h.1.le_l past
  obtain ⟨a,b⟩ := h.2 _ _ u v
  omega

theoremₛ Layout_l.after_l (h : Layout_l g p q) (k i : Nat) (l : g k ≤ i) :
    2*g k ≤ p i ∧ 2*g k ≤ q i := by
  obtain ⟨m,u,v⟩ := h.1.index_l i
  have past : k ≤ m := Nat.le_of_not_gt (fun a =>
    Nat.not_lt_of_ge (Nat.le_trans (h.1.le_l a) l) v)
  have le := h.1.le_l past
  have w := h.1.2 m
  obtain ⟨a,b⟩ := h.2 _ _ u v
  omega

defₛ TwoPieces_l (A B D x : Nat) := x < A ∨ B ≤ x ∧ x < D

theoremₛ Layout_l.two_bounds_l (h : Layout_l g p q) (t : Nat) :
    ∃ A B D, t/2 ≤ A ∧ A ≤ B ∧ B ≤ D ∧ Gone_l (sync_l p q) t = TwoPieces_l A B D := by
  obtain ⟨k,l,r⟩ := h.1.index_l (t/2)
  refine ⟨g k+t/2+t%2,g k+g (k+1),g (k+1)+t/2,by omega,by omega,by omega,funext fun i => propext ?_⟩
  have seen j : Gone_l (sync_l p q) t (sync_l p q j) ↔ j < t :=
    ⟨fun ⟨k,v,e⟩ => h.pair_l.full_l.1 e ▸ v,fun v => ⟨j,v,rfl⟩⟩
  have both j :
      (2*j < t ↔ TwoPieces_l (g k+t/2+t%2) (g k+g (k+1)) (g (k+1)+t/2) (p j)) ∧
      (2*j+1 < t ↔ TwoPieces_l (g k+t/2+t%2) (g k+g (k+1)) (g (k+1)+t/2) (q j)) := by
    unfold TwoPieces_l
    by_cases a : j < g k
    · have v := h.before_l _ _ a; omega
    by_cases b : j < g (k+1)
    · have v := h.2 k j (by omega) b; omega
    have v := h.after_l (k+1) j (by omega)
    omega
  obtain ⟨j,e|e⟩ := h.pair_l.covers i
  · subst i
    rw [← (both j).1,← seen,even_l]
  subst i
  rw [← (both j).2,← seen,odd_l]

theoremₛ Layout_l.two_l (h : Layout_l g p q) (t : Nat) :
    ∃ A B D, Gone_l (sync_l p q) t = TwoPieces_l A B D := by
  obtain ⟨A,B,D,_,_,_,e⟩ := h.two_bounds_l t
  exact ⟨A,B,D,e⟩

private theorem one_l (a n : Nat) : tally_l (fun i => i+1=a) n ≤ 1 := by
  have e m : tally_l (fun i => i+1=a) m = if 0 < a ∧ a ≤ m then 1 else 0 := by
    induction m with
    | zero => simp [tally_l]; omega
    | succ m ih =>
      rw [tally_l,ih]
      split <;> split <;> split <;> omega
  rw [e]
  split <;> omega

theoremₛ Layout_l.bounded_l (h : Layout_l g p q) : Bounded_l (sync_l p q) := by
  refine ⟨3,fun t n => ?_⟩
  obtain ⟨A,B,D,e⟩ := h.two_l t
  rw [e]
  have cover i (v : Switch_l (TwoPieces_l A B D) i) : i+1=A ∨ i+1=B ∨ i+1=D := by
    unfold Switch_l TwoPieces_l at v
    omega
  have l := tally_cover_l cover n
  have r := tally_cover_l (P := fun i => i+1=B ∨ i+1=D) (Q := fun i => i+1=B)
    (R := fun i => i+1=D) (fun _ x => x) n
  have a := one_l A n
  have b := one_l B n
  have d := one_l D n
  unfold changes_l
  omega

end YesMetaZFC.SetTheory.Supertasks.Velleman
