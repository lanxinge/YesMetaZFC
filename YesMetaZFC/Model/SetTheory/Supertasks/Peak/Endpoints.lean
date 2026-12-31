import YesMetaZFC.Model.SetTheory.Supertasks.Peak.Shift

/-! # 两段时刻的三个端点和三段时刻的五个端点 -/
namespace YesMetaZFC.SetTheory.Supertasks.Peak
open Urn Masks Velleman Hotel Classical

open Arrival Lean.Grind
universe u

variable {f : Plan} {A B C D E i j k t n : Nat} {P : Bits}
variable {M : Type u} [IntModule M]

theoremₛ three_sum_l (x : Nat → M) (u : Function.Injective f)
    (state : Gone_l f t = Three_l A B C D E) (ab : A ≤ B) (bc : B ≤ C)
    (cd : C ≤ D) (de : D ≤ E) :
    total_l (x ∘ f) t = total_l x A-total_l x B+total_l x C-total_l x D+total_l x E := by
  have high i (l : i < t) : f i < E := by
    have z : Gone_l f t (f i) := ⟨i,l,rfl⟩
    rw [state] at z
    unfold Three_l at z
    omega
  have eq : mass_l x (Three_l A B C D E) E + (total_l x B + total_l x D) =
      total_l x A + total_l x C + total_l x E := by
    rw [← head_l x de,← head_l x (show B ≤ E by omega),
      ← head_l x (show A ≤ E by omega),← head_l x (show C ≤ E by omega)]
    unfold mass_l
    rw [← total_add_l,← total_add_l,← total_add_l,← total_add_l]
    apply total_eq_l
    intro i l
    unfold Three_l
    split <;> split <;> split <;> split <;> split <;> first | omega | grind
  rw [prefix_sum_l _ u high,state]
  grind

theoremₛ two_sum_l (x : Nat → M) (u : Function.Injective f)
    (state : Gone_l f t = TwoPieces_l A B C) (ab : A ≤ B) (bc : B ≤ C) :
    total_l (x ∘ f) t = total_l x A-total_l x B+total_l x C := by
  have high i (l : i < t) : f i < C := by
    have z : Gone_l f t (f i) := ⟨i,l,rfl⟩
    rw [state] at z
    unfold TwoPieces_l at z
    omega
  rw [prefix_sum_l _ u high,state]
  have e := Velleman.two_sum_l x ab bc
  grind

theoremₛ two_set_l (prefix0 : ∀ i, i ≤ n → Gone_l f t i)
    (h : Pieces_l (Gone_l f t) 2) :
    ∃ A B C, n < A ∧ A ≤ B ∧ B ≤ C ∧ Gone_l f t = TwoPieces_l A B C := by
  let P := Gone_l f t
  obtain ⟨m,x⟩ := finite_bound_l f t
  have high i (p : P i) : i < m := by obtain ⟨j,l,rfl⟩ := p; exact x _ l
  obtain ⟨A,_,missing,earlier⟩ := Arrival.first_l (P := fun j => ¬ P j)
    (n := m) (fun v => Nat.lt_irrefl _ (high m v))
  have inside i (l : i < A) : P i := Classical.byContradiction (earlier _ l)
  have positive : n < A := Nat.lt_of_not_ge fun l => missing (prefix0 _ l)
  by_cases later : ∃ y, A ≤ y ∧ P y
  · obtain ⟨y,v⟩ := later
    obtain ⟨B,_,⟨a,w⟩,first⟩ := Arrival.first_l (P := fun i => A ≤ i ∧ P i) v
    obtain ⟨C,_,cap,last⟩ := Arrival.first_l (P := fun k => ∀ i, P i → i < k) high
    have lt := cap B w
    have tip : Tip_l P (A-1) := by
      refine ⟨inside _ (by omega),?_⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ A)]
      exact missing
    have cnt := tally_lt_l (j := B) tip (by omega)
    refine ⟨A,B,C,positive,a,Nat.le_of_lt lt,funext fun i => propext ?_⟩
    constructor
    · intro e
      by_cases l : i < A
      · exact Or.inl l
      exact Or.inr ⟨Nat.le_of_not_gt (fun g => first i g ⟨by omega,e⟩),cap _ e⟩
    rintro (l|⟨lo,hi⟩)
    · exact inside i l
    have bound : ∃ j, P j ∧ i ≤ j := by
      apply Classical.byContradiction
      exact fun fail => last i hi (fun j e => Nat.lt_of_not_ge fun d => fail ⟨j,e,d⟩)
    obtain ⟨j,e,r⟩ := bound
    have rank : tally_l (Tip_l P) j < 2 := tip_rank_lt_l h e
    have count := tally_bound_l (Tip_l P) r
    exact connected_l (P := P) w lo (by omega)
  refine ⟨A,A,A,positive,Nat.le_refl _,Nat.le_refl _,funext fun i => propext ?_⟩
  exact ⟨fun e => Or.inl (Nat.lt_of_not_ge fun l => later ⟨_,l,e⟩),
    fun e => inside i (by unfold TwoPieces_l at e; omega)⟩

end YesMetaZFC.SetTheory.Supertasks.Peak
