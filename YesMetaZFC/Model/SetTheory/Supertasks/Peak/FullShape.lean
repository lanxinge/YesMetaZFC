import YesMetaZFC.Model.SetTheory.Supertasks.Peak.Turns

/-! # 三段日程在每个充分晚的时刻都有五个端点表示 -/
namespace YesMetaZFC.SetTheory.Supertasks.Peak
open Urn Masks Velleman Hotel Classical

variable {f : Plan} {t n : Nat}

theoremₛ five_cuts_l (prefix0 : ∀ i, i ≤ n → Gone_l f t i)
    (h : Pieces_l (Gone_l f t) 3) :
    ∃ A B C D E, n < A ∧ A ≤ B ∧ B ≤ C ∧ C ≤ D ∧ D ≤ E ∧
      Gone_l f t = Peak.Three_l A B C D E := by
  let P := Gone_l f t
  obtain ⟨m,x⟩ := finite_bound_l f t
  have high i (p : P i) : i < m := by obtain ⟨j,l,rfl⟩ := p; exact x _ l
  obtain ⟨A,_,missing,earlier⟩ := Arrival.first_l (P := fun j => ¬ P j)
    (n := m) (fun v => Nat.lt_irrefl _ (high m v))
  have inside i (l : i < A) : P i := Classical.byContradiction (earlier _ l)
  have positive : n < A := Nat.lt_of_not_ge fun l => missing (prefix0 _ l)
  by_cases next : ∃ i, A ≤ i ∧ P i
  · obtain ⟨j,s⟩ := next
    obtain ⟨B,_,⟨ab,pb⟩,firstB⟩ := Arrival.first_l (P := fun i => A ≤ i ∧ P i) s
    have ab' : A < B := Nat.lt_of_le_of_ne ab (fun e => missing (e ▸ pb))
    obtain ⟨C,_,⟨bc,nc⟩,firstC⟩ := Arrival.first_l (n := m) (P := fun i => B ≤ i ∧ ¬ P i)
      ⟨Nat.le_of_lt (high B pb),fun v => Nat.lt_irrefl _ (high m v)⟩
    have bc' : B < C := Nat.lt_of_le_of_ne bc (fun e => nc (e ▸ pb))
    have cover i (l : B ≤ i) (r : i < C) : P i :=
      Classical.byContradiction fun v => firstC _ r ⟨l,v⟩
    have gap i (l : A ≤ i) (v : P i) : B ≤ i := Nat.le_of_not_gt fun g => firstB i g ⟨l,v⟩
    by_cases tail : ∃ i, C ≤ i ∧ P i
    · obtain ⟨k,y⟩ := tail
      obtain ⟨D,_,⟨cd,pd⟩,firstD⟩ := Arrival.first_l (P := fun i => C ≤ i ∧ P i) y
      obtain ⟨E,_,cap,last⟩ := Arrival.first_l (P := fun k => ∀ i, P i → i < k) high
      have tipA : Tip_l P (A-1) := by
        refine ⟨inside _ (by omega),?_⟩
        rw [Nat.sub_add_cancel (by omega : 1 ≤ A)]
        exact missing
      have tipC : Tip_l P (C-1) := by
        refine ⟨cover _ (by omega) (by omega),?_⟩
        rw [Nat.sub_add_cancel (by omega : 1 ≤ C)]
        exact nc
      have cnt := tally_lt_l (j := C-1) tipA (by omega)
      have more := tally_lt_l (j := D) tipC (by omega)
      refine ⟨A,B,C,D,E,positive,ab,bc,cd,Nat.le_of_lt (cap _ pd),funext fun i => propext ?_⟩
      constructor
      · intro e
        by_cases l : i < A
        · exact Or.inl (Or.inl l)
        by_cases u : i < C
        · exact Or.inl (Or.inr ⟨gap i (by omega) e,u⟩)
        exact Or.inr ⟨Nat.le_of_not_gt (fun z => firstD i z ⟨by omega,e⟩),cap _ e⟩
      rintro ((l|⟨lo,hi⟩)|⟨lo,hi⟩)
      · exact inside _ l
      · exact cover _ lo hi
      have bound : ∃ j, P j ∧ i ≤ j := by
        apply Classical.byContradiction
        exact fun fail => last i hi (fun j e => Nat.lt_of_not_ge fun d => fail ⟨j,e,d⟩)
      obtain ⟨z,e,r⟩ := bound
      have rank : tally_l (Tip_l P) z < 3 := tip_rank_lt_l h e
      have count := tally_bound_l (Tip_l P) r
      exact connected_l (P := P) pd lo (by omega)
    refine ⟨A,B,C,C,C,positive,ab,bc,Nat.le_refl _,Nat.le_refl _,funext fun i => propext ?_⟩
    constructor
    · intro e
      by_cases l : i < A
      · exact Or.inl (Or.inl l)
      exact Or.inl (Or.inr ⟨gap i (by omega) e,Nat.lt_of_not_ge fun z => tail ⟨_,z,e⟩⟩)
    rintro ((l|⟨lo,hi⟩)|⟨lo,hi⟩)
    · exact inside _ l
    · exact cover _ lo hi
    omega
  refine ⟨A,A,A,A,A,positive,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,funext fun i => propext ?_⟩
  exact ⟨fun e => Or.inl (Or.inl (Nat.lt_of_not_ge fun l => next ⟨_,l,e⟩)),
    fun e => inside i (by unfold Peak.Three_l at e; omega)⟩

end YesMetaZFC.SetTheory.Supertasks.Peak
