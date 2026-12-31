import YesMetaZFC.Model.SetTheory.Supertasks.Peak.Link

/-! # 从右向左逐块消去两个峰之间的空隙 -/
namespace YesMetaZFC.SetTheory.Supertasks.Peak
open Urn Masks Velleman Hotel Classical

def left_l : Plan := Nat.rec 0 fun n x => x+(n+1)+(n+1)
def peak_l (n : Nat) := left_l n+(n+1)

theoremₛ split_l (n : Nat) : left_l (n+1) = peak_l n+(n+1) := rfl
theoremₛ first_l (n : Nat) : left_l n < peak_l n := Nat.lt_add_of_pos_right (Nat.succ_pos _)
theoremₛ last_l (n : Nat) : peak_l n < left_l (n+1) := Nat.lt_add_of_pos_right (Nat.succ_pos _)
theoremₛ starts_l : Starts_l left_l :=
  ⟨rfl,fun n => Nat.lt_trans (first_l n) (last_l n)⟩

variable {A B C D E i j k r s t u v : Nat} {P : Bits}

theoremₛ before_l (l : i < j) : peak_l i < left_l j :=
  Nat.lt_of_lt_of_le (last_l _) (starts_l.le_l l)

theoremₛ ordered_l (l : i < j) : peak_l i < peak_l j :=
  Nat.lt_trans (before_l l) (first_l _)

defₛ Three_l (A B C D E : Nat) : Bits :=
  fun x => (x < A ∨ B ≤ x ∧ x < C) ∨ D ≤ x ∧ x < E

theoremₛ three_l (A B C D E : Nat) : Pieces_l (Three_l A B C D E) 3 :=
  (two_count_l _ _ _).join_l (tail_count_l _ _)

defₛ Waiting_l (i k j : Nat) : Bits :=
  TwoPieces_l (peak_l i) (left_l k) (peak_l j)
defₛ Hold_l (i j : Nat) : Bits := Waiting_l i j j

defₛ Inside_l (i k j u v : Nat) : Bits :=
  Three_l (peak_l i) (peak_l k-u) (peak_l k+v) (left_l (k+1)) (peak_l j)

defₛ Drain_l (i j : Nat) (P : Bits) := ∃ k u v, i < k ∧ k < j ∧
  v ≤ u ∧ u ≤ v+1 ∧ u ≤ k+1 ∧ P = Inside_l i k j u v

theoremₛ insert_l (a : i < k) (b : k < j) (l : t < k+1) :
    Link_l (Drain_l i j) (Inside_l i k j t t) (Inside_l i k j (t+1) t) := by
  have y := before_l a
  have m : peak_l k = left_l k + (k+1) := rfl
  have e := split_l k
  apply add_l (i := peak_l k-(t+1))
  · unfold Inside_l Three_l
    omega
  · intro x
    unfold Inside_l Three_l
    omega
  exact ⟨k,t+1,t,a,b,by omega,by omega,l,rfl⟩

theoremₛ match_l (a : i < k) (b : k < j) (l : t < k+1) :
    Link_l (Drain_l i j) (Inside_l i k j (t+1) t) (Inside_l i k j (t+1) (t+1)) := by
  have y := before_l a
  have m : peak_l k = left_l k + (k+1) := rfl
  have e := split_l k
  apply add_l (i := peak_l k+t)
  · unfold Inside_l Three_l
    omega
  · intro x
    unfold Inside_l Three_l
    omega
  exact ⟨k,t+1,t+1,a,b,by omega,by omega,l,rfl⟩

theoremₛ drain_one_l (a : i < k) (b : k < j) :
    Link_l (Drain_l i j) (Waiting_l i (k+1) j) (Waiting_l i k j) := by
  have chain t (l : t ≤ k+1) :
      Link_l (Drain_l i j) (Inside_l i k j 0 0) (Inside_l i k j t t) := by
    induction t with
    | zero => exact stay_l _ _
    | succ t ih => exact ((ih (by omega)).then_l (insert_l a b l)).then_l (match_l a b l)
  have end1 := chain (k+1) (Nat.le_refl _)
  have eq : Inside_l i k j 0 0 = Waiting_l i (k+1) j := by
    funext x
    apply propext
    unfold Inside_l Waiting_l Three_l TwoPieces_l
    omega
  have big : left_l (k+1) ≤ peak_l j :=
    Nat.le_trans (starts_l.le_l b) (Nat.le_of_lt (first_l _))
  have eq2 : Inside_l i k j (k+1) (k+1) = Waiting_l i k j := by
    funext x
    apply propext
    have p : peak_l k = left_l k + (k+1) := rfl
    have e := split_l k
    unfold Inside_l Waiting_l Three_l TwoPieces_l
    omega
  rw [eq,eq2] at end1
  exact end1

theoremₛ drain_l (a : i < j) :
    Link_l (Drain_l i j) (Hold_l i j) (Waiting_l i (i+1) j) := by
  have more k (l : i < k) (h : k ≤ j) :
      Link_l (Drain_l i j) (Waiting_l i k j) (Waiting_l i (i+1) j) := by
    induction l with
    | refl => exact stay_l _ _
    | @step k e ih =>
      change i+1 ≤ k at e
      exact (drain_one_l e h).then_l (ih (by omega))
  exact more _ a (Nat.le_refl _)

end YesMetaZFC.SetTheory.Supertasks.Peak
