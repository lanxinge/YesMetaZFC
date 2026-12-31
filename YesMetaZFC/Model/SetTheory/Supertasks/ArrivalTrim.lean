import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalStock
import YesMetaZFC.Model.SetTheory.Supertasks.GammaHit

/-! # 每批先让出旧批次占用的名额

把新批次最前面的 k 项丢掉，无论在哪个前缀里计数，只要还有新项，
至少已经为旧批次让出 k 个位置。固定 k 项的代价由尾部估计控制。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Arrival
open Urn Masks Classical Lean.Grind
universe u

defₛ Trim_l (D : Bits) (k : Nat) : Bits := fun i => D i ∧ k ≤ tally_l D i
defₛ First_l (D : Bits) (k : Nat) : Bits := fun i => D i ∧ tally_l D i < k

variable {D P : Bits} {s k : Nat} {b : Plan}

theoremₛ trim_count_l (D : Bits) (k n : Nat) :
    tally_l (Trim_l D k) n = tally_l D n-k ∧
    tally_l (First_l D k) n = min k (tally_l D n) := by
  induction n with
  | zero => simp [tally_l]
  | succ n ih =>
    rw [tally_l,tally_l.eq_2 D,tally_l.eq_2 (First_l D k),ih.1,ih.2]
    by_cases d : D n <;> by_cases l : tally_l D n < k <;>
      simp only [Trim_l,First_l,d,l,true_and,false_and,ite_true,ite_false] <;>
      first | omega | split <;> omega

theoremₛ End_l.bound_l (h : End_l P s) (n : Nat) : tally_l P n ≤ s :=
  Gamma.short_l fun i l _ p => Nat.not_lt_of_ge l (h i p)

theoremₛ reserve_union_l (a : Reserve_l b P) (p : End_l P s)
    (h : Reserve_l b D) :
    Reserve_l b (fun i => P i ∨ Trim_l D s i) := by
  intro n
  have le := tally_cover_l (P := fun i => P i ∨ Trim_l D s i) (Q := P) (R := Trim_l D s)
    (fun _ t => t) (b n)
  rw [(trim_count_l _ _ _).1] at le
  have u := p.bound_l (b n)
  have g := h n
  have v := a n
  omega

variable {M : Type u} [IntModule M]

theoremₛ mass_split_l (a : Nat → M) (D : Bits) (k n : Nat) :
    mass_l a (Trim_l D k) n + mass_l a (First_l D k) n = mass_l a D n := by
  unfold mass_l
  rw [← total_add_l]
  apply total_eq_l
  intro i _
  by_cases d : D i <;> by_cases l : tally_l D i < k <;>
    simp only [Trim_l,First_l,d,l,true_and,false_and,ite_true,ite_false] <;> grind

theoremₛ mass_union_l (a : Nat → M) (disj : ∀ i, P i → ¬ D i) (n : Nat) :
    mass_l a (fun i => P i ∨ D i) n = mass_l a P n + mass_l a D n := by
  unfold mass_l
  rw [← total_add_l]
  apply total_eq_l
  intro i _
  have := disj i
  by_cases x : P i <;> by_cases y : D i <;>
    simp only [x,y,true_or,false_or,ite_true,ite_false] <;> grind

end YesMetaZFC.SetTheory.Supertasks.Arrival
