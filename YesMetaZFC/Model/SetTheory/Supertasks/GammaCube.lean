import YesMetaZFC.Model.SetTheory.Supertasks.GammaHit

/-! # 有限二进制词空间的计数

只算整数和。下标 n 处的更新保留其他所有坐标，
因此求和能在 n 位上逐项展开，且覆盖每个 n 位词。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma.Cube
open Urn Masks Classical

def change_l (P : Bits) (n : Nat) (b : Prop) : Bits := fun i => if i = n then b else P i

def cube_l : Nat → (Bits → Nat) → Nat
  | 0,F => F (fun _ => False)
  | n+1,F => cube_l n (fun P => F (change_l P n True) + F (change_l P n False))

variable {F G : Bits → Nat} {n a : Nat}

theoremₛ mono_l (h : ∀ P, F P ≤ G P) (n : Nat) : cube_l n F ≤ cube_l n G := by
  induction n generalizing F G with
  | zero => exact h _
  | succ n ih =>
    rw [cube_l,cube_l]
    exact ih (fun _ => Nat.add_le_add (h _) (h _))

theoremₛ cong_l (h : ∀ P, F P = G P) (n : Nat) : cube_l n F = cube_l n G :=
  congrArg (cube_l n) (funext h)

theoremₛ const_l (n a : Nat) : cube_l n (fun _ => a) = 2^n*a := by
  induction n generalizing a with
  | zero => simp [cube_l]
  | succ n ih =>
    rw [cube_l,ih,Nat.pow_succ]
    grind

theoremₛ add_l (n : Nat) (F G : Bits → Nat) :
    cube_l n (fun P => F P + G P) = cube_l n F + cube_l n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [cube_l]
    rw [← ih]
    exact cong_l (fun _ => by omega) n

theoremₛ scale_l (n a : Nat) (F : Bits → Nat) :
    cube_l n (fun P => a * F P) = a * cube_l n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [cube_l]
    rw [← ih]
    exact cong_l (fun _ => (Nat.mul_add _ _ _).symm) n

theoremₛ swap_l (n m : Nat) (f : Bits → Bits → Nat) :
    cube_l n (fun x => cube_l m (f x)) =
      cube_l m (fun y => cube_l n (fun x => f x y)) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [cube_l]
    exact (ih (fun x y => f x (change_l y m True) + f x (change_l y m False))).trans
      (cong_l (fun _ => add_l _ _ _) _)

theoremₛ average_l (h : cube_l n F ≤ 2^n*a) : ∃ P, F P ≤ a := by
  apply Classical.byContradiction
  intro no
  have b : ∀ P, a+1 ≤ F P := fun P => Nat.lt_of_not_ge fun u => no ⟨P,u⟩
  have q := Nat.le_trans (mono_l b n) h
  rw [const_l] at q
  exact Nat.not_succ_le_self a (Nat.le_of_mul_le_mul_left q (Nat.two_pow_pos _))

theoremₛ term_l (P : Bits) (loc : ∀ Q, (∀ i, i < n → (P i ↔ Q i)) → F P = F Q) :
    F P ≤ cube_l n F := by
  induction n generalizing F with
  | zero => exact Nat.le_of_eq (loc _ (fun _ h => (Nat.not_lt_zero _ h).elim))
  | succ n ih =>
    let G Q := F (change_l Q n (P n))
    have same (Q : Bits) (e : ∀ i, i < n → (P i ↔ Q i)) : F P = G Q := by
      apply loc
      intro i l
      by_cases eq : i = n
      · subst i; simp [change_l]
      · simpa [change_l,eq] using e i (by omega)
    have eq := same P (fun _ _ => Iff.rfl)
    rw [cube_l]
    refine Nat.le_trans (Nat.le_of_eq eq) (Nat.le_trans
      (ih (F := G) (fun Q u => eq.symm.trans (same Q u))) (mono_l (fun Q => ?_) n))
    by_cases t : P n
    · rw [show G Q = F (change_l Q n True) from congrArg _ (congrArg _ (eq_true t))]
      exact Nat.le_add_right _ _
    · rw [show G Q = F (change_l Q n False) from congrArg _ (congrArg _ (eq_false t))]
      exact Nat.le_add_left _ _

end YesMetaZFC.SetTheory.Supertasks.Gamma.Cube
