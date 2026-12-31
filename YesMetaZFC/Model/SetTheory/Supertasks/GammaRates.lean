import YesMetaZFC.Model.SetTheory.Supertasks.GammaList

/-! # 坏词比例的指数界所需的整数估计

用两种权重 t+1、t+3，随机位的平均权重为 t+2。
每 2(t+1) 位最多有 t 位相同，会使权重相对均值指数增长。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma.Rates

/-- 等价于 (1-1/A)^t ≥ 1-t/A，其中 A=B+1。 -/
theoremₛ bernoulli_l {A B : Nat} (e : A = B+1) (t : Nat) :
    A^t * A ≤ B^t * A + t*A^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := Nat.mul_le_mul_right A ih
    have le := Nat.pow_le_pow_left (show B ≤ A by omega) t
    have x : (B^t * A) * A = B^(t+1) * A + B^t * A := by
      rw [Nat.pow_succ,e]
      grind
    rw [Nat.add_mul,x] at h
    rw [Nat.pow_succ A,Nat.succ_mul t]
    rw [Nat.mul_assoc t] at h
    have r := Nat.mul_le_mul_right A le
    omega

theoremₛ gain_l (t : Nat) :
    (t+2)^(2*(t+1)) < (t+1)^t * (t+3)^(t+2) := by
  let A := (t+2)^2
  let B := (t+1)*(t+3)
  let C := (t+3)^2
  have pos : 0 < A := Nat.pow_pos (by omega)
  have e : A = B+1 := by unfold A B; rw [Nat.pow_two]; grind
  have gap : A*A+t*C < A*C := by
    unfold A C
    simp only [Nat.pow_two]
    grind
  have l := Nat.mul_lt_mul_of_pos_left gap (Nat.pow_pos (n := t) pos)
  have h := Nat.mul_le_mul_right C (bernoulli_l e t)
  have u : (A^t * A)*A + t*A^t*C < (A^t*A)*C := by
    rw [Nat.mul_add] at l
    rw [Nat.mul_assoc (A^t) A A,Nat.mul_comm t (A^t),Nat.mul_assoc (A^t) t C,
      Nat.mul_assoc (A^t) A C]
    exact l
  rw [Nat.add_mul] at h
  have g : (A^t * A)*A < B^t*A*C := by omega
  rw [Nat.mul_assoc (B^t) A C,Nat.mul_comm A C,← Nat.mul_assoc] at g
  have v := Nat.lt_of_mul_lt_mul_right g
  rw [Nat.pow_mul,Nat.pow_succ _ t,Nat.pow_add _ t 2,← Nat.mul_assoc,← Nat.mul_pow]
  exact v

theoremₛ ratio_l {A B : Nat} (p : 0 < A) (l : A < B) :
    ∃ k : Nat, 0 < k ∧ 8*A^k ≤ B^k := by
  have bound k : (A+k)*A^k ≤ B^k*A := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := Nat.mul_le_mul_right B ih
      have d := Nat.mul_le_mul_left ((A+k)*A^k) l
      rw [Nat.pow_succ B,Nat.mul_assoc (B^k),Nat.mul_comm B A,← Nat.mul_assoc]
      apply Nat.le_trans _ h
      apply Nat.le_trans _ d
      rw [Nat.pow_succ A]
      have a := Nat.mul_le_mul_right (A^k) (show A ≤ A+k by omega)
      rw [show A+(k+1) = A+k+1 by omega,Nat.succ_mul (A+k),Nat.mul_add _ A 1,Nat.mul_one,
        ← Nat.mul_assoc,Nat.mul_comm (A^k) A]
      exact Nat.add_le_add_left a _
  refine ⟨7*A,by omega,Nat.le_of_mul_le_mul_right ?_ p⟩
  have eq : 8*A^(7*A)*A = (A+7*A)*A^(7*A) := by grind
  rw [eq]
  exact bound _

end YesMetaZFC.SetTheory.Supertasks.Gamma.Rates
