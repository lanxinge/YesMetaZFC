import YesMetaZFC.Model.SetTheory.Supertasks.MaskCover

/-! # 在同一自然数轴上安排所有精度的比较

第 k 个区间的右端为 2^L(k)，L(k) = k + L(⌊k/2⌋)。
k = 2^t(2j+1) 时，左端恰为右端的 1/2^(t+1)。
每个固定 t 用到的指数仍至多是 j 的线性函数。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma

def height_l : Nat → Nat
  | 0 => 0
  | n+1 => (n+1) + height_l ((n+1)/2)
termination_by n => n
decreasing_by omega

theoremₛ height_eq_l (n : Nat) : height_l n = n + height_l (n/2) := by
  cases n <;> rw [height_l] <;> rfl

theoremₛ height_bounds_l (n : Nat) : n ≤ height_l n ∧ height_l n ≤ 2*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n = 0
    · subst n; rw [height_l]; omega
    have h := ih (n/2) (by omega)
    rw [height_eq_l n]
    omega

theoremₛ height_step_l (n : Nat) : height_l n < height_l (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [height_eq_l n,height_eq_l (n+1)]
    by_cases e : (n+1)/2 = n/2
    · rw [e]; omega
    have h := ih (n/2) (by omega)
    rw [show (n+1)/2 = n/2+1 by omega]
    omega

theoremₛ height_le_l {a b} (h : a ≤ b) : height_l a ≤ height_l b := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | l
    · exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (height_step_l _))

def row_l (t j : Nat) := 2^t * (2*j+1)
def stop_l (k : Nat) := 2 ^ height_l k

theoremₛ row_succ_l (t j : Nat) : row_l (t+1) j = 2*row_l t j := by
  simp only [row_l,Nat.pow_succ,Nat.mul_comm (2^t) 2,Nat.mul_assoc]

theoremₛ row_large_l (t j : Nat) : j < row_l t j := by
  have h := Nat.mul_le_mul_right (2*j+1) (Nat.two_pow_pos t)
  unfold row_l
  omega

theoremₛ row_unique_l {t j s i} (h : row_l t j = row_l s i) : t = s ∧ j = i := by
  induction t generalizing s with
  | zero =>
    cases s with
    | zero => simp [row_l] at h; omega
    | succ s => rw [row_succ_l] at h; simp only [row_l,Nat.pow_zero,Nat.one_mul] at h; omega
  | succ t ih =>
    rw [row_succ_l] at h
    cases s with
    | zero => simp only [row_l,Nat.pow_zero,Nat.one_mul] at h; omega
    | succ s =>
      rw [row_succ_l] at h
      obtain ⟨rfl,rfl⟩ := ih (s := s) (by omega)
      exact ⟨rfl,rfl⟩

theoremₛ height_row_l (t j : Nat) :
    height_l (row_l t j) = (t+1) + height_l (row_l t j-1) := by
  induction t with
  | zero =>
    rw [height_eq_l (row_l 0 j),height_eq_l (row_l 0 j-1)]
    simp only [row_l,Nat.pow_zero,Nat.one_mul]
    rw [show (2*j+1)/2 = (2*j+1-1)/2 by omega]
    omega
  | succ t ih =>
    have l := row_large_l t j
    rw [row_succ_l,height_eq_l (2*row_l t j),height_eq_l (2*row_l t j-1)]
    rw [show 2*row_l t j/2 = row_l t j by omega,
      show (2*row_l t j-1)/2 = row_l t j-1 by omega]
    omega

theoremₛ stop_ratio_l (t j : Nat) :
    stop_l (row_l t j) = 2^(t+1) * stop_l (row_l t j-1) := by
  unfold stop_l
  rw [height_row_l,Nat.pow_add]

theoremₛ stop_le_l {a b} (h : a ≤ b) : stop_l a ≤ stop_l b :=
  Nat.pow_le_pow_right (by decide) (height_le_l h)

theoremₛ stop_large_l (k : Nat) : k < stop_l k :=
  Nat.lt_of_le_of_lt (height_bounds_l k).1 Nat.lt_two_pow_self

theoremₛ stop_row_le_l (t : Nat) {j} (l : 0 < j) :
    stop_l (row_l t j) ≤ 2^(2^(t+3)*j) := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply Nat.le_trans (height_bounds_l _).2
  rw [row_l,Nat.pow_add,show 2^3 = 8 by decide,
    ← Nat.mul_assoc,Nat.mul_comm 2 (2^t),Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end YesMetaZFC.SetTheory.Supertasks.Gamma
