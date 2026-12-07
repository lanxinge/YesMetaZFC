import Init.Data.Nat.Sqrt.Lemmas
import Lean.Elab.Tactic.Omega

/-! # 平方分层配对的可计算宿主接口

与算术图使用同一约定；不使用一阶完备性调度中的二进制配对。
-/
namespace YesMetaZFC.Logic.Arithmetic.NatPairing
set_option autoImplicit false

noncomputable def pair_l (m n : Nat) : Nat := if m < n then n * n + m else m * m + m + n

theorem pair_le (a b : Nat) : a ≤ pair_l a b ∧ b ≤ pair_l a b := by
  have h := Nat.le_mul_self (n := a)
  have k := Nat.le_mul_self (n := b)
  unfold pair_l
  split <;> omega

noncomputable def unpair_l (n : Nat) : Nat × Nat :=
  let s := n.sqrt
  if n - s * s < s then (n - s * s, s) else (s, n - s * s - s)

theorem pair_unpair_l (n : Nat) : pair_l (unpair_l n).1 (unpair_l n).2 = n := by
  have h₀ := Nat.sqrt_le n
  have h₁ := Nat.lt_succ_sqrt n
  have h₂ : (n.sqrt + 1) * (n.sqrt + 1) = n.sqrt * n.sqrt + n.sqrt + n.sqrt + 1 := by
    simp [Nat.add_mul, Nat.mul_add, Nat.add_assoc]
  change n < (n.sqrt + 1) * (n.sqrt + 1) at h₁
  rw [h₂] at h₁
  by_cases h : n - n.sqrt * n.sqrt < n.sqrt
  · simp only [unpair_l, ite_eq_left h, pair_l]
    omega
  · simp only [unpair_l, ite_eq_right h, pair_l]
    have h₃ : ¬n.sqrt < n - n.sqrt * n.sqrt - n.sqrt := by omega
    rw [ite_eq_right h₃]
    omega

/-- 两个相邻平方之间的区间唯一确定配对所在的层。 -/
theorem unpair_pair_l (a b : Nat) : unpair_l (pair_l a b) = (a, b) := by
  have layer {k n : Nat} (lo : k*k ≤ n) (hi : n < (k+1)*(k+1)) : n.sqrt = k := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro h
      have e := Nat.succ_le_of_lt h
      exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul e e) (Nat.sqrt_le n))) hi
    · apply Nat.le_of_not_gt
      intro h
      have e := Nat.succ_le_of_lt h
      exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul e e) lo)) (Nat.lt_succ_sqrt n)
  by_cases h : a < b
  · have hi : b*b+a < (b+1)*(b+1) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    rw [pair_l, ite_eq_left h, unpair_l, layer (by omega) hi]
    simp [h]
  · have hi : a*a+a+b < (a+1)*(a+1) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    rw [pair_l, ite_eq_right h, unpair_l, layer (by omega) hi]
    have e : a*a+a+b-a*a = a+b := by omega
    simp [e, show ¬a+b<a by omega]

end YesMetaZFC.Logic.Arithmetic.NatPairing
