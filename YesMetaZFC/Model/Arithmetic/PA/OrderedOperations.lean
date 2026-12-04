import YesMetaZFC.Model.Arithmetic.PA.LinearOrder

/-! # 无量词归纳模型中的运算单调性

保留内部差值见证，直接消费既有分配律和结合律，不引入全局有序环实例。
-/
namespace YesMetaZFC.Model.Arithmetic.PA
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u

variable {ℳ : Structure.{0, 0, 0, u} signature_m}
variable (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m)
include hO

theorem add_le_add_left_m (p : num_l ℳ) {m n : num_l ℳ} (h : le_l m n) :
    le_l (add_l p m) (add_l p n) := by
  obtain ⟨k, h⟩ := h
  exact ⟨k, (add_assoc_m hO p m k).trans (congrArg (add_l p) h)⟩

theorem add_lt_add_left_m (p : num_l ℳ) {m n : num_l ℳ} (h : lt_l m n) :
    lt_l (add_l p m) (add_l p n) := by
  change le_l (succ_l (add_l p m)) (add_l p n)
  rw [← Q.add_succ_m (Fragment.robinson_m hO) p m]
  exact add_le_add_left_m hO p h

theorem mul_le_mul_right_m (p : num_l ℳ) {m n : num_l ℳ} (h : le_l m n) :
    le_l (mul_l m p) (mul_l n p) := by
  obtain ⟨k, h⟩ := h
  exact ⟨mul_l k p, (add_mul_m hO m k p).symm.trans (congrArg (fun m => mul_l m p) h)⟩

theorem zero_lt_m {n : num_l ℳ} (h : n ≠ zero_l ℳ) : lt_l (zero_l ℳ) n := by
  rcases Q.predecessor_m (Fragment.robinson_m hO) n with hn | ⟨m, hn⟩
  · exact False.elim (h hn)
  · rw [hn]
    exact (lt_succ_m hO).mpr (zero_le_m hO m)

theorem mul_le_mul_left_m (p : num_l ℳ) {m n : num_l ℳ} (h : le_l m n) :
    le_l (mul_l p m) (mul_l p n) := by
  rw [mul_comm_m hO p m, mul_comm_m hO p n]
  exact mul_le_mul_right_m hO p h

theorem square_le_square_m {m n : num_l ℳ} (h : le_l m n) :
    le_l (mul_l m m) (mul_l n n) :=
  le_trans_m hO (mul_le_mul_right_m hO m h) (mul_le_mul_left_m hO n h)

theorem square_succ_m (n : num_l ℳ) :
    mul_l (succ_l n) (succ_l n) = succ_l (add_l (add_l (mul_l n n) n) n) := by
  rw [Q.mul_succ_m (Fragment.robinson_m hO), succ_mul_m hO, Q.add_succ_m (Fragment.robinson_m hO)]

theorem self_le_square_m (n : num_l ℳ) : le_l n (mul_l n n) := by
  by_cases e : n = zero_l ℳ
  · subst n; rw [zero_mul_m hO]; exact le_refl_m (Fragment.robinson_m hO) _
  · have h := mul_le_mul_right_m hO n (zero_lt_m hO e)
    rw [one_mul_m hO] at h
    exact h

end YesMetaZFC.Model.Arithmetic.PA
