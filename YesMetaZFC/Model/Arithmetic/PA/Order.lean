import YesMetaZFC.Model.Arithmetic.Order
import YesMetaZFC.Model.Arithmetic.PA.Cancellation

/-! # 任意 PA 模型中的内部偏序

存在见证遍历模型全数域。只组合已验证的运算规律，不添加宿主序类型类。
-/
namespace YesMetaZFC.Model.Arithmetic.PA
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u

variable {ℳ : Structure.{0, 0, 0, u} signature_m}

theorem le_refl_m (hQ : Theory.Models ℳ Logic.Arithmetic.Q.theory_m) (n : num_l ℳ) : le_l n n :=
  ⟨zero_l ℳ, Q.add_zero_m hQ n⟩

theorem zero_le_m (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m) (n : num_l ℳ) : le_l (zero_l ℳ) n := ⟨n, zero_add_m hO n⟩

theorem le_trans_m (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m) {m n p : num_l ℳ} (h₁ : le_l m n) (h₂ : le_l n p) : le_l m p := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨add_l a b, (add_assoc_m hO m a b).symm.trans
    ((congrArg (fun n => add_l n b) ha).trans hb)⟩

theorem le_antisymm_m (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m) {m n : num_l ℳ} (h₁ : le_l m n) (h₂ : le_l n m) : m = n := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have h : add_l a b = zero_l ℳ := add_left_cancel_m hO m
    ((add_assoc_m hO m a b).symm.trans ((congrArg (fun n => add_l n b) ha).trans
      (hb.trans (Q.add_zero_m (Fragment.robinson_m hO) m).symm)))
  have ha₀ := add_eq_zero_left_m hO h
  exact (Q.add_zero_m (Fragment.robinson_m hO) m).symm.trans
    ((congrArg (add_l m) ha₀.symm).trans ha)

end YesMetaZFC.Model.Arithmetic.PA
