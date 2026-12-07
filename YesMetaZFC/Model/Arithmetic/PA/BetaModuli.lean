import YesMetaZFC.Logic.Arithmetic.Modular
import YesMetaZFC.Model.Arithmetic.PA.OrderedOperations
import YesMetaZFC.Tactic.ObtainDep
import YesMetaZFC.Model.Arithmetic.PA.Beta
import YesMetaZFC.Model.Arithmetic.PA.Divisibility

section _merged_0_Modular
/-! # PA 模型中的正模逆与无减法贝祖等式

所有差值通过内部加法见证取得；多项式重排只消费已证加乘规律。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.Modular
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
variable {ℳ : Structure.{0, 0, 0, u} signature_m}
local infixl:65 " +ₐ " => add_l
local infixl:70 " *ₐ " => mul_l
local notation "𝟙" => succ_l (zero_l ℳ)

noncomputable def inverse_l (a m : num_l ℳ) : Prop := ∃ u k, a *ₐ u = 𝟙 +ₐ k *ₐ m

theorem inverse_sat_m {Γ Δ : SortContext signature_m} (η : Env ℳ Γ Δ)
    (a m : Term signature_m Γ Δ .num) :
    (Logic.Arithmetic.Modular.inverse_m a m).satisfies η ↔ inverse_l (a.eval η) (m.eval η) := by
  simp only [Logic.Arithmetic.Modular.inverse_m, Formula.satisfies,
    add_m, mul_m, Term.eval, Arguments.eval, Term.eval_weakenBound]
  rfl

variable (hPA : Theory.Models ℳ Logic.Arithmetic.PA.theory_m)
include hPA

private theorem add_left_comm_m (a b c : num_l ℳ) : a +ₐ (b +ₐ c) = b +ₐ (a +ₐ c) := by
  rw [← add_assoc_m (PA.qf_models_m hPA), add_comm_m (PA.qf_models_m hPA) a b, add_assoc_m (PA.qf_models_m hPA)]

private theorem mul_left_comm_m (a b c : num_l ℳ) : a *ₐ (b *ₐ c) = b *ₐ (a *ₐ c) := by
  rw [← mul_assoc_m (PA.qf_models_m hPA), mul_comm_m (PA.qf_models_m hPA) a b, mul_assoc_m (PA.qf_models_m hPA)]

theorem one_m (m : num_l ℳ) : inverse_l 𝟙 m := by
  refine ⟨𝟙, zero_l ℳ, ?_⟩
  rw [one_mul_m (PA.qf_models_m hPA), zero_mul_m (PA.qf_models_m hPA), Q.add_zero_m (q_models_m hPA)]

theorem mul_m {a b m : num_l ℳ} (ha : inverse_l a m) (hb : inverse_l b m) :
    inverse_l (a *ₐ b) m := by
  obtain_dep ⟨u, k, hu⟩ := ha
  obtain_dep ⟨v, l, hv⟩ := hb
  refine ⟨u *ₐ v, (k +ₐ l) +ₐ (k *ₐ l) *ₐ m, ?_⟩
  calc
    (a *ₐ b) *ₐ (u *ₐ v) = (a *ₐ u) *ₐ (b *ₐ v) := by
      simp only [mul_assoc_m (PA.qf_models_m hPA), mul_left_comm_m hPA]
    _ = (𝟙 +ₐ k *ₐ m) *ₐ (𝟙 +ₐ l *ₐ m) := congr (congrArg mul_l hu) hv
    _ = 𝟙 +ₐ ((k +ₐ l) +ₐ (k *ₐ l) *ₐ m) *ₐ m := by
      simp only [mul_add_m (PA.qf_models_m hPA), add_mul_m (PA.qf_models_m hPA), one_mul_m (PA.qf_models_m hPA), mul_one_m (PA.qf_models_m hPA),
        add_assoc_m (PA.qf_models_m hPA), add_comm_m (PA.qf_models_m hPA), add_left_comm_m hPA,
        mul_assoc_m (PA.qf_models_m hPA), mul_comm_m (PA.qf_models_m hPA), mul_left_comm_m hPA]

/-- 从 A*a+1=D*m 构造正逆；m>1 保证所需差值存在。 -/
theorem of_bezout_m {a A D m : num_l ℳ}
    (h : A *ₐ a +ₐ 𝟙 = D *ₐ m) (hD : lt_l (zero_l ℳ) D) (hm : lt_l 𝟙 m) :
    inverse_l a m := by
  have hQ := q_models_m hPA
  obtain_dep ⟨s, hs⟩ := lt_le_m (PA.qf_models_m hPA) hm
  have h₂ : le_l (𝟙 +ₐ 𝟙) m := by
    rw [Q.add_succ_m hQ, Q.add_zero_m hQ]
    exact hm
  have hle : le_l (D +ₐ 𝟙) (D *ₐ m) := by
    apply le_trans_m (PA.qf_models_m hPA) (add_le_add_left_m (PA.qf_models_m hPA) D hD)
    have h₁ := mul_le_mul_left_m (PA.qf_models_m hPA) D h₂
    simpa only [mul_add_m (PA.qf_models_m hPA), mul_one_m (PA.qf_models_m hPA)] using h₁
  obtain_dep ⟨k, hk⟩ := hle
  have ha : a *ₐ A = D +ₐ k := by
    apply add_right_cancel_m (PA.qf_models_m hPA) 𝟙
    calc
      a *ₐ A +ₐ 𝟙 = D *ₐ m := (congrArg (fun x => x +ₐ 𝟙) (mul_comm_m (PA.qf_models_m hPA) a A)).trans h
      _ = (D +ₐ k) +ₐ 𝟙 := hk.symm.trans (by
        simp only [add_assoc_m (PA.qf_models_m hPA), add_comm_m (PA.qf_models_m hPA)])
  have hD₁ : 𝟙 +ₐ k = D *ₐ s := by
    apply add_left_cancel_m (PA.qf_models_m hPA) D
    calc
      D +ₐ (𝟙 +ₐ k) = D *ₐ m := (add_assoc_m (PA.qf_models_m hPA) D 𝟙 k).symm.trans hk
      _ = D +ₐ D *ₐ s := by rw [← hs, mul_add_m (PA.qf_models_m hPA), mul_one_m (PA.qf_models_m hPA)]
  refine ⟨A *ₐ s, k, ?_⟩
  calc
    a *ₐ (A *ₐ s) = (D +ₐ k) *ₐ s := (mul_assoc_m (PA.qf_models_m hPA) a A s).symm.trans (congrArg (fun x => x *ₐ s) ha)
    _ = (𝟙 +ₐ k) +ₐ k *ₐ s := by rw [add_mul_m (PA.qf_models_m hPA), ← hD₁]
    _ = 𝟙 +ₐ k *ₐ m := by rw [← hs, mul_add_m (PA.qf_models_m hPA), mul_one_m (PA.qf_models_m hPA), add_assoc_m (PA.qf_models_m hPA)]

/-- q=p+d 且 c=d*e 时，特殊模数之间的无减法贝祖恒等式。 -/
theorem modulus_identity_m (p d e : num_l ℳ) :
    ((p +ₐ d) *ₐ (p +ₐ d) *ₐ e) *ₐ (𝟙 +ₐ p *ₐ (d *ₐ e)) +ₐ 𝟙 =
      (p *ₐ (p +ₐ d) *ₐ e +ₐ 𝟙) *ₐ (𝟙 +ₐ (p +ₐ d) *ₐ (d *ₐ e)) := by
  simp only [mul_add_m (PA.qf_models_m hPA), add_mul_m (PA.qf_models_m hPA), one_mul_m (PA.qf_models_m hPA), mul_one_m (PA.qf_models_m hPA),
    add_assoc_m (PA.qf_models_m hPA), add_comm_m (PA.qf_models_m hPA), add_left_comm_m hPA,
    mul_assoc_m (PA.qf_models_m hPA), mul_comm_m (PA.qf_models_m hPA), mul_left_comm_m hPA]

/-- 可逆增量允许指定一个新余数；旧模数若整除 M，则其余数保持不变。 -/
theorem adjust_m {M m : num_l ℳ} (hM : inverse_l M m) (hm : lt_l (zero_l ℳ) m)
    (b a : num_l ℳ) : ∃ t q, q *ₐ m +ₐ a = b +ₐ M *ₐ t := by
  obtain_dep ⟨u, k, hu⟩ := hM
  obtain_dep ⟨s, hs⟩ := hm
  rcases le_total_m (PA.delta_models_m hPA) b a with hba | hab
  · obtain_dep ⟨w, hw⟩ := hba
    refine ⟨u *ₐ w, k *ₐ w, ?_⟩
    calc
      (k *ₐ w) *ₐ m +ₐ a = b +ₐ (𝟙 +ₐ k *ₐ m) *ₐ w := by
        rw [← hw]
        simp only [add_mul_m (PA.qf_models_m hPA), one_mul_m (PA.qf_models_m hPA),
          add_assoc_m (PA.qf_models_m hPA), add_comm_m (PA.qf_models_m hPA),
          mul_assoc_m (PA.qf_models_m hPA), mul_comm_m (PA.qf_models_m hPA), mul_left_comm_m hPA]
      _ = b +ₐ M *ₐ (u *ₐ w) := by rw [← hu, mul_assoc_m (PA.qf_models_m hPA)]
  · obtain_dep ⟨w, hw⟩ := hab
    refine ⟨(u *ₐ w) *ₐ s, w +ₐ (k *ₐ w) *ₐ s, ?_⟩
    calc
      (w +ₐ (k *ₐ w) *ₐ s) *ₐ m +ₐ a = (a +ₐ w) +ₐ (𝟙 +ₐ k *ₐ m) *ₐ (w *ₐ s) := by
        rw [← hs]
        simp only [mul_add_m (PA.qf_models_m hPA), add_mul_m (PA.qf_models_m hPA), one_mul_m (PA.qf_models_m hPA), mul_one_m (PA.qf_models_m hPA),
          add_assoc_m (PA.qf_models_m hPA), add_comm_m (PA.qf_models_m hPA), add_left_comm_m hPA,
          mul_assoc_m (PA.qf_models_m hPA), mul_comm_m (PA.qf_models_m hPA)]
      _ = b +ₐ M *ₐ ((u *ₐ w) *ₐ s) := by rw [hw, ← hu]; simp only [mul_assoc_m (PA.qf_models_m hPA)]

end YesMetaZFC.Model.Arithmetic.PA.Modular
end _merged_0_Modular

section _merged_1_BetaModuli
/-! # β 特殊模数之间的可逆性

共同倍数 c 吸收下标差 j-i。直接构造无减法贝祖等式，不引用宿主 gcd 或 CRT。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.Beta
open Logic FirstOrder Logic.Arithmetic Model.Arithmetic.Divisibility
set_option autoImplicit false
universe u
variable {ℳ : Structure.{0, 0, 0, u} signature_m}
variable (hPA : Theory.Models ℳ Logic.Arithmetic.PA.theory_m)
include hPA

/-- 每个模数严格超过参数 c，包括 c=0。 -/
theorem parameter_lt_m (c i : num_l ℳ) : lt_l c (modulus_l c i) := by
  apply (lt_succ_m (PA.qf_models_m hPA)).mpr
  have h := mul_le_mul_right_m (PA.qf_models_m hPA) c ((succ_le_succ_m (PA.qf_models_m hPA)).mpr (zero_le_m (PA.qf_models_m hPA) i))
  simpa only [one_mul_m (PA.qf_models_m hPA)] using h

theorem inverse_m {n c i j : num_l ℳ} (hc : common_l n c)
    (hij : lt_l i j) (hjn : le_l j n) : Modular.inverse_l (modulus_l c i) (modulus_l c j) := by
  have hQ := q_models_m hPA
  obtain_dep ⟨d, hd⟩ := lt_le_m (PA.qf_models_m hPA) hij
  have hd₀ : lt_l (zero_l ℳ) d := by
    apply zero_lt_m (PA.qf_models_m hPA)
    intro h
    rw [h, Q.add_zero_m hQ] at hd
    exact lt_ne_m (PA.qf_models_m hPA) hij hd
  have hdj : le_l d j := ⟨i, (add_comm_m (PA.qf_models_m hPA) d i).trans hd⟩
  obtain_dep ⟨e, he⟩ := hc.2 d hd₀ (le_trans_m (PA.qf_models_m hPA) hdj hjn)
  have hq : succ_l j = add_l (succ_l i) d :=
    (congrArg succ_l hd).symm.trans (succ_add_m (PA.qf_models_m hPA) i d).symm
  have h₁ (x : num_l ℳ) : add_l (succ_l (zero_l ℳ)) x = succ_l x :=
    (succ_add_m (PA.qf_models_m hPA) (zero_l ℳ) x).trans (congrArg succ_l (zero_add_m (PA.qf_models_m hPA) x))
  have hcore : add_l
      (mul_l (mul_l (mul_l (succ_l j) (succ_l j)) e) (modulus_l c i)) (succ_l (zero_l ℳ)) =
      mul_l (add_l (mul_l (mul_l (succ_l i) (succ_l j)) e) (succ_l (zero_l ℳ))) (modulus_l c j) := by
    have h := Modular.modulus_identity_m hPA (succ_l i) d e
    rw [← hq, he] at h
    simpa only [h₁, modulus_l] using h
  apply Modular.of_bezout_m hPA hcore
  · rw [Q.add_succ_m hQ, Q.add_zero_m hQ]
    exact (lt_succ_m (PA.qf_models_m hPA)).mpr (zero_le_m (PA.qf_models_m hPA) _)
  · apply (lt_succ_m (PA.qf_models_m hPA)).mpr
    have h := mul_le_mul_right_m (PA.qf_models_m hPA) c ((succ_le_succ_m (PA.qf_models_m hPA)).mpr (zero_le_m (PA.qf_models_m hPA) j))
    rw [one_mul_m (PA.qf_models_m hPA)] at h
    exact le_trans_m (PA.qf_models_m hPA) hc.1 h

end YesMetaZFC.Model.Arithmetic.PA.Beta
end _merged_1_BetaModuli
