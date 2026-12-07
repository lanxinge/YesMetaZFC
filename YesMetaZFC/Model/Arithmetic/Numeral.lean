import YesMetaZFC.Model.Arithmetic.PA.LinearOrder
import YesMetaZFC.Model.Arithmetic.Pairing
import YesMetaZFC.Logic.Arithmetic.NatPairing

/-! # 任意 PA 模型中的标准数码嵌入

只给定外部自然数产生有限后继链；不声称这些数码穷尽模型数域。
-/
namespace YesMetaZFC.Model.Arithmetic.Numeral
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
variable {ℳ : Structure.{0, 0, 0, u} signature_m}

noncomputable def value_l : Nat → num_l ℳ
  | 0 => zero_l ℳ
  | n + 1 => succ_l (value_l n)

/-- 标准初段由外部自然数索引的数码组成。 -/
noncomputable def Std_d (a : num_l ℳ) : Prop := ∃ k, a = value_l k

theorem eval_m {Γ Δ : SortContext signature_m} (η : Env ℳ Γ Δ) (n : Nat) :
    (numeral_m n).eval η = value_l n := by
  induction n with
  | zero => rfl
  | succ n h => exact congrArg succ_l h

section
variable (hQ : Theory.Models ℳ Logic.Arithmetic.Q.theory_m)
include hQ

theorem injective_m {m n : Nat} (h : value_l (ℳ := ℳ) m = value_l n) : m = n := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ n => exact False.elim (Q.nonzero_m hQ _ h.symm)
  | succ m ih =>
      cases n with
      | zero => exact False.elim (Q.nonzero_m hQ _ h)
      | succ n => exact congrArg Nat.succ (ih (Q.injective_m hQ h))

theorem add_m (m n : Nat) : add_l (value_l (ℳ := ℳ) m) (value_l n) = value_l (m + n) := by
  induction n with
  | zero => exact Q.add_zero_m hQ _
  | succ n ih => exact (Q.add_succ_m hQ _ _).trans (congrArg succ_l ih)

theorem mul_m (m n : Nat) : mul_l (value_l (ℳ := ℳ) m) (value_l n) = value_l (m * n) := by
  induction n with
  | zero => exact Q.mul_zero_m hQ _
  | succ n ih =>
    exact (Q.mul_succ_m hQ _ _).trans
      ((congrArg (fun x => add_l x (value_l m)) ih).trans (add_m hQ _ _))

end

variable (hPA : Theory.Models ℳ Logic.Arithmetic.PA.theory_m)
include hPA

theorem le_of_le_m {m n : Nat} (h : m ≤ n) : le_l (value_l (ℳ := ℳ) m) (value_l n) := by
  refine ⟨value_l (n - m), ?_⟩
  rw [add_m (PA.q_models_m hPA), Nat.add_sub_of_le h]

theorem lt_m (m n : Nat) : lt_l (value_l (ℳ := ℳ) m) (value_l n) ↔ m < n := by
  constructor
  · intro h
    by_cases hmn : m < n
    · exact hmn
    · exact False.elim (PA.not_lt_of_le_m (PA.qf_models_m hPA) (le_of_le_m hPA (Nat.le_of_not_gt hmn)) h)
  · intro h
    exact le_of_le_m hPA h

/-- 一个标准数码下方的内部点恰好是更早的标准数码。 -/
theorem lt_value_m {a : num_l ℳ} (k : Nat) :
    lt_l a (value_l k) ↔ ∃ j : Fin k, a = value_l j.val := by
  refine ⟨?_, fun ⟨j, e⟩ => e.symm ▸ (lt_m hPA j.val k).mpr j.isLt⟩
  induction k with
  | zero => exact fun h => (PA.not_lt_of_le_m (PA.qf_models_m hPA) (PA.zero_le_m (PA.qf_models_m hPA) a) h).elim
  | succ k ih =>
    intro h
    rcases PA.le_cases_m (PA.qf_models_m hPA) ((PA.lt_succ_m (PA.qf_models_m hPA)).mp h) with e | h
    · exact ⟨Fin.last k, e⟩
    · obtain ⟨j, e⟩ := ih h
      exact ⟨j.castSucc, e⟩

/-- 标准闭初段的元素仍由有限数码穷尽。 -/
theorem le_value_m {a : num_l ℳ} (k : Nat) :
    le_l a (value_l k) ↔ ∃ j : Fin (k+1), a = value_l j.val :=
  (PA.lt_succ_m (PA.qf_models_m hPA)).symm.trans (lt_value_m hPA (k+1))

/-- 任一非标准点严格高于每个标准数码。 -/
theorem lt_nonstd_m {a : num_l ℳ} (h : ¬ Std_d a) (k : Nat) : lt_l (value_l k) a := by
  have n : ¬ lt_l a (value_l k) := fun e => by
    obtain ⟨j, e⟩ := (lt_value_m hPA k).mp e
    exact h ⟨j.val, e⟩
  exact (PA.le_cases_m (PA.qf_models_m hPA) (PA.le_of_not_lt_m (PA.delta_models_m hPA) n)).resolve_left (fun e => h ⟨k, e.symm⟩)

theorem pair_m (m n : Nat) : Pairing.graph_l (value_l (ℳ := ℳ) m) (value_l n)
    (value_l (NatPairing.pair_l m n)) := by
  by_cases h : m < n
  · apply (Pairing.of_lt_m ((lt_m hPA m n).mpr h)).mpr
    simp only [NatPairing.pair_l, ite_eq_left h, mul_m (PA.q_models_m hPA), add_m (PA.q_models_m hPA)]
  · apply (Pairing.of_not_lt_m (fun h₁ => h ((lt_m hPA m n).mp h₁))).mpr
    simp only [NatPairing.pair_l, ite_eq_right h, mul_m (PA.q_models_m hPA), add_m (PA.q_models_m hPA)]

end YesMetaZFC.Model.Arithmetic.Numeral
