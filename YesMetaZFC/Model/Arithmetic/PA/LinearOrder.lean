import YesMetaZFC.Model.Arithmetic.PA.Order
import YesMetaZFC.Model.Arithmetic.ISigma1.Induction

/-! # 弱归纳模型中的内部线序

严格序的传递和反自反只需无量词归纳。全序性只对含固定数参数的有界比较公式归纳。
-/
namespace YesMetaZFC.Model.Arithmetic.PA
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u

variable {ℳ : Structure.{0, 0, 0, u} signature_m}

theorem succ_le_succ_m (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m) {m n : num_l ℳ} : le_l (succ_l m) (succ_l n) ↔ le_l m n := by
  constructor
  · rintro ⟨k, h⟩
    exact ⟨k, Q.injective_m (Fragment.robinson_m hO) ((succ_add_m hO m k).symm.trans h)⟩
  · rintro ⟨k, h⟩
    exact ⟨k, (succ_add_m hO m k).trans (congrArg succ_l h)⟩

theorem lt_succ_m (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m) {m n : num_l ℳ} : lt_l m (succ_l n) ↔ le_l m n := succ_le_succ_m hO

theorem le_succ_m (hQ : Theory.Models ℳ Logic.Arithmetic.Q.theory_m) (n : num_l ℳ) : le_l n (succ_l n) :=
  ⟨succ_l (zero_l ℳ), (Q.add_succ_m hQ n (zero_l ℳ)).trans
    (congrArg succ_l (Q.add_zero_m hQ n))⟩

theorem lt_le_m (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m) {m n : num_l ℳ} (h : lt_l m n) : le_l m n :=
  le_trans_m hO (le_succ_m (Fragment.robinson_m hO) m) h

theorem lt_trans_m (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m) {m n p : num_l ℳ} (h₁ : lt_l m n) (h₂ : lt_l n p) : lt_l m p :=
  le_trans_m hO h₁ (lt_le_m hO h₂)

theorem lt_irrefl_m (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m) (n : num_l ℳ) : ¬lt_l n n := by
  rintro ⟨k, h⟩
  have h₁ : add_l n (succ_l k) = add_l n (zero_l ℳ) :=
    (Q.add_succ_m (Fragment.robinson_m hO) n k).trans ((succ_add_m hO n k).symm.trans
      (h.trans (Q.add_zero_m (Fragment.robinson_m hO) n).symm))
  exact Q.nonzero_m (Fragment.robinson_m hO) k (add_left_cancel_m hO n h₁)

theorem not_lt_of_le_m (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m) {m n : num_l ℳ} (h : le_l n m) : ¬lt_l m n :=
  fun h₁ => lt_irrefl_m hO m (le_trans_m hO h₁ h)

theorem le_cases_m (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m) {m n : num_l ℳ} (h : le_l m n) : m = n ∨ lt_l m n := by
  obtain ⟨k, h⟩ := h
  rcases Q.predecessor_m (Fragment.robinson_m hO) k with hk | ⟨p, hk⟩
  · exact Or.inl ((Q.add_zero_m (Fragment.robinson_m hO) m).symm.trans ((congrArg (add_l m) hk.symm).trans h))
  · exact Or.inr ⟨p, (succ_add_m hO m p).trans
      ((Q.add_succ_m (Fragment.robinson_m hO) m p).symm.trans ((congrArg (add_l m) hk.symm).trans h))⟩

theorem delta_models_m (h : Theory.Models ℳ Logic.Arithmetic.PA.theory_m) : Theory.Models ℳ Logic.Arithmetic.ISigma1.delta_theory_m :=
  Fragment.of_pa_m h

/-- 固定左端 m，对“m≤n 或 n≤m”这一有界公式归纳。 -/
theorem le_total_m (hD : Theory.Models ℳ Logic.Arithmetic.ISigma1.delta_theory_m) (m n : num_l ℳ) : le_l m n ∨ le_l n m := by
  have hO := ISigma1.qf_m hD
  let s : Term signature_m [] [.num,.num] .num := .fvar (.there .here)
  let t : Term signature_m [] [.num,.num] .num := .fvar .here
  let φ := Formula.disj (le_m s t) (le_m t s)
  let η : Env ℳ [] [.num] := Env.empty.pushFree m
  have sat (v : num_l ℳ) : φ.satisfies (η.pushFree v) ↔ le_l m v ∨ le_l v m := by
    simp only [φ, Formula.satisfies, le_sat_m]; rfl
  apply Fragment.induct_m hD φ (.disj (Logic.Arithmetic.ISigma1.le_bounded_m s t) (Logic.Arithmetic.ISigma1.le_bounded_m t s)) η _ sat (Or.inr (zero_le_m hO m)) ?_ n
  intro v hv
  rcases hv with h | h
  · exact Or.inl (le_trans_m hO h (le_succ_m (Fragment.robinson_m hO) v))
  · rcases le_cases_m hO h with rfl | h
    · exact Or.inl (le_succ_m (Fragment.robinson_m hO) _)
    · exact Or.inr h

theorem le_of_not_lt_m (hD : Theory.Models ℳ Logic.Arithmetic.ISigma1.delta_theory_m) {m n : num_l ℳ} (h : ¬lt_l m n) : le_l n m := by
  rcases le_total_m hD m n with h₁ | h₁
  · rcases le_cases_m (ISigma1.qf_m hD) h₁ with h₁ | h₁
    · rw [h₁]; exact le_refl_m (Fragment.robinson_m (ISigma1.qf_m hD)) n
    · exact False.elim (h h₁)
  · exact h₁

theorem lt_ne_m (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m) {m n : num_l ℳ} (h : lt_l m n) : m ≠ n := by
  intro h₁
  exact lt_irrefl_m hO n (h₁ ▸ h)

theorem le_lt_trans_m (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m) {m n p : num_l ℳ} (h₁ : le_l m n) (h₂ : lt_l n p) : lt_l m p :=
  le_trans_m hO ((succ_le_succ_m hO).mpr h₁) h₂

theorem lt_le_trans_m (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m) {m n p : num_l ℳ} (h₁ : lt_l m n) (h₂ : le_l n p) : lt_l m p :=
  le_trans_m hO h₁ h₂

end YesMetaZFC.Model.Arithmetic.PA
