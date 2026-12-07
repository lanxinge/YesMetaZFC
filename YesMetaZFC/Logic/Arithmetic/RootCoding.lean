import Init.Data.Nat.Coprime
import YesMetaZFC.Logic.Arithmetic.PrimitiveRecursive.Finite
import YesMetaZFC.Tactic.ObtainDep

/-! # 用标准幂根记录任意有限位串

取两两互素的次数 dᵢ，并用 2 的幂作为编码。存在 dᵢ 次幂根，恰好表示 dᵢ 整除指数。
-/
namespace YesMetaZFC.Logic.Arithmetic.RootCoding
open PrimitiveRecursive
set_option autoImplicit false

private noncomputable def product_l : Nat → Nat
  | 0 => 1
  | n+1 => let a := product_l n; a * (a+1)

/-- 每项比此前所有项之积恰好多 1，从而与此前每项互素。 -/
noncomputable def degree_l (n : Nat) : Nat := product_l n + 1

private theorem product_pos_l (n : Nat) : 0 < product_l n := by
  induction n with
  | zero => decide
  | succ n h => exact Nat.mul_pos h (Nat.succ_pos _)

theorem degree_gt_l (n : Nat) : 1 < degree_l n := Nat.succ_lt_succ (product_pos_l n)

theorem degree_prim_m {f : Nat → Nat} (hf : primitive_l f) : primitive_l (fun x => degree_l (f x)) := by
  let step (x : Nat) := snd_l (snd_l x) * (snd_l (snd_l x)+1)
  have p : primitive_l (fun x => snd_l (snd_l x)) := primitive_l.snd_m .right
  have hs : primitive_l step := p.mul_m p.next_m
  have e (n : Nat) : run_l (fun _ => 1) step 0 n = product_l n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [run_l, step, snd_pair_l, ih, product_l]
  unfold degree_l
  exact primitive_l.next_m (by
    simpa only [e] using primitive_l.fold_m (primitive_l.const_m 1) hs .zero hf)

private theorem coprime_next_m {p a : Nat} (h : a ∣ p) : Nat.Coprime a (p+1) := by
  apply Nat.eq_one_of_dvd_one
  have e := Nat.dvd_sub (Nat.gcd_dvd_right a (p+1)) (Nat.dvd_trans (Nat.gcd_dvd_left a (p+1)) h)
  simpa only [Nat.add_sub_cancel_left] using e

private theorem degree_dvd_m {i n : Nat} (h : i < n) : degree_l i ∣ product_l n := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · exact Nat.dvd_mul_right_of_dvd (ih h) _
    · exact Nat.dvd_mul_left _ _

/-- 以被选中的次数之积作为指数。没有选中的次数与该积互素。 -/
private theorem exponent_m (P : Nat → Prop) (n : Nat) :
    ∃ a, a ∣ product_l n ∧ ∀ i < n, (P i → degree_l i ∣ a) ∧ (¬ P i → Nat.Coprime (degree_l i) a) := by
  classical
  induction n with
  | zero => exact ⟨1, Nat.one_dvd _, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain_dep ⟨a, ha, hs⟩ := ih
    by_cases hn : P n
    · refine ⟨a * degree_l n, Nat.mul_dvd_mul ha (Nat.dvd_refl _), fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact ⟨fun pi => Nat.dvd_mul_right_of_dvd ((hs i hi).1 pi) _, fun ni =>
          Nat.coprime_mul_iff_right.mpr ⟨(hs i hi).2 ni, coprime_next_m (degree_dvd_m hi)⟩⟩
      · exact ⟨fun _ => Nat.dvd_mul_left _ _, fun nn => (nn hn).elim⟩
    · refine ⟨a, Nat.dvd_mul_right_of_dvd ha _, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact hs i hi
      · exact ⟨fun pn => (hn pn).elim, fun _ => (coprime_next_m ha).symm⟩

private theorem dvd_two_pow_m {a n : Nat} (h : a ∣ 2^n) : ∃ k, a = 2^k := by
  induction n generalizing a with
  | zero => exact ⟨0, Nat.eq_one_of_dvd_one h⟩
  | succ n ih =>
    by_cases even : 2 ∣ a
    · obtain ⟨a, rfl⟩ := even
      have e : 2*a ∣ 2*2^n := by rw [← Nat.pow_succ']; exact h
      obtain ⟨k, hk⟩ := ih (Nat.dvd_of_mul_dvd_mul_left (by decide) e)
      exact ⟨k+1, by rw [hk, Nat.pow_succ']⟩
    · have cop : Nat.Coprime a 2 := by
        change Nat.gcd a 2 = 1
        have g := Nat.gcd_dvd_right a 2
        have lo : Nat.gcd a 2 ≠ 0 := fun e => by rw [e] at g; simp at g
        have hi := Nat.le_of_dvd (by decide : 0 < 2) g
        have ne : Nat.gcd a 2 ≠ 2 := fun e => even (e ▸ Nat.gcd_dvd_left a 2)
        omega
      exact ih (cop.dvd_of_dvd_mul_right (by rw [← Nat.pow_succ]; exact h))

private theorem root_two_pow_m {d n : Nat} (h : 0 < d) : (∃ x, x^d = 2^n) ↔ d ∣ n := by
  constructor
  · rintro ⟨x, hx⟩
    have e : x ∣ 2^n := by
      simpa only [Nat.pow_one, hx] using Nat.pow_dvd_pow x (Nat.succ_le_of_lt h)
    obtain ⟨k, hk⟩ := dvd_two_pow_m e
    rw [hk, ← Nat.pow_mul] at hx
    refine ⟨k, ?_⟩
    rw [Nat.mul_comm]
    exact ((Nat.pow_right_inj (by decide : 1 < 2)).mp hx).symm
  · rintro ⟨k, hk⟩
    exact ⟨2^k, by rw [← Nat.pow_mul, Nat.mul_comm k d, ← hk]⟩

/-- 每个有限真值模式有一个标准正整数作编码。 -/
theorem finite_roots_m (P : Nat → Prop) (n : Nat) :
    ∃ a : Nat, 0 < a ∧ ∀ i < n, (∃ x : Nat, x^(degree_l i) = a) ↔ P i := by
  obtain_dep ⟨v, _, hv⟩ := exponent_m P n
  refine ⟨2^v, Nat.two_pow_pos _, fun i hi => (root_two_pow_m (Nat.lt_trans Nat.zero_lt_one (degree_gt_l i))).trans ?_⟩
  exact ⟨fun e => Classical.byContradiction (fun np =>
    (Nat.ne_of_gt (degree_gt_l i)) (((hv i hi).2 np).eq_one_of_dvd e)), (hv i hi).1⟩

end YesMetaZFC.Logic.Arithmetic.RootCoding
