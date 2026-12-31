import HilbertCrossing

/-! # 两次相反次序的交叉排除第三种整数极限 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

theorem hit_up {x : ℕ → ℝ} {s : ℕ} {r : ℝ} (lo : x s < r)
    (late : ∀ᶠ n in atTop, r ≤ x n)
    (step : ∀ n, |x (n+1)-x n| ≤ 1/16) :
    ∃ n, s ≤ n ∧ r ≤ x n ∧ x n ≤ r+1/16 := by
  classical
  have h := ((eventually_ge_atTop s).and late).exists
  obtain ⟨a,b⟩ := Nat.find_spec h
  refine ⟨Nat.find h,a,b,?_⟩
  have p : s < Nat.find h := lt_of_le_of_ne a fun e => by rw [e] at lo; linarith
  have no := Nat.find_min h (show Nat.find h-1 < Nat.find h by omega)
  have small : x (Nat.find h-1) < r := lt_of_not_ge fun d => no ⟨by omega,d⟩
  have y := (abs_le.mp (step (Nat.find h-1))).2
  rw [Nat.sub_add_cancel (by omega)] at y
  linarith

theorem hit_down {x : ℕ → ℝ} {s : ℕ} {r : ℝ} (lo : r < x s)
    (late : ∀ᶠ n in atTop, x n ≤ r)
    (step : ∀ n, |x (n+1)-x n| ≤ 1/16) :
    ∃ n, s ≤ n ∧ r-1/16 ≤ x n ∧ x n ≤ r := by
  obtain ⟨n,p,a,b⟩ := hit_up (x := fun n => -x n) (neg_lt_neg lo)
    (late.mono fun _ h => neg_le_neg h) (fun i => by
      rw [neg_sub_neg,abs_sub_comm]
      exact step i)
  exact ⟨n,p,by linarith,by linarith⟩

variable {F : ℕ → Signal} {k s : ℕ} {z : ℤ}

theorem only_bits (v : ∀ n, Cut (F n) k) (e : ∀ n, s ≤ n → Near (F n) z)
    (initial : (v s).l = F s) (finished : ∀ᶠ n in atTop, (v n).l = 1)
    (step : ∀ n, |expect (v (n+1)).l-expect (v n).l| ≤ 1/16)
    (progress : Monotone (fun n => expect (v n).b)) :
    z = 0 ∨ z = 1 := by
  let x n := expect (v n).l
  have start : |x s-z| < 1/100 := by
    unfold x
    rw [initial]
    exact (e s le_rfl).mean
  have stop : ∀ᶠ n in atTop, x n = 1 := finished.mono fun n h => by unfold x; rw [h,expect_one]
  have cmp {i j : ℕ} (p : s ≤ i) (q : i ≤ j) (k l : ℤ)
      (u : 11/16 ≤ x i-k ∧ x i-k ≤ 13/16) (w : 3/16 ≤ x j-l ∧ x j-l ≤ 5/16) : False := by
    have a := (v i).track (e i p) (j := k) (show 3/16 ≤ x i-k by linarith) u.2
    have b := (v j).track (e j (p.trans q)) (j := l) w.1 (show x j-l ≤ 13/16 by linarith)
    rw [abs_lt] at a b
    have y := progress q
    unfold x at u w
    linarith
  rw [abs_lt] at start
  by_contra! no
  rcases (show 2 ≤ z ∨ z ≤ -1 by omega) with high|low
  · have large : (2:ℝ) ≤ z := by exact_mod_cast high
    obtain ⟨i,p,a,b⟩ := hit_down (show (z:ℝ)-1/4 < x s by linarith)
      (stop.mono fun n h => by linarith) step
    obtain ⟨j,q,c,d⟩ := hit_down (show (z:ℝ)-3/4 < x i by linarith)
      (stop.mono fun n h => by linarith) step
    apply cmp p q (z-1) (z-1) <;> push_cast <;> constructor <;> linarith
  have small : (z:ℝ) ≤ -1 := by exact_mod_cast low
  obtain ⟨i,p,a,b⟩ := hit_up (show x s < (z:ℝ)+3/4 by linarith)
    (stop.mono fun n h => by linarith) step
  obtain ⟨j,q,c,d⟩ := hit_up (show x i < (z:ℝ)+5/4 by linarith)
    (stop.mono fun n h => by linarith) step
  apply cmp p q z (z+1) <;> push_cast <;> constructor <;> linarith

end
end YesMetaZFC.HilbertRange
