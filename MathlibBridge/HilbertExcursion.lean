import HilbertCancellation

/-! # 未读完整组的误差由一个原子事件控制 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

open Term

variable {w : Switch} {q : Slot} {s : Finset Entry} {k : ℕ} {i : Face k}

theorem Same.initial_bound (h : Same w q none s) : ‖embed (value (visits s q))‖ ≤ 1 := by
  have b : expect (value (visits s q) * value (visits s q)) ≤ expect 1 := by
    apply expect_mono
    intro x
    rw [mul_apply,h.read_initial,one_at]
    split <;> norm_num
  rw [← sq_norm,expect_one] at b
  nlinarith

theorem Same.row_bound (h : Same w q (some ⟨k,i⟩) s) (off : w q = false) (x : Ω) :
    value (visits s q) x * value (visits s q) x ≤ atom k i x := by
  rw [h.read_row off,atom_val]
  by_cases e : x k = i
  · rw [ite_eq_left e]
    split <;> split <;> norm_num
  have u : pos k (x k) ∉ visits s q := by
    intro r
    have z := (h.row off r).2
    simp [e] at z
  have v : neg k (x k) (x (k+1)) ∉ visits s q := by
    intro r
    have z := (h.row off r).2
    simp [e] at z
  simp [u,v,e]

theorem Same.column_bound {j : Face (k+1)} (h : Same w q (some ⟨k+1,j⟩) s)
    (on : w q = true) (x : Ω) :
    value (visits s q) x * value (visits s q) x ≤ atom (k+1) j x := by
  rw [h.read_column on,atom_val]
  by_cases e : x (k+1) = j
  · rw [ite_eq_left e]
    split <;> split <;> norm_num
  have u : pos (k+1) (x (k+1)) ∉ visits s q := by
    intro r
    have z := h.column on r
    simp [e] at z
  have v : neg k (x k) (x (k+1)) ∉ visits s q := by
    intro r
    have z := h.column on r
    simp [e] at z
  simp [u,v,e]

theorem Same.square (h : Same w q (some ⟨k,i⟩) s) :
    ‖embed (value (visits s q))‖^2 ≤ 1/(size k:ℝ) := by
  rw [sq_norm,← atom_prob k i]
  apply expect_mono
  intro x
  rw [mul_apply]
  cases e : w q with
  | false => exact h.row_bound e _
  | true =>
    cases k with
    | zero =>
      rw [h.col_empty e]
      simp [value,atom_val]
      split <;> norm_num
    | succ k => exact h.column_bound e _

theorem atom_decay (k : ℕ) : 1/(size k:ℝ) ≤ (weight k)^2 := by
  simp only [size,Nat.cast_pow,Nat.cast_ofNat,weight,one_div,inv_pow,
    ← pow_mul]
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul]
  simpa only [one_div] using (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
    (by omega : (k+1)*2 ≤ 2*(k+2))))

theorem Same.small (h : Same w q (some ⟨k,i⟩) s) :
    ‖embed (value (visits s q))‖ ≤ weight k := by
  have a := h.square.trans (atom_decay k)
  nlinarith [weight_pos k]

end
end YesMetaZFC.HilbertRange
