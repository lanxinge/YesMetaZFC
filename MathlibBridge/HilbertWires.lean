import HilbertLayers

/-! # 每个副本只向至多四个公共坐标送出均值 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

structure Table where
  payload : ℕ → ℕ → ℝ
  label : ℕ → ℕ → ℝ
  bounded : ∀ d i, |payload d i| ≤ 1
  tags : ∀ d i, |label d i| ≤ 1

def unit (g : Gate) (r : ℝ) : Public := lp.single 2 g r
def base (d : ℕ) (r : ℝ) : Public := unit (d,0) (weight d) + unit (d,1) (weight d * r)
def link (d : ℕ) (r : ℝ) : Public := unit (d,2) (weight d * r)

theorem gate_unit (i j : Gate) (t : ℝ) :
    gate i (unit j t) = if j = i then t else 0 := by
  by_cases h : j = i
  · subst j
    exact (lp.single_apply_self (E := fun _ : Gate => ℝ) 2 i t).trans (ite_eq_left rfl).symm
  rw [ite_eq_right h]
  exact lp.single_apply_ne (E := fun _ : Gate => ℝ) 2 j t (Ne.symm h)

theorem norm_unit (i : Gate) (t : ℝ) : ‖unit i t‖ = |t| := by
  unfold unit
  rw [lp.norm_single (by norm_num : (0:ℝ≥0∞)<2),Real.norm_eq_abs]

theorem norm_base (d : ℕ) {t : ℝ} (h : |t| ≤ 1) : ‖base d t‖ ≤ 2*weight d := by
  apply (norm_add_le _ _).trans
  rw [norm_unit,norm_unit,abs_mul,abs_of_pos (weight_pos d)]
  linarith [mul_le_of_le_one_right (weight_pos d).le h]

theorem norm_link (d : ℕ) {t : ℝ} (h : |t| ≤ 1) : ‖link d t‖ ≤ weight d := by
  rw [link,norm_unit,abs_mul,abs_of_pos (weight_pos d)]
  exact mul_le_of_le_one_right (weight_pos d).le h

namespace Table
variable (v : Table)

def prev : ℕ → ℕ → Public
  | 0, _ => 0
  | n+1,i => link n (v.label n i)

def wire (q : Slot) : Public :=
  base q.1 (v.payload q.1 q.2) + link q.1 (v.label q.1 q.2) - v.prev q.1 q.2

theorem bound : Bounded v.wire := by
  rintro ⟨d,i⟩
  have y : ‖v.prev d i‖ ≤ 2 * weight d := by
    cases d with
    | zero => rw [prev,norm_zero]; exact mul_nonneg (by norm_num) (weight_pos _).le
    | succ n =>
      rw [prev,← weight_next]
      exact norm_link n (v.tags _ _)
  unfold wire
  dsimp
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  linarith [norm_base d (v.bounded d i),norm_link d (v.tags d i),weight_pos d]

theorem clock (m i d : ℕ) :
    gate (d,0) (v.wire (m,i)) = if m = d then weight d else 0 := by
  cases m <;> simp [wire,base,link,prev,gate_unit] <;>
    split <;> simp_all

theorem out (m i d : ℕ) :
    gate (d,1) (v.wire (m,i)) = if m = d then weight d*v.payload d i else 0 := by
  cases m <;> simp [wire,base,link,prev,gate_unit] <;>
    split <;> simp_all

theorem bridge (m i d : ℕ) :
    gate (d,2) (v.wire (m,i)) =
      (if m = d then weight d*v.label d i else 0) -
        (if m = d+1 then weight d*v.label d i else 0) := by
  cases m <;> simp [wire,base,link,prev,gate_unit] <;>
    split <;> simp_all
end Table

end
end YesMetaZFC.HilbertRange
