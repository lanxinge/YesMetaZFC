import HilbertPartition

/-! # 小方差之后最近整数不再改变，且只能为零或一 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

variable {S : ℕ → Finset Term} {b s : ℕ}

theorem z_value (s : Finset Term) : ZVal (value s) := ZVal.sum integral_term

def error (s : Finset Term) : ℝ := 2*‖centered (value s)‖^2

def pick (s : Finset Term) : ℤ := closest (expect (value s))

theorem pick_empty : pick ∅ = 0 := by
  apply integer_gap
  have near := near_closest 0
  unfold pick value
  rw [Finset.sum_empty,map_zero,Int.cast_zero,abs_sub_comm]
  linarith

theorem pick_error (s : Finset Term) : |expect (value s)-(pick s:ℝ)| ≤ error s :=
  (z_value s).round

theorem Walk.fixed (p : Walk b S) (h : ∀ n, s ≤ n → error (S n) < 1/8) (n : ℕ)
    (lo : s ≤ n) : pick (S n) = pick (S s) := by
  induction n, lo using Nat.le_induction with
  | base => rfl
  | succ n l ih =>
    exact (no_jump ((pick_error (S (n+1))).trans_lt (h _ (by omega)))
      ((pick_error (S n)).trans_lt (h _ l)) (p.steps term small_term n)).trans ih

theorem Walk.estimate (p : Walk b S) (h : ∀ n, s ≤ n → error (S n) < 1/8)
    (n : ℕ) (lo : s ≤ n) :
    |expect (value (S n))-(pick (S s):ℝ)| ≤ error (S n) := by
  rw [← p.fixed h n lo]
  exact pick_error _

theorem Walk.bit (p : Walk b S) (h : ∀ n, s ≤ n → error (S n) < 1/8)
    (limit : Tendsto (fun n => error (S n)) atTop (𝓝 0)) :
    pick (S s) = 0 ∨ pick (S s) = 1 := by
  apply p.binary
  filter_upwards [eventually_ge_atTop s,limit.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ)<1/100000))] with n l r
  have bound := (p.estimate h n l).trans_lt r
  unfold Near
  have a := total_error (value (S n)) (pick (S s))
  have u : 2*‖centered (value (S n))‖^2 < 1/100000 := r
  rw [abs_lt] at bound
  nlinarith [mul_pos (sub_pos.mpr bound.1) (sub_pos.mpr bound.2),
    norm_nonneg (embed (value (S n)-constant (pick (S s))))]

theorem Walk.nontrivial (p : Walk b S)
    (limit : Tendsto (fun n => error (S n)) atTop (𝓝 0)) :
    ∃ z : ℤ, (z = 0 ∨ z = 1) ∧ Tendsto (fun n => expect (value (S n))) atTop (𝓝 (z:ℝ)) := by
  obtain ⟨s,h⟩ := eventually_atTop.mp (limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)))
  refine ⟨pick (S s),p.bit h limit,Metric.tendsto_nhds.mpr ?_⟩
  intro ε a
  filter_upwards [eventually_ge_atTop s,limit.eventually (gt_mem_nhds a)] with n l y
  rw [Real.dist_eq]
  exact (p.estimate h n l).trans_lt y

end
end YesMetaZFC.HilbertRange
