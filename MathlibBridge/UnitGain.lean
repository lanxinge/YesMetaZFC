import SwapCutoff

/-! # 每个固定金额的交换收益恰等于一的整数例子 -/

open Filter Topology

namespace YesMetaZFC.Envelopes
noncomputable section


def stake_l (n : ℕ) : ℝ := 1/(((n : ℝ)+1)*(n+2))
def gap_l (n : ℕ) : ℝ := 2*((n : ℝ)+1)^2-1
def exception_l (n : ℕ) : ℝ := 1/(2*((n : ℝ)+1)^2)

theorem stake_pos_l (n : ℕ) : 0 < stake_l n := by unfold stake_l; positivity

theorem gap_pos_l (n : ℕ) : 0 < gap_l n := by
  unfold gap_l
  nlinarith [(Nat.cast_nonneg (α := ℝ) n)]

theorem stake_sum_l (N : ℕ) :
    ∑ n ∈ Finset.range N, stake_l n = 1-1/((N : ℝ)+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,stake_l,Nat.cast_succ]
    field_simp
    ring

theorem stake_law_l : Law_l stake_l := by
  refine ⟨stake_pos_l,(hasSum_iff_tendsto_nat_of_nonneg (fun n => (stake_pos_l n).le) _).mpr ?_⟩
  have y := (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at y
  simp only [stake_sum_l]
  exact y

theorem swap_gain_l (n : ℕ) : gain_l stake_l gap_l n = 1 := by
  cases n with
  | zero => rw [bottom_l stake_pos_l]; norm_num [gap_l]
  | succ n =>
    rw [gain_l,div_eq_iff (weight_pos_l stake_pos_l _).ne',
      prev_l,weight_l,prev_l,flux_l,flux_l,stake_l,stake_l,gap_l,gap_l,Nat.cast_succ]
    field_simp
    ring

theorem swap_exception_l (N : ℕ) : peak_l stake_l N = exception_l N := by
  have e := peak_identity_l stake_law_l swap_gain_l N
  rw [gap_l,sub_add_cancel] at e
  exact (eq_div_iff (by positivity)).mpr e

theorem integer_gap_l (n : ℕ) : gap_l n = ((2*(n+1)^2-1 : ℕ) : ℝ) := by
  have big : 0 < (n+1)^2 := by positivity
  rw [Nat.cast_sub (by omega),gap_l]
  push_cast
  rfl

theorem integer_amount_l (n : ℕ) : ∃ m : ℕ, amount_l gap_l n = (m : ℝ) := by
  induction n with
  | zero => exact ⟨1,by simp [amount_l]⟩
  | succ n ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨m+(2*(n+1)^2-1),?_⟩
    rw [step_l,h,integer_gap_l,Nat.cast_add]

/-- 每个有限截断归一化后均值严格为零，唯一例外的概率趋零，
每个固定金额最终收益为一。无限分布的局部后验均值积分为一，
而原始净差的正负贡献都不可和。 -/
theorem reversal_l :
    Law_l stake_l ∧ StrictMono (amount_l gap_l) ∧
    (∀ n, ∃ m : ℕ, amount_l gap_l n = (m : ℝ)) ∧
    (∀ N, (∑ i ∈ Finset.range (N+2), finiteObs_l stake_l N i) = 1 ∧
      (∑ i ∈ Finset.range (N+2), finiteObs_l stake_l N i * finiteGain_l stake_l gap_l N i) = 0 ∧
      (∀ i, i ≤ N → finiteGain_l stake_l gap_l N i = 1) ∧
      finiteObs_l stake_l N (N+1) = exception_l N ∧
      finiteGain_l stake_l gap_l N (N+1) = 1-2*((N : ℝ)+1)^2) ∧
    Tendsto exception_l atTop (𝓝 0) ∧
    (∀ i, gain_l stake_l gap_l i = 1) ∧
    HasSum (fun i => obs_l stake_l i * gain_l stake_l gap_l i) 1 ∧
    ¬ Summable (flux_l stake_l gap_l) := by
  refine ⟨stake_law_l,strict_amount_l gap_pos_l,integer_amount_l,fun N => ?_,?_,swap_gain_l,
    unit_law_l stake_law_l swap_gain_l,
    divergent_l stake_pos_l gap_pos_l (by intro n; rw [swap_gain_l]; norm_num)⟩
  · obtain ⟨a,b,_,d,e⟩ := two_point_l stake_law_l swap_gain_l N
    refine ⟨d,e,a,b.trans (swap_exception_l N),?_⟩
    simp only [finiteGain_l,Nat.not_succ_le_self,ite_false,ite_true,gap_l]
    ring
  exact (peak_limit_l stake_law_l).congr' (Eventually.of_forall swap_exception_l)

end
end YesMetaZFC.Envelopes
