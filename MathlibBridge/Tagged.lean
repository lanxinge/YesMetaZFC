import Catalogue
import UnitGain

/-! # 一张固定的双信封概率表与所有零列的有限段数和集

第 n 对只增加一个 n+1 值的等概率标签，公平朝向不变。
每个原子的贡献为概率乘实际金额差。所有列举使用完全相同的原子。
-/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

namespace Tagged
open YesMetaZFC.Envelopes

def start_l : Plan := Nat.rec 0 fun n s => s+(n+1)
theorem step_l (n : ℕ) : start_l (n+1) = start_l n + (n+1) := rfl
theorem inc_l : Starts_l start_l := ⟨rfl,fun n => by rw [step_l]; omega⟩

noncomputable def batch_l (i : ℕ) := Classical.choose (inc_l.index_l i)

theorem batch_at_l (i : ℕ) : At_l start_l (batch_l i) i :=
  Classical.choose_spec (inc_l.index_l i)

theorem batch_add_l (n i : ℕ) (l : i < n+1) : batch_l (start_l n + i) = n :=
  At_l.unique_l inc_l (batch_at_l _) ⟨by omega,by rw [step_l]; omega⟩

noncomputable def probability_l (i : ℕ) :=
  stake_l (batch_l i) / ((batch_l i : ℝ)+1)

noncomputable def token_l (i : ℕ) := probability_l i * gap_l (batch_l i) / 2

theorem probability_pos_l (i : ℕ) : 0 < probability_l i :=
  div_pos (stake_pos_l _) (by positivity)

theorem token_pos_l (i : ℕ) : 0 < token_l i :=
  half_pos (mul_pos (probability_pos_l _) (gap_pos_l _))

theorem tag_mass_l (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), probability_l (start_l n + i) = stake_l n := by
  calc
    _ = ∑ _i ∈ Finset.range (n+1), stake_l n / ((n : ℝ)+1) := by
      apply Finset.sum_congr rfl
      intro i l
      rw [probability_l,batch_add_l n i (Finset.mem_range.mp l)]
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
      exact mul_div_cancel₀ _ (by positivity)

theorem tag_total_l (n : ℕ) :
    sums_l probability_l (start_l n) = sums_l stake_l n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step_l,sums_l,Finset.sum_range_add,← sums_l,ih,tag_mass_l,sums_step_l]

theorem probability_law_l : Law_l probability_l := by
  refine ⟨probability_pos_l,(hasSum_iff_tendsto_nat_of_nonneg
    (fun i => (probability_pos_l i).le) _).mpr ?_⟩
  have u : Tendsto (sums_l stake_l) atTop (𝓝 1) := stake_law_l.mass.tendsto_sum_nat
  have mono : Monotone (sums_l probability_l) :=
    fun _ _ l => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l)
      (fun i _ _ => (probability_pos_l i).le)
  apply Metric.tendsto_atTop.mpr
  intro ε pe
  obtain ⟨n,v⟩ := Metric.tendsto_atTop.mp u ε pe
  refine ⟨start_l n,fun t l => ?_⟩
  obtain ⟨j,k,a,b⟩ := inc_l.here_l l
  have lo := mono a
  have hi := mono b.le
  rw [tag_total_l] at lo hi
  have one := v j k
  have two := v (j+1) (by omega)
  change dist (sums_l probability_l t) 1 < ε
  rw [Real.dist_eq,abs_lt] at one two ⊢
  constructor <;> linarith

theorem flux_bounds_l (n : ℕ) :
    1/4 ≤ stake_l n * gap_l n / 2 ∧ stake_l n * gap_l n / 2 ≤ 1 := by
  unfold stake_l gap_l
  have y := Nat.cast_nonneg (α := ℝ) n
  constructor <;> field_simp <;> nlinarith

theorem token_mass_l (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), token_l (start_l n + i) = stake_l n * gap_l n / 2 := by
  calc
    _ = ∑ i ∈ Finset.range (n+1), probability_l (start_l n + i) * (gap_l n / 2) := by
      apply Finset.sum_congr rfl
      intro i l
      rw [token_l,batch_add_l n i (Finset.mem_range.mp l),mul_div_assoc]
    _ = _ := by rw [← Finset.sum_mul,tag_mass_l,mul_div_assoc]


theorem token_null_l : Tendsto token_l atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pe
  obtain ⟨m,lt⟩ := Metric.tendsto_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ε pe
  refine ⟨start_l m,fun i h => ?_⟩
  have a := batch_at_l i
  have k : m ≤ batch_l i := le_of_not_gt fun l => a.2.not_ge ((inc_l.le_l l).trans h)
  have e := lt (batch_l i) k
  rw [Real.dist_eq,sub_zero,abs_lt] at e
  rw [Real.dist_eq,sub_zero,abs_of_pos (token_pos_l i)]
  refine lt_of_le_of_lt ?_ e.2
  rw [token_l,probability_l,div_mul_eq_mul_div,div_right_comm]
  exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < batch_l i + 1)).mpr
    (flux_bounds_l _).2

theorem token_lower_l (n : ℕ) : (n : ℝ)/4 ≤ sums_l token_l (start_l n) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_div]; exact le_rfl
  | succ n ih =>
    rw [step_l,sums_l,Finset.sum_range_add,← sums_l,token_mass_l,Nat.cast_succ]
    linarith [(flux_bounds_l n).1]

theorem token_supply_l : Supply_l token_l := by
  refine ⟨fun n => (token_pos_l n).le,token_null_l,fun c => ?_⟩
  obtain ⟨n,e⟩ := exists_nat_gt (4*c)
  exact ⟨start_l n,by linarith [token_lower_l n]⟩

/-- 先固定全部概率与金额，再谈不同原子的枚举次序。
每个标签正反各占该标签概率的一半。 -/
noncomputable def atom_l (n : ℕ) := probability_l (n/2) / 2
noncomputable def change_l (n : ℕ) :=
  if n%2 = 0 then gap_l (batch_l (n/2)) else -gap_l (batch_l (n/2))
noncomputable def contribution_l (n : ℕ) := atom_l n * change_l n

theorem contribution_eq_l : contribution_l = paired_l token_l token_l := by
  funext n
  unfold contribution_l atom_l change_l paired_l token_l
  split <;> ring

theorem atom_sum_even_l (n : ℕ) : sums_l atom_l (2*n) = sums_l probability_l n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*n.succ = 2*n+1+1 by omega,sums_step_l,sums_step_l,ih,sums_step_l]
    unfold atom_l
    rw [show 2*n/2 = n by omega,show (2*n+1)/2 = n by omega]
    ring

theorem atom_law_l : Law_l atom_l := by
  have p n : 0 < atom_l n := half_pos (probability_pos_l _)
  refine ⟨p,(hasSum_iff_tendsto_nat_of_nonneg (fun i => (p i).le) _).mpr ?_⟩
  have lim : Tendsto (sums_l probability_l) atTop (𝓝 1) := probability_law_l.mass.tendsto_sum_nat
  have mono : Monotone (sums_l atom_l) :=
    fun _ _ l => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l)
      (fun i _ _ => (p i).le)
  apply Metric.tendsto_atTop.mpr
  intro ε pe
  obtain ⟨n,y⟩ := Metric.tendsto_atTop.mp lim ε pe
  refine ⟨2*n,fun i l => ?_⟩
  have a := mono (show 2*(i/2) ≤ i by omega)
  have b := mono (show i ≤ 2*(i/2+1) by omega)
  rw [atom_sum_even_l] at a b
  have left := y (i/2) (by omega)
  have right := y (i/2+1) (by omega)
  change dist (sums_l atom_l i) 1 < ε
  rw [Real.dist_eq,abs_lt] at left right ⊢
  constructor <;> linarith

theorem fixed_sample_l :
    Law_l atom_l ∧ (∀ n, gain_l stake_l gap_l n = 1) ∧
    (∀ n, (∑ i ∈ Finset.range (n+1), probability_l (start_l n + i)) = stake_l n) ∧
    Occurs_l contribution_l ∅ ∧ Occurs_l contribution_l {0} ∧
    Occurs_l contribution_l Set.univ := by
  rw [contribution_eq_l]
  exact ⟨atom_law_l,swap_gain_l,tag_mass_l,three_outcomes_l token_supply_l⟩

theorem all_targets_l :
    {S | Occurs_l contribution_l S} =
      {S : Set ℝ | ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ¬ Converges_l a ∧ Range_l a = S} := by
  rw [contribution_eq_l]
  exact same_catalogue_l token_supply_l

end Tagged

end YesMetaZFC.VellemanReal
