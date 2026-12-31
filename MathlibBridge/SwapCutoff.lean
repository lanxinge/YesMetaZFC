import SwapProfile

/-! # 截去第 N 批以后的全部信封，同一悖论的有限与无限端点 -/

open Filter Topology

namespace YesMetaZFC.Envelopes
noncomputable section


def prefix_l (p : Seq) (N : ℕ) := ∑ n ∈ Finset.range (N+1), p n
def peak_l (p : Seq) (N : ℕ) := p N / (2*prefix_l p N)

/-- 截断后按原概率条件化。最后的可观察金额编号为 N+1。 -/
def finiteObs_l (p : Seq) (N i : ℕ) :=
  if i ≤ N then obs_l p i / prefix_l p N else if i = N+1 then peak_l p N else 0
def finiteGain_l (p d : Seq) (N i : ℕ) :=
  if i ≤ N then gain_l p d i else if i = N+1 then -d N else 0

variable {p d h : Seq}

theorem prefix_pos_l (hp : ∀ i, 0 < p i) (N : ℕ) : 0 < prefix_l p N :=
  Finset.sum_pos (fun i _ => hp i) ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩

theorem finite_obs_eq_l (p : Seq) (N : ℕ) :
    ∑ i ∈ Finset.range (N+1), obs_l p i = prefix_l p N - p N/2 := by
  induction N with
  | zero => simp [obs_l,weight_l,prev_l,prefix_l]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    have a : prefix_l p (n+1) = prefix_l p n + p (n+1) := Finset.sum_range_succ _ _
    rw [a,obs_l,weight_l,prev_l]
    ring

theorem cap_mass_l (hp : ∀ i, 0 < p i) (N : ℕ) :
    ∑ i ∈ Finset.range (N+2), finiteObs_l p N i = 1 := by
  have lower : (∑ i ∈ Finset.range (N+1), finiteObs_l p N i) =
      ∑ i ∈ Finset.range (N+1), obs_l p i / prefix_l p N := by
    refine Finset.sum_congr rfl (fun i l => ?_)
    rw [finiteObs_l,ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp l))]
  simp only [div_eq_mul_inv,← Finset.sum_mul] at lower
  rw [Finset.sum_range_succ,lower,finite_obs_eq_l p,finiteObs_l,
    ite_eq_right (Nat.not_succ_le_self _),ite_eq_left rfl,peak_l]
  have h := (prefix_pos_l hp N).ne'
  field_simp
  ring

theorem cap_fair_l (hp : ∀ i, 0 < p i) (d : Seq) (N : ℕ) :
    ∑ i ∈ Finset.range (N+2), finiteObs_l p N i * finiteGain_l p d N i = 0 := by
  have lower : (∑ i ∈ Finset.range (N+1), finiteObs_l p N i * finiteGain_l p d N i) =
      ∑ i ∈ Finset.range (N+1), obs_l p i * gain_l p d i / prefix_l p N := by
    refine Finset.sum_congr rfl (fun i l => ?_)
    have v := Nat.le_of_lt_succ (Finset.mem_range.mp l)
    rw [finiteObs_l,finiteGain_l,ite_eq_left v,ite_eq_left v,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,← Finset.sum_mul] at lower
  rw [Finset.sum_range_succ,lower,cutoff_l hp,finiteObs_l,finiteGain_l,
    ite_eq_right (Nat.not_succ_le_self _),ite_eq_right (Nat.not_succ_le_self _),ite_eq_left rfl,ite_eq_left rfl,
    peak_l,flux_l]
  ring

theorem fixed_observation_l (p d : Seq) (i : ℕ) :
    ∀ᶠ N in atTop, finiteGain_l p d N i = gain_l p d i :=
  eventually_atTop.mpr ⟨i,fun _ l => ite_eq_left l⟩

theorem prefix_limit_l (hp : Law_l p) : Tendsto (prefix_l p) atTop (𝓝 1) :=
  hp.mass.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem peak_limit_l (hp : Law_l p) : Tendsto (peak_l p) atTop (𝓝 0) := by
  have u := hp.mass.summable.tendsto_atTop_zero.div
    (tendsto_const_nhds (x := (2 : ℝ)) |>.mul (prefix_limit_l hp)) (by norm_num)
  rw [zero_div] at u
  exact u

theorem finite_obs_limit_l (hp : Law_l p) (i : ℕ) :
    Tendsto (fun N => finiteObs_l p N i) atTop (𝓝 (obs_l p i)) := by
  have e : Tendsto (fun N => obs_l p i/prefix_l p N) atTop (𝓝 (obs_l p i)) := by
    have z := (tendsto_const_nhds (x := obs_l p i)).div (prefix_limit_l hp) one_ne_zero
    rw [div_one] at z
    exact z
  exact e.congr' (eventually_atTop.mpr ⟨i,fun _ l => (ite_eq_left l).symm⟩)

/-- 全部局部收益都等于 1 时，截断的唯一例外恰在最后一个可观察金额。
例外概率和差额的乘积完全决定所需补偿。 -/
theorem peak_identity_l (hp : Law_l p) (all : ∀ i, gain_l p d i = 1) (N : ℕ) :
    peak_l p N * (d N+1) = 1 := by
  have c := cutoff_l hp.pos d N
  simp only [all,mul_one] at c
  rw [finite_obs_eq_l,flux_l] at c
  rw [peak_l,div_mul_eq_mul_div,div_eq_iff (by have := prefix_pos_l hp.pos N; positivity)]
  linarith

theorem unit_law_l (hp : Law_l p) (all : ∀ i, gain_l p d i = 1) :
    HasSum (fun i => obs_l p i * gain_l p d i) 1 := by
  simp only [all,mul_one]
  exact (observed_l hp).mass

theorem two_point_l (hp : Law_l p) (all : ∀ i, gain_l p d i = 1) (N : ℕ) :
    (∀ i, i ≤ N → finiteGain_l p d N i = 1) ∧
    finiteObs_l p N (N+1) = peak_l p N ∧
    finiteGain_l p d N (N+1) = 1-1/peak_l p N ∧
    (∑ i ∈ Finset.range (N+2), finiteObs_l p N i) = 1 ∧
    (∑ i ∈ Finset.range (N+2), finiteObs_l p N i * finiteGain_l p d N i) = 0 := by
  have pos : 0 < peak_l p N :=
    div_pos (hp.pos N) (mul_pos (by norm_num) (prefix_pos_l hp.pos N))
  have eq : 1 / peak_l p N = d N+1 :=
    (div_eq_iff pos.ne').mpr (by rw [mul_comm,peak_identity_l hp all])
  refine ⟨fun i l => by rw [finiteGain_l,ite_eq_left l,all],?_,?_,cap_mass_l hp.pos N,
    cap_fair_l hp.pos d N⟩
  · simp [finiteObs_l]
  simp [finiteGain_l,eq]

end
end YesMetaZFC.Envelopes
