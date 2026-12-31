import FairSwap

/-! # 在每个可观察金额指定交换的最低条件收益 -/

open Filter Topology

namespace YesMetaZFC.Envelopes
noncomputable section


variable {p d h : Seq}

def rates_l (d h : Seq) (n : ℕ) :=
  (d n + h (n+1)) / (d (n+1) - h (n+1))

def minimal_l (d h : Seq) : Seq
  | 0 => 1
  | n+1 => minimal_l d h n * rates_l d h n

theorem rates_pos_l (hd : ∀ n, 0 < d n) (hh : ∀ n, 0 ≤ h n)
    (room : ∀ n, h (n+1) < d (n+1)) (n : ℕ) : 0 < rates_l d h n :=
  div_pos (add_pos_of_pos_of_nonneg (hd n) (hh _)) (sub_pos.mpr (room n))

theorem minimal_pos_l (hd : ∀ n, 0 < d n) (hh : ∀ n, 0 ≤ h n)
    (room : ∀ n, h (n+1) < d (n+1)) (n : ℕ) : 0 < minimal_l d h n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact mul_pos ih (rates_pos_l hd hh room n)

theorem gain_lower_l (hp : ∀ n, 0 < p n) (d h : Seq) (n : ℕ) :
    h (n+1) ≤ gain_l p d (n+1) ↔
      p n * (d n+h (n+1)) ≤ p (n+1) * (d (n+1)-h (n+1)) := by
  rw [gain_l,le_div_iff₀ (weight_pos_l hp _),weight_l,prev_l,prev_l]
  unfold flux_l
  constructor <;> intro w <;> linarith

theorem gain_strict_l (hp : ∀ n, 0 < p n) (d h : Seq) (n : ℕ) :
    h (n+1) < gain_l p d (n+1) ↔
      p n * (d n+h (n+1)) < p (n+1) * (d (n+1)-h (n+1)) := by
  rw [gain_l,lt_div_iff₀ (weight_pos_l hp _),weight_l,prev_l,prev_l]
  unfold flux_l
  constructor <;> intro w <;> linarith

theorem profile_needs_l (hp : Law_l p) (hd : ∀ n, 0 < d n) (hh : ∀ n, 0 ≤ h n)
    (g : ∀ n, h n ≤ gain_l p d n) :
    h 0 ≤ d 0 ∧ (∀ n, h (n+1) < d (n+1)) ∧ Summable (minimal_l d h) := by
  have w n := (gain_lower_l hp.pos d h n).mp (g _)
  have room n : h (n+1) < d (n+1) := by
    have big := (mul_pos (hp.pos n) (add_pos_of_pos_of_nonneg (hd n) (hh (n+1)))).trans_le (w n)
    exact sub_pos.mp (pos_of_mul_pos_right big (hp.pos _).le)
  have lower n : minimal_l d h n * p 0 ≤ p n := by
    induction n with
    | zero => simp [minimal_l]
    | succ n ih =>
      rw [minimal_l,mul_right_comm]
      apply (mul_le_mul_of_nonneg_right ih (rates_pos_l hd hh room _).le).trans
      rw [rates_l,← mul_div_assoc,div_le_iff₀ (sub_pos.mpr (room n))]
      exact w n
  refine ⟨by simpa only [bottom_l hp.pos] using g 0,room,?_⟩
  exact Summable.of_nonneg_of_le (fun n => (minimal_pos_l hd hh room n).le)
    (fun n => (le_div_iff₀ (hp.pos _)).mpr (lower n)) (hp.mass.summable.div_const _)

theorem prescribed_l (hd : ∀ n, 0 < d n) (hh : ∀ n, 0 ≤ h n)
    (room : ∀ n, h (n+1) < d (n+1)) (s : Summable (minimal_l d h)) :
    ∃ p, Law_l p ∧ gain_l p d 0 = d 0 ∧ ∀ n, gain_l p d (n+1) = h (n+1) := by
  have pos := minimal_pos_l hd hh room
  have law := normalize_law_l pos s
  refine ⟨_,law,bottom_l law.pos _,fun n => ?_⟩
  rw [gain_scale_l pos s]
  have eq : minimal_l d h (n+1) * (d (n+1)-h (n+1)) =
      minimal_l d h n * (d n+h (n+1)) := by
    rw [minimal_l,rates_l,mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr (room n)).ne']
  exact le_antisymm (le_of_not_gt (fun w => eq.not_gt ((gain_strict_l pos d h n).mp w)))
    ((gain_lower_l pos d h n).mpr eq.ge)

theorem profile_iff_l (hd : ∀ n, 0 < d n) (hh : ∀ n, 0 ≤ h n) :
    (∃ p, Law_l p ∧ ∀ n, h n ≤ gain_l p d n) ↔
      h 0 ≤ d 0 ∧ (∀ n, h (n+1) < d (n+1)) ∧ Summable (minimal_l d h) := by
  constructor
  · rintro ⟨p,hp,g⟩
    exact profile_needs_l hp hd hh g
  rintro ⟨start,room,s⟩
  obtain ⟨p,hp,a,v⟩ := prescribed_l hd hh room s
  refine ⟨p,hp,fun n => ?_⟩
  cases n with
  | zero => exact start.trans a.ge
  | succ n => exact (v n).ge

theorem strict_profile_iff_l (hd : ∀ n, 0 < d n) (hh : ∀ n, 0 ≤ h n) :
    (∃ p, Law_l p ∧ ∀ n, h n < gain_l p d n) ↔
      h 0 < d 0 ∧ (∀ n, h (n+1) < d (n+1)) ∧ Summable (minimal_l d h) := by
  constructor
  · rintro ⟨p,hp,g⟩
    exact ⟨by simpa only [bottom_l hp.pos] using g 0,
      (profile_needs_l hp hd hh (fun i => (g i).le)).2⟩
  rintro ⟨first,room,s⟩
  let w i := ramp_l i * minimal_l d h i
  have pos := minimal_pos_l hd hh room
  have pw i : 0 < w i := mul_pos (ramp_pos_l i) (pos i)
  have sw : Summable w := Summable.of_nonneg_of_le (fun i => (pw i).le)
    (fun i => mul_le_mul_of_nonneg_right (ramp_lt_l i).le (pos i).le) (s.mul_left 2)
  refine ⟨normalize_l w,normalize_law_l pw sw,fun n => ?_⟩
  rw [gain_scale_l pw sw]
  cases n with
  | zero => rw [bottom_l pw]; exact first
  | succ n =>
    rw [gain_strict_l pw d h n,← div_lt_iff₀ (sub_pos.mpr (room n)),mul_div_assoc]
    change (ramp_l n * minimal_l d h n) * rates_l d h n <
      ramp_l (n+1) * minimal_l d h (n+1)
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_right (ramp_increasing_l (Nat.lt_succ_self _)) (pos (n+1))

/-- 给定全支撑分布和目标后验收益，反向解出唯一的差额列。 -/
def design_l (p h : Seq) (n : ℕ) :=
  (∑ i ∈ Finset.range (n+1), weight_l p i * h i) / p n

theorem designed_flux_l (hp : ∀ i, 0 < p i) (h : Seq) (n : ℕ) :
    flux_l p (design_l p h) n = ∑ i ∈ Finset.range (n+1), weight_l p i * h i :=
  mul_div_cancel₀ _ (hp _).ne'

theorem designed_gain_l (hp : ∀ i, 0 < p i) (h : Seq) : gain_l p (design_l p h) = h := by
  funext n
  rw [gain_l,designed_flux_l hp]
  cases n with
  | zero =>
    rw [prev_l,sub_zero,Finset.sum_range_one,mul_div_cancel_left₀ _ (weight_pos_l hp 0).ne']
  | succ n =>
    rw [prev_l,designed_flux_l hp,Finset.sum_range_succ,add_sub_cancel_left,
      mul_div_cancel_left₀ _ (weight_pos_l hp _).ne']

theorem designed_pos_l (hp : ∀ i, 0 < p i) (start : 0 < h 0) (hh : ∀ i, 0 ≤ h i)
    (n : ℕ) : 0 < design_l p h n := by
  refine div_pos ?_ (hp n)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (weight_pos_l hp i).le (hh i))
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos n),mul_pos (weight_pos_l hp _) start⟩

theorem unique_l (hp : ∀ i, 0 < p i) (eq : gain_l p d = h) : d = design_l p h := by
  funext n
  have w := cutoff_l hp d n
  rw [eq] at w
  have z : (∑ i ∈ Finset.range (n+1), weight_l p i * h i) =
      2 * (∑ i ∈ Finset.range (n+1), obs_l p i * h i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold obs_l
    ring
  rw [design_l,z,w,flux_l]
  field_simp [(hp n).ne']

theorem observed_l (hp : Law_l p) : Law_l (obs_l p) := by
  have first : HasSum (prev_l p) 1 := by
    rw [← hasSum_nat_add_iff' 1]
    simpa only [prev_l,Finset.sum_range_one,sub_zero] using hp.mass
  have both := (hp.mass.add first).div_const 2
  rw [show ((1:ℝ)+1)/2 = 1 by norm_num] at both
  exact ⟨fun n => half_pos (weight_pos_l hp.pos n),both⟩

/-- 任意一个全支撑分布配任意非负目标（第一项正）得到唯一正差额列。
正负尾部均没有有限的一阶矩。 -/
theorem inverse_l (hp : Law_l p) (start : 0 < h 0) (hh : ∀ i, 0 ≤ h i) :
    ∃! d, (∀ i, 0 < d i) ∧ gain_l p d = h ∧ ¬ Summable (flux_l p d) := by
  have pos := designed_pos_l hp.pos start hh
  have exactGain := designed_gain_l hp.pos h
  exact ⟨_,⟨pos,exactGain,divergent_l hp.pos pos (by rw [exactGain]; exact hh)⟩,
    fun _ a => unique_l hp.pos a.2.1⟩

end
end YesMetaZFC.Envelopes
