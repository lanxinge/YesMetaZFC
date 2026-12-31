import UnitGain

/-! # 有限截断的例外概率可怎样指定 -/

open Filter Topology

namespace YesMetaZFC.Envelopes
noncomputable section


variable {p q d w : Seq}

structure Rates_l (q : Seq) : Prop where
  first : q 0 = 1/2
  pos : ∀ n, 0 < q n
  lt : ∀ n, q (n+1) < 1/2
  finite : Summable q

theorem prefix_mono_l (hp : ∀ i, 0 < p i) : StrictMono (prefix_l p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold prefix_l
  rw [Finset.sum_range_succ _ (n+1)]
  exact lt_add_of_pos_right _ (hp _)

theorem rates_law_l (hp : Law_l p) : Rates_l (peak_l p) := by
  have d n := prefix_pos_l hp.pos n
  have p0 := hp.pos 0
  refine ⟨?_,fun n => div_pos (hp.pos n) (mul_pos (by norm_num) (d n)),fun n => ?_,?_⟩
  · simp only [peak_l,prefix_l,zero_add,Finset.sum_range_one]
    field_simp
  · rw [peak_l,div_lt_iff₀ (mul_pos (by norm_num) (d (n+1)))]
    have e : prefix_l p (n+1) = prefix_l p n + p (n+1) := Finset.sum_range_succ _ _
    linarith [d n]
  apply Summable.of_nonneg_of_le _ _ (hp.mass.summable.div_const (2*p 0))
  · intro n
    exact (div_pos (hp.pos n) (mul_pos (by norm_num) (d n))).le
  intro n
  have l : p 0 ≤ prefix_l p n := by
    simpa only [prefix_l,zero_add,Finset.sum_range_one] using
      (prefix_mono_l hp.pos).monotone (Nat.zero_le n)
  exact div_le_div_of_nonneg_left (hp.pos n).le (by positivity) (by linarith)

def part_l (q : Seq) : Seq
  | 0 => 1
  | n+1 => part_l q n / (1-2*q (n+1))

def candidate_l (q : Seq) (n : ℕ) := 2*q n * part_l q n

theorem Rates_l.positive_l (h : Rates_l q) (n : ℕ) : 0 < part_l q n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact div_pos ih (by linarith [h.lt n])

theorem Rates_l.weight_l (h : Rates_l q) (n : ℕ) : 0 < Envelopes.candidate_l q n :=
  mul_pos (mul_pos (by norm_num) (h.pos _)) (h.positive_l _)

theorem Rates_l.partial_l (h : Rates_l q) (n : ℕ) :
    prefix_l (Envelopes.candidate_l q) n = part_l q n := by
  induction n with
  | zero => simp [prefix_l,Envelopes.candidate_l,part_l,h.first]
  | succ n ih =>
    have add : prefix_l (Envelopes.candidate_l q) (n+1) =
        prefix_l (Envelopes.candidate_l q) n + Envelopes.candidate_l q (n+1) :=
      Finset.sum_range_succ _ _
    have den : 0 < 1 - 2 * q (n+1) := by linarith [h.lt n]
    rw [add,ih,Envelopes.candidate_l,part_l]
    field_simp
    ring

theorem balanced_summable_l (pos : ∀ n, 0 < w n) (rate : Rates_l q)
    (eq : ∀ n, w n = 2*q n * prefix_l w n) : Summable w := by
  obtain ⟨s,u⟩ := Metric.tendsto_atTop.mp rate.finite.hasSum.tendsto_sum_nat
    (1/4) (by norm_num)
  have small m (l : s ≤ m) : ∑ i ∈ Finset.Ico s m, q i ≤ 1/4 := by
    rw [Finset.sum_Ico_eq_sub _ l]
    have a := u s le_rfl
    rw [Real.dist_eq,abs_lt] at a
    have e := rate.finite.sum_le_tsum (Finset.range m) (fun i _ => (rate.pos i).le)
    linarith
  let c := ∑ i ∈ Finset.range s, w i
  have pc : 0 ≤ c := Finset.sum_nonneg (fun i _ => (pos i).le)
  refine summable_of_sum_range_le (c := 2*c) (fun n => (pos n).le) (fun m => ?_)
  have pre i (l : i ≤ m) : (∑ j ∈ Finset.range i, w j) ≤ ∑ j ∈ Finset.range m, w j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l) (fun j _ _ => (pos j).le)
  rcases le_total s m with l|l
  · let S := ∑ j ∈ Finset.range m, w j
    have ps : 0 ≤ S := Finset.sum_nonneg (fun i _ => (pos i).le)
    have y : ∑ i ∈ Finset.Ico s m, w i ≤ ∑ i ∈ Finset.Ico s m, 2*q i*S := by
      apply Finset.sum_le_sum
      intro i v
      rw [eq i]
      exact mul_le_mul_of_nonneg_left (pre _ (Finset.mem_Ico.mp v).2)
        (mul_nonneg (by norm_num) (rate.pos i).le)
    rw [Finset.sum_Ico_eq_sub _ l,← Finset.sum_mul,← Finset.mul_sum] at y
    have e := mul_le_mul_of_nonneg_right (small m l) ps
    change S - c ≤ _ at y
    change S ≤ _
    linarith
  have e : (∑ i ∈ Finset.range m, w i) ≤ c :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l) (fun j _ _ => (pos j).le)
  linarith

theorem Rates_l.realize_l (h : Rates_l q) :
    ∃ p, Law_l p ∧ peak_l p = q := by
  let w := candidate_l q
  have eq n : w n = 2*q n * prefix_l w n := by
    unfold w
    rw [h.partial_l]
    rfl
  have s := balanced_summable_l h.weight_l h eq
  refine ⟨_,normalize_law_l h.weight_l s,?_⟩
  have m := s.tsum_pos (fun i => (h.weight_l i).le) 0 (h.weight_l 0)
  funext n
  have y : prefix_l (normalize_l w) n = prefix_l w n / ∑' i, w i := by
    simp only [prefix_l,normalize_l,div_eq_mul_inv,Finset.sum_mul]
  change peak_l (normalize_l w) n = q n
  rw [peak_l,y,normalize_l,← mul_div_assoc,div_div_div_cancel_right₀ m.ne']
  apply (div_eq_iff (mul_pos (by norm_num : (0:ℝ)<2) (prefix_pos_l h.weight_l n)).ne').mpr
  change w n = q n * (2 * prefix_l w n)
  rw [eq]
  ring

theorem rates_iff_l :
    (∃ p d, Law_l p ∧ (∀ i, 0 < d i) ∧ (∀ i, gain_l p d i = 1) ∧ peak_l p = q) ↔
      Rates_l q := by
  constructor
  · rintro ⟨p,d,hp,_,_,rfl⟩
    exact rates_law_l hp
  intro h
  obtain ⟨p,hp,y⟩ := h.realize_l
  let ones : Seq := fun _ => 1
  exact ⟨p,design_l p ones,hp,designed_pos_l hp.pos one_pos (fun _ => zero_le_one),
    fun n => congrFun (designed_gain_l hp.pos ones) n,y⟩

theorem unit_by_rate_l (hp : Law_l p) (all : ∀ i, gain_l p d i = 1) (n : ℕ) :
    d n = 1/peak_l p n - 1 := by
  have e : 1/peak_l p n = d n+1 :=
    (div_eq_iff ((rates_law_l hp).pos n).ne').mpr (by rw [mul_comm,peak_identity_l hp all])
  rw [e,add_sub_cancel_right]

end
end YesMetaZFC.Envelopes
