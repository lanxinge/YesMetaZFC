import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 双信封的相邻金额模型

第 n 对信封的金额差为 d n，取这对的概率为 p n，
随后等概率选择其中一个观察。只用有穷后验，不把不可积的
无条件净差写成一个实数期望。
-/

open Filter Topology

namespace YesMetaZFC.Envelopes
noncomputable section

abbrev Seq := ℕ → ℝ

structure Law_l (p : Seq) : Prop where
  pos : ∀ n, 0 < p n
  mass : HasSum p 1

def amount_l (d : Seq) (n : ℕ) := 1 + ∑ k ∈ Finset.range n, d k

def prev_l (p : Seq) : Seq
  | 0 => 0
  | n+1 => p n

def weight_l (p : Seq) (n : ℕ) := p n + prev_l p n
def obs_l (p : Seq) (n : ℕ) := weight_l p n / 2
def flux_l (p d : Seq) (n : ℕ) := p n * d n
def gain_l (p d : Seq) (n : ℕ) :=
  (flux_l p d n - prev_l (flux_l p d) n) / weight_l p n

variable {p d h : Seq}

theorem step_l (d : Seq) (n : ℕ) : amount_l d (n+1) = amount_l d n + d n := by
  rw [amount_l,amount_l,Finset.sum_range_succ]
  ring

theorem strict_amount_l (hd : ∀ n, 0 < d n) : StrictMono (amount_l d) :=
  strictMono_nat_of_lt_succ fun n => by rw [step_l]; exact lt_add_of_pos_right _ (hd n)

theorem weight_pos_l (hp : ∀ i, 0 < p i) (n : ℕ) : 0 < weight_l p n := by
  cases n with
  | zero => simpa only [weight_l,prev_l,add_zero] using hp 0
  | succ n => exact add_pos (hp _) (hp _)

theorem bottom_l (hp : ∀ i, 0 < p i) (d : Seq) : gain_l p d 0 = d 0 := by
  simp only [gain_l,flux_l,prev_l,weight_l,add_zero,sub_zero]
  exact mul_div_cancel_left₀ _ (hp _).ne'

theorem weighted_l (hp : ∀ i, 0 < p i) (d : Seq) (n : ℕ) :
    obs_l p n * gain_l p d n = (flux_l p d n - prev_l (flux_l p d) n) / 2 := by
  unfold obs_l gain_l
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (weight_pos_l hp _).ne']

theorem cutoff_l (hp : ∀ i, 0 < p i) (d : Seq) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), obs_l p i * gain_l p d i = flux_l p d n/2 := by
  induction n with
  | zero => simp [weighted_l hp,prev_l]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,weighted_l hp,prev_l]
    ring

theorem positive_iff_l (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i) :
    (∀ n, 0 < gain_l p d n) ↔ StrictMono (flux_l p d) := by
  constructor
  · intro w
    apply strictMono_nat_of_lt_succ
    intro n
    have q := w (n+1)
    rw [gain_l,prev_l,lt_div_iff₀ (weight_pos_l hp _)] at q
    linarith
  intro w n
  cases n with
  | zero => rw [bottom_l hp]; exact hd 0
  | succ n =>
    rw [gain_l,prev_l]
    exact div_pos (sub_pos.mpr (w (Nat.lt_succ_self n))) (weight_pos_l hp _)

theorem divergent_l (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i)
    (w : ∀ n, 0 ≤ gain_l p d n) : ¬ Summable (flux_l p d) := by
  have mono : Monotone (flux_l p d) := monotone_nat_of_le_succ fun n => by
    have h := w (n+1)
    rw [gain_l,prev_l,le_div_iff₀ (weight_pos_l hp _)] at h
    linarith
  have high : 0 < flux_l p d 0 := mul_pos (hp _) (hd _)
  intro s
  obtain ⟨k,v⟩ := Metric.tendsto_atTop.mp s.tendsto_atTop_zero _ high
  have e := v k le_rfl
  rw [Real.dist_eq,sub_zero] at e
  exact (mono (Nat.zero_le k)).not_gt ((le_abs_self _).trans_lt e)

def normalize_l (w : Seq) (n : ℕ) := w n / ∑' i, w i

theorem normalize_law_l {w : Seq} (v : ∀ n, 0 < w n) (s : Summable w) :
    Law_l (normalize_l w) := by
  have d := s.tsum_pos (fun i => (v i).le) 0 (v 0)
  refine ⟨fun n => div_pos (v n) d,?_⟩
  have h := s.hasSum.div_const (∑' n, w n)
  rw [div_self d.ne'] at h
  exact h

theorem gain_scale_l {w : Seq} (v : ∀ n, 0 < w n) (s : Summable w) (d : Seq) :
    gain_l (normalize_l w) d = gain_l w d := by
  have m := s.tsum_pos (fun i => (v i).le) 0 (v 0)
  have wt n : weight_l (normalize_l w) n = weight_l w n / ∑' i, w i := by
    cases n with
    | zero => simp [weight_l,normalize_l,prev_l]
    | succ n => simp only [weight_l,normalize_l,prev_l,add_div]
  have fl n : flux_l (normalize_l w) d n = flux_l w d n / ∑' i, w i := by
    simp only [flux_l,normalize_l,div_mul_eq_mul_div]
  have pre n : prev_l (flux_l (normalize_l w) d) n =
      prev_l (flux_l w d) n / ∑' i, w i := by
    cases n with
    | zero => simp [prev_l]
    | succ n => exact fl n
  funext n
  rw [gain_l,gain_l,wt,fl,pre,← sub_div,div_div_div_cancel_right₀ m.ne']

theorem reciprocal_l (hp : Law_l p) (hd : ∀ i, 0 < d i)
    (h : ∀ n, 0 ≤ gain_l p d n) : Summable (fun n => 1 / d n) := by
  have mono : Monotone (flux_l p d) := monotone_nat_of_le_succ fun n => by
    have e := h (n+1)
    rw [gain_l,prev_l,le_div_iff₀ (weight_pos_l hp.pos _)] at e
    linarith
  have q : 0 < flux_l p d 0 := mul_pos (hp.pos _) (hd _)
  apply Summable.of_nonneg_of_le (fun n => div_nonneg zero_le_one (hd n).le)
    _ (hp.mass.summable.div_const (flux_l p d 0))
  intro n
  rw [div_le_div_iff₀ (hd n) q,one_mul]
  exact mono (Nat.zero_le n)

def ramp_l (n : ℕ) : ℝ := 2 - 1/((n : ℝ)+1)

theorem ramp_pos_l (n : ℕ) : 0 < ramp_l n := by
  have h : (1 : ℝ) / (n+1) ≤ 1 := div_le_self zero_le_one (by simp)
  unfold ramp_l
  linarith

theorem ramp_lt_l (n : ℕ) : ramp_l n < 2 := by
  unfold ramp_l
  exact sub_lt_self _ (by positivity)

theorem ramp_increasing_l : StrictMono ramp_l := by
  intro i j l
  unfold ramp_l
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_left (Nat.cast_lt.mpr l) _)) _

/-- 允许某个全支撑概率分布在每个金额都严格偏向交换的充要条件。
弱不等式下的必要性已足以得到同一个阈值。 -/
theorem strict_exchange_iff_l (hd : ∀ i, 0 < d i) :
    (∃ p, Law_l p ∧ ∀ n, 0 < gain_l p d n) ↔ Summable (fun n => 1/d n) := by
  constructor
  · rintro ⟨p,hp,g⟩
    exact reciprocal_l hp hd (fun n => (g n).le)
  intro h
  let w n := ramp_l n / d n
  have pos n : 0 < w n := div_pos (ramp_pos_l _) (hd _)
  have s : Summable w := by
    refine Summable.of_nonneg_of_le (fun n => (pos n).le) ?_ (h.mul_left 2)
    intro n
    simp only [← mul_div_assoc,mul_one]
    exact (div_le_div_iff_of_pos_right (hd n)).mpr (ramp_lt_l n).le
  refine ⟨normalize_l w,normalize_law_l pos s,?_⟩
  rw [gain_scale_l pos s,positive_iff_l pos hd]
  have eq : flux_l w d = ramp_l := by
    funext n
    exact div_mul_cancel₀ _ (hd n).ne'
  rw [eq]
  exact ramp_increasing_l

end
end YesMetaZFC.Envelopes
