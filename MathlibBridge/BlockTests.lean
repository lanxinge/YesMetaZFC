import Band
import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Align

/-! # 用一个批次的正项和许多等额小负项构造共同保和的测试族 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

open Urn

variable {b g T F σ f v : Plan} {w x : ℕ → ℝ} {n k i : ℕ}

structure Weights_l (F : Plan) (w : ℕ → ℝ) : Prop where
  bounds : ∀ k, 0 ≤ w k ∧ w k ≤ 1
  null : Tendsto w atTop (𝓝 0)
  high : ∀ k n, k ≤ F n → 1/((n : ℝ)+1) ≤ w k

theorem weights_l (F : Plan) : ∃ w, Weights_l F w := by
  have pick (k : ℕ) : ∃ n, k < major_l F (n+1) :=
    ⟨k,by rw [major_l]; have h : k ≤ major_l F k := by
            induction k with
            | zero => exact le_rfl
            | succ k ih => rw [major_l]; omega
          omega⟩
  let r k := Nat.find (pick k)
  let w k := 1/((r k : ℝ)+1)
  have ht : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    refine eventually_atTop.mpr ⟨major_l F j,fun k l => ?_⟩
    have a : k < major_l F (r k+1) := Nat.find_spec (pick k)
    exact le_of_not_gt fun no => a.not_ge ((major_mono_l F no).trans l)
  refine ⟨w,fun k => ⟨by unfold w; positivity,?_⟩,?_,?_⟩
  · unfold w
    exact div_le_self (by norm_num) (by simp)
  · exact tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  intro k n u
  have h : r k ≤ n := Nat.find_min' (pick k)
    (u.trans_lt (major_above_l F (Nat.lt_succ_self n)))
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

structure Wave_l (g T : Plan) (w x : ℕ → ℝ) : Prop where
  head : ∀ k, x (g k) = w k
  rest : ∀ k i, g k < i → i < g (k+1) → x i = -(w k / T k)

theorem wave_l (u : Batch_l b g T) (w : ℕ → ℝ) : ∃ x, Wave_l g T w x := by
  choose j hj using u.starts_l.index_l
  have same k i (l : g k ≤ i) (a : i < g (k+1)) : j i = k := by
    rcases lt_trichotomy (j i) k with s|s|s
    · exact ((hj i).2.not_ge ((u.starts_l.le_l s).trans l)).elim
    · exact s
    exact (a.not_ge ((u.starts_l.le_l s).trans (hj i).1)).elim
  let x i := if i = g (j i) then w (j i) else -(w (j i) / (T (j i) : ℝ))
  refine ⟨x,fun k => ?_,fun k i l a => ?_⟩
  · simp [x,same k (g k) le_rfl (u.starts_l.2 k)]
  simp [x,same k i l.le a,l.ne']

theorem Wave_l.segment_l (v : Wave_l g T w x) (u : Batch_l b g T)
    (k s : ℕ) (h : s ≤ T k) :
    sums_l x (g k+1+s) = sums_l x (g k)+w k - (s : ℝ)*(w k / T k) := by
  induction s with
  | zero => simp [sums_l,Finset.sum_range_succ,v.head]
  | succ s ih =>
    have last := v.rest k (g k+1+s) (by omega) (by rw [u.next]; omega)
    rw [show g k+1+s.succ = g k+1+s+1 by omega,sums_l,Finset.sum_range_succ,← sums_l,
      ih (by omega),last,Nat.cast_succ,add_mul,one_mul]
    linarith

theorem Wave_l.zero_l (v : Wave_l g T w x) (u : Batch_l b g T) (k : ℕ) :
    sums_l x (g k) = 0 := by
  induction k with
  | zero => simp [u.start,sums_l]
  | succ k ih =>
    have d : (0 : ℝ) < T k := by exact_mod_cast u.pos_l k
    rw [u.next,v.segment_l u k _ le_rfl,ih,mul_div_cancel₀ _ d.ne']
    simp

theorem Wave_l.limit_l (v : Wave_l g T w x) (u : Batch_l b g T) (h : Weights_l F w) :
    Ordered_l x 0 := by
  apply Metric.tendsto_atTop.mpr
  intro ε p
  obtain ⟨K,q⟩ := Metric.tendsto_atTop.mp h.null ε p
  refine ⟨g K,fun i l => ?_⟩
  obtain ⟨k,b1,b2,b3⟩ := u.starts_l.here_l l
  change dist (sums_l x i) 0 < ε
  rcases eq_or_lt_of_le b2 with e|e
  · rw [← e,v.zero_l u,dist_self]
    exact p
  let s := i-(g k+1)
  have small : s ≤ T k := by rw [u.next k] at b3; unfold s; omega
  have d : (0 : ℝ) < T k := by exact_mod_cast u.pos_l k
  have z := div_nonneg (h.bounds k).1 d.le
  have lo := mul_nonneg (Nat.cast_nonneg (α := ℝ) s) z
  have hi := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr small) z
  rw [mul_div_cancel₀ _ d.ne'] at hi
  have wε := q k b1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (h.bounds k).1] at wε
  rw [show i = g k+1+s by unfold s; omega,v.segment_l u k s small,v.zero_l u,
    Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

theorem Wave_l.lower_l (z : Wave_l g T w x) (u : Batch_l b g T) (h : Weights_l F w)
    (i : ℕ) : -1 ≤ x i := by
  obtain ⟨k,l,r⟩ := u.starts_l.index_l i
  rcases eq_or_lt_of_le l with e|e
  · rw [← e,z.head]
    linarith [(h.bounds k).1]
  rw [z.rest _ _ e r]
  have d : (1 : ℝ) ≤ T k := by exact_mod_cast u.pos_l k
  exact neg_le_neg ((div_le_self (h.bounds k).1 d).trans (h.bounds k).2)

theorem Wave_l.late_l (z : Wave_l g T w x) (u : Batch_l b g T) (h : Weights_l F w)
    (l : g n ≤ i) : -(1/(T n : ℝ)) ≤ x i := by
  obtain ⟨k,a,s,r⟩ := u.starts_l.here_l l
  have d : (0 : ℝ) < T n := by exact_mod_cast u.pos_l _
  rcases eq_or_lt_of_le s with e|e
  · rw [← e,z.head]
    exact (neg_nonpos.mpr (by positivity)).trans (h.bounds _).1
  rw [z.rest _ _ e r]
  exact neg_le_neg (div_le_div₀ zero_le_one (h.bounds k).2 d
    (Nat.cast_le.mpr (u.mono_l a)))

noncomputable def charge_l (P : Masks.Bits) (a : ℝ) (i : ℕ) : ℝ := by
  classical
  exact if P i then a else 0

theorem charge_sum_l (P : Masks.Bits) (a : ℝ) (t : ℕ) :
    sums_l (charge_l P a) t = (tally_l P t : ℝ)*a := by
  classical
  induction t with
  | zero => simp [sums_l,tally_l]
  | succ t ih =>
    rw [sums_l,Finset.sum_range_succ,← sums_l,ih,tally_l]
    by_cases e : P t
    · simp [charge_l,e,add_mul]
    simp [charge_l,e]

theorem Wave_l.term_lower_l (z : Wave_l g T w x) (u : Batch_l b g T) (h : Weights_l F w)
    (p : v i ≤ F n) :
    charge_l (Main_l g v n) (1/((n : ℝ)+1)) i -
      charge_l (Early_l g v n) 1 i - 1/(T n : ℝ) ≤ x (v i) := by
  classical
  have nn : (0 : ℝ) ≤ 1/(T n : ℝ) := by positivity
  by_cases early : Early_l g v n i
  · have no : ¬ Main_l g v n i := fun e => (not_le.mpr early) e.1
    simp only [charge_l,early,no,ite_true,ite_false]
    linarith [z.lower_l u h (v i)]
  have late : g n ≤ v i := le_of_not_gt early
  by_cases yes : Main_l g v n i
  · simp only [charge_l,early,yes,ite_true,ite_false]
    obtain ⟨k,e⟩ := yes.2
    have l := (u.starts_l.high_l k).trans (e.le.trans p)
    rw [← e,z.head]
    linarith [h.high _ _ l]
  simp only [charge_l,early,yes,ite_false]
  linarith [z.late_l u h late]

theorem Wave_l.high_l (z : Wave_l g T w x) (u : Batch_l b g T) (h : Weights_l F w)
    (p : ∀ i, i < T n → v i ≤ F n)
    (early : tally_l (Early_l g v n) (T n) ≤ g n)
    (many : (n+1)*(g n+n+3) ≤ tally_l (Main_l g v n) (T n)) :
    (n : ℝ)+2 ≤ sums_l (x ∘ v) (T n) := by
  have lower := Finset.sum_le_sum (s := Finset.range (T n)) (fun i a =>
    z.term_lower_l u h (p i (Finset.mem_range.mp a)))
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← sums_l,← sums_l,charge_sum_l,
    charge_sum_l,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at lower
  have d : (0 : ℝ) < T n := by exact_mod_cast u.pos_l _
  rw [mul_div_cancel₀ _ d.ne',mul_one] at lower
  have e := Nat.cast_le (α := ℝ) |>.mpr early
  have m : (n+1 : ℝ)*(g n+n+3) ≤ (tally_l (Main_l g v n) (T n) : ℝ) := by exact_mod_cast many
  have q := mul_le_mul_of_nonneg_right m (show 0 ≤ 1/((n : ℝ)+1) by positivity)
  rw [mul_comm _ ((g n : ℝ)+n+3),mul_assoc,mul_div_cancel₀ _ (by positivity)] at q
  simp only [sums_l,Function.comp_apply]
  linarith

/-- 时刻 T 和共同的自由排列 σ 只依赖允许的段数表。
任取 F 后，测试族在 σ 下全部取和零。每个合法 f 给出一张函数 G，
F 的哪一行越过 G，该行就发生一次大读数。 -/
theorem test_family_l {ι : Type*} (loss : ¬ BoundedLoss_l b) :
    ∃ (T σ : Plan), Function.Bijective σ ∧ ∀ F : ι → Plan,
      ∃ a : ι → ℕ → ℝ, (∀ j, Ordered_l (a j ∘ σ) 0) ∧
      ∀ f : Plan, Function.Bijective f → Within_l b f → ∃ G : Plan, ∀ j n,
        G n ≤ F j n → (n : ℝ)+2 ≤ sums_l (a j ∘ f) (T n) := by
  obtain ⟨g,T,u⟩ := batch_l loss
  obtain ⟨σ,πσ,place⟩ := u.placement_l
  let e := Equiv.ofBijective σ πσ
  have undo (i : ℕ) : e.symm (σ i) = i := e.symm_apply_apply _
  have redo (i : ℕ) : σ (e.symm i) = i := e.apply_symm_apply _
  refine ⟨T,σ,πσ,fun F => ?_⟩
  choose w weight using fun j => weights_l (F j)
  choose x wave using fun j => wave_l u (w j)
  let a (j : ι) (k : ℕ) := x j (e.symm k)
  refine ⟨a,fun j => ?_,fun f πf cap => ?_⟩
  · have same : a j ∘ σ = x j := funext fun i => congrArg (x j) (undo i)
    rw [same]
    exact (wave j).limit_l u (weight j)
  let v i := e.symm (f i)
  choose G limit using fun n => finite_bound_l v (T n)
  refine ⟨G,fun j n l => ?_⟩
  have eq i : σ (v i) = f i := redo _
  obtain ⟨early,many⟩ := u.count_l place πf.1 cap eq n
  exact (wave j).high_l u (weight j) (fun i h => (limit n i h).le.trans l) early many

end YesMetaZFC.VellemanReal
