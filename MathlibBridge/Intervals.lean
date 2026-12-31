import Bounding
import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Epochs

/-! # 将大读数的强制范围从孤立时刻扩大到任意晚的整段时间 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

open Urn

variable {b d g T F σ f v : Plan} {w x : ℕ → ℝ} {n k i j t m : ℕ}

theorem head_count_l (u : Starts_l g) (n : ℕ) : tally_l (Head_l g) (g n) ≤ n := by
  have strict : Strict_l g := fun _ _ h => (u.2 _).trans_le (u.le_l h)
  have eq := gone_count_l (n := n) (b := g n) strict.injective_l (fun i l => strict _ _ l)
  refine (tally_mono_l ?_).trans eq.le
  rintro i l ⟨k,rfl⟩
  exact ⟨k,lt_of_not_ge (fun v => l.not_ge (u.le_l v)),rfl⟩

noncomputable def deduction_l (g : Plan) (x : ℕ → ℝ) (n i : ℕ) :=
  if i < g n then charge_l (Head_l g) 1 i - x i else 0

theorem Wave_l.below_l (z : Wave_l g T w x) (u : Batch_l b g T) (h : Weights_l F w)
    (i : ℕ) : x i ≤ charge_l (Head_l g) 1 i := by
  classical
  by_cases yes : Head_l g i
  · simp only [charge_l,yes,ite_true]
    obtain ⟨k,rfl⟩ := yes
    rw [z.head]
    exact (h.bounds k).2
  simp only [charge_l,yes,ite_false]
  obtain ⟨k,l,r⟩ := u.starts_l.index_l i
  have e : g k < i := lt_of_le_of_ne l (fun a => yes ⟨_,a⟩)
  rw [z.rest _ _ e r]
  exact neg_nonpos.mpr (div_nonneg (h.bounds k).1 (Nat.cast_nonneg _))

theorem Wave_l.overhead_l (z : Wave_l g T w x) (u : Batch_l b g T)
    (h : Weights_l F w) (inj : Function.Injective v) (n t : ℕ) :
    sums_l (deduction_l g x n ∘ v) t ≤ (n : ℝ) := by
  classical
  let D i := charge_l (Head_l g) 1 i - x i
  let B := (Finset.range t).image v
  have sub : B.filter (fun i => i < g n) ⊆ Finset.range (g n) :=
    fun _ y => Finset.mem_range.mpr (Finset.mem_filter.mp y).2
  have w1 : (∑ i ∈ B.filter (fun i => i < g n), D i) ≤ ∑ i ∈ Finset.range (g n), D i :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sub_nonneg.mpr (z.below_l u h _))
  have w2 : sums_l (deduction_l g x n ∘ v) t ≤
      ∑ i ∈ Finset.range (g n), (charge_l (Head_l g) 1 i - x i) := by
    rw [Finset.sum_filter] at w1
    rw [sums_l,show (deduction_l g x n ∘ v) =
      (fun i => deduction_l g x n (v i)) from rfl,← Finset.sum_image inj.injOn]
    exact w1
  rw [Finset.sum_sub_distrib,← sums_l,← sums_l,charge_sum_l,z.zero_l u,mul_one,sub_zero] at w2
  exact w2.trans (Nat.cast_le.mpr (head_count_l u.starts_l n))

theorem Wave_l.each_l (z : Wave_l g T w x) (u : Batch_l b g T)
    (h : Weights_l F w) (l : m ≤ n) (p : v i ≤ F m) :
    charge_l (Regular_l g v) (1/((n : ℝ)+1)) i -
      deduction_l g x n (v i) - 1/(T n : ℝ) ≤ x (v i) := by
  classical
  have nn : (0 : ℝ) ≤ 1/(T n : ℝ) := by positivity
  have de : 0 ≤ deduction_l g x n (v i) := by
    unfold deduction_l
    split
    · exact sub_nonneg.mpr (z.below_l u h _)
    exact le_rfl
  by_cases yes : Regular_l g v i
  · simp only [charge_l,yes,ite_true]
    obtain ⟨k,e⟩ := yes
    have r := h.high k m ((u.starts_l.high_l k).trans (e.le.trans p))
    have a : 1/((n : ℝ)+1) ≤ x (v i) := by
      rw [← e,z.head]
      exact (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr l) _)).trans r
    linarith
  simp only [charge_l,yes,ite_false]
  by_cases early : v i < g n
  · have no : ¬ Head_l g (v i) := yes
    simp only [deduction_l,early,ite_true,charge_l,no,ite_false]
    linarith
  rw [deduction_l,ite_eq_right early]
  linarith [z.late_l u h (le_of_not_gt early)]

theorem Wave_l.all_steps_l (z : Wave_l g T w x) (u : Batch_l b g T)
    (h : Weights_l F w) (inj : Function.Injective v) (l : m ≤ n) (lt : t ≤ T n)
    (p : ∀ i, i < t → v i ≤ F m)
    (many : (n+1)*(n+n+3) ≤ tally_l (Regular_l g v) t) :
    (n : ℝ)+2 ≤ sums_l (x ∘ v) t := by
  have lower := Finset.sum_le_sum (s := Finset.range t) (fun i a =>
    z.each_l u h l (p i (Finset.mem_range.mp a)))
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← sums_l,charge_sum_l,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at lower
  have d1 : (0 : ℝ) < T n := by exact_mod_cast u.pos_l _
  have c := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr lt)
    (show 0 ≤ 1/(T n : ℝ) by positivity)
  rw [mul_div_cancel₀ _ d1.ne'] at c
  have cost := z.overhead_l u h inj n t
  have a : (n+1 : ℝ)*(n+n+3) ≤ (tally_l (Regular_l g v) t : ℝ) := by exact_mod_cast many
  have q := mul_le_mul_of_nonneg_right a (show 0 ≤ 1/((n : ℝ)+1) by positivity)
  rw [mul_comm _ ((n : ℝ)+n+3),mul_assoc,mul_div_cancel₀ _ (by positivity)] at q
  simp only [sums_l,Function.comp_apply] at cost ⊢
  linarith

/-- 第 n 段中每个时刻的大读数，都能由第 m 个参数的上界保证，m 可早于 n。
这允许在候选子列跳过任意多段之后仍能反推函数族的上界。 -/
theorem interval_tests_l {ι : Type*} (loss : ¬ BoundedLoss_l b) :
    ∃ (d σ : Plan), Stages_l b d ∧ Function.Bijective σ ∧ ∀ F : ι → Plan,
      ∃ a : ι → ℕ → ℝ, (∀ j, Ordered_l (a j ∘ σ) 0) ∧
      ∀ f : Plan, Function.Bijective f → Within_l b f → ∃ G : Plan,
      ∀ j m n t, m ≤ n → d (n+1) ≤ t → t < d (n+2) →
        G n ≤ F j m → (n : ℝ)+2 ≤ sums_l (a j ∘ f) t := by
  obtain ⟨d,s⟩ := stages_l loss
  obtain ⟨g,T,u,wait⟩ := batches_after_l d
  obtain ⟨σ,πσ,place⟩ := u.placement_l
  let e := Equiv.ofBijective σ πσ
  have undo (i : ℕ) : e.symm (σ i) = i := e.symm_apply_apply _
  have redo (i : ℕ) : σ (e.symm i) = i := e.apply_symm_apply _
  refine ⟨d,σ,s,πσ,fun F => ?_⟩
  choose w weight using fun j => weights_l (F j)
  choose x wave using fun j => wave_l u (w j)
  let a (j : ι) (k : ℕ) := x j (e.symm k)
  refine ⟨a,fun j => ?_,fun f πf cap => ?_⟩
  · have same : a j ∘ σ = x j := funext fun i => congrArg (x j) (undo i)
    rw [same]
    exact (wave j).limit_l u (weight j)
  let v i := e.symm (f i)
  have inj : Function.Injective v := e.symm.injective.comp πf.1
  choose G limit using fun n => finite_bound_l v (d (n+2))
  refine ⟨G,fun j m n t l start stop hit => ?_⟩
  have eq i : σ (v i) = f i := redo _
  have plenty := s.count_l u wait place πf.1 cap eq start stop
  exact (wave j).all_steps_l u (weight j) inj l (stop.le.trans (wait n))
    (fun i h => (limit n i (h.trans stop)).le.trans hit) plenty

end YesMetaZFC.VellemanReal
