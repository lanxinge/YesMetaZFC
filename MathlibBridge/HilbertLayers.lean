import HilbertDeposit

/-! # 每层的所有有界测试共享同一个有限选择集 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

def test (s : Finset Entry) (d : ℕ) (g : ℕ → ℝ) :=
  ∑ e ∈ s, if e.1.1 = d then expect (feed e) * g e.1.2 else 0

def localMean (s : Finset Entry) (d i : ℕ) := expect (value (visits s (d,i)))

theorem test_expand (s : Finset Entry) (d : ℕ) (g : ℕ → ℝ)
    (I : Finset ℕ) (sub : names s ⊆ I) :
    test s d g = ∑ i ∈ I, localMean s d i * g i := by
  unfold test localMean
  simp only [visits_value,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := I)]
  apply Finset.sum_congr rfl
  intro e he
  have hs : e.1.2 ∈ I := sub (Finset.mem_image.mpr ⟨e,he,rfl⟩)
  by_cases hd : e.1.1 = d
  · rw [ite_eq_left hd,Finset.sum_eq_single_of_mem e.1.2 hs]
    · rw [ite_eq_left (show e.1 = (d,e.1.2) from Prod.ext hd rfl)]
    intro i _ ne
    rw [ite_eq_right (show e.1 ≠ (d,i) from fun v => ne (congrArg Prod.snd v).symm),map_zero,
      zero_mul]
  rw [ite_eq_right hd,Finset.sum_eq_zero]
  intro i _
  rw [ite_eq_right (show e.1 ≠ (d,i) from fun v => hd (congrArg Prod.fst v)),map_zero,zero_mul]

def picks (s : Finset Entry) (d : ℕ) :=
  (names s).filter fun i => pick (visits s (d,i)) = 1

theorem picked {s : Finset Entry} {d i : ℕ} :
    i ∈ picks s d ↔ pick (visits s (d,i)) = 1 := by
  rw [picks,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_contra u
  rw [unseen u,pick_empty] at h
  omega

variable {v : Bank} {π : ℕ → Entry} {y : Room}

theorem Settles.stage (w : Settles v π y) (z : privatePart y = 0) (d : ℕ) :
    ∃ s, ∀ n, s ≤ n → ∀ i, |localMean (selected π n) d i -
      (if i ∈ picks (selected π s) d then 1 else 0)| ≤ error (visits (selected π n) (d,i)) := by
  obtain ⟨s,h⟩ := eventually_atTop.mp ((w.row z d).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)))
  refine ⟨s,fun n l i => ?_⟩
  have walk := selections_walk w.1.2 (d,i)
  have small n (u : s ≤ n) := (cell_bound v (selected π n) d i).trans_lt (h n u)
  have bound := walk.estimate small n l
  have a := walk.bit small (w.cell z d i)
  unfold localMean
  rcases a with a|a
  · rw [ite_eq_right (fun e => by rw [picked,a] at e; omega)]
    rw [a,Int.cast_zero] at bound
    exact bound
  rw [ite_eq_left (picked.mpr a)]
  rw [a,Int.cast_one] at bound
  exact bound

theorem test_bound {s : Finset Entry} {d : ℕ} {p : Finset ℕ}
    (v : Bank) (h : ∀ i, |localMean s d i - (if i ∈ p then 1 else 0)| ≤ error (visits s (d,i)))
    {g : ℕ → ℝ} (small : ∀ i, |g i| ≤ 1) :
    |test s d g - ∑ i ∈ p, g i| ≤ rowError v s d := by
  let I := names s ∪ p
  have a : (∑ i ∈ p, g i) = ∑ i ∈ I, (if i ∈ p then (1:ℝ) else 0)*g i := by
    simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    have e : I.filter (fun i => i ∈ p) = p := by ext; simp [I]
    rw [e]
  rw [a,test_expand _ _ _ I Finset.subset_union_left,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (layer_bound v s d I)
  rw [← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (small i)).trans (h i)

theorem Settles.layers (w : Settles v π y) (z : privatePart y = 0) (d : ℕ) :
    ∃ p : Finset ℕ, ∀ g : ℕ → ℝ, (∀ i, |g i| ≤ 1) →
      Tendsto (fun n => test (selected π n) d g) atTop (𝓝 (∑ i ∈ p, g i)) := by
  obtain ⟨s,u⟩ := w.stage z d
  refine ⟨picks (selected π s) d,fun g small => Metric.tendsto_nhds.mpr (fun ε pos => ?_)⟩
  filter_upwards [eventually_ge_atTop s,(w.row z d).eventually (gt_mem_nhds pos)] with n l e
  rw [Real.dist_eq]
  exact (test_bound v (u n l) small).trans_lt e

end
end YesMetaZFC.HilbertRange
