import PeakRealize

/-! # 从三段的可见极值提取一列候选值 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

variable {V : Table Cell} {s : ℕ → ℝ} {c : Codes} {f : Plan} {t : ℝ}
  {L : Cell → ℝ} {A B : Set ℝ} {i j k n d : ℕ}

theorem uniform_weak_l (u : Uniform_l V L) : Weak_l V L := by
  intro i
  apply Metric.tendsto_atTop.mpr
  intro ε p
  obtain ⟨n,h⟩ := u ε p
  exact ⟨n,fun t l => by rw [Real.dist_eq]; exact h t l i⟩

theorem three_end_l (q : Good_l 3 f) (V : Table Cell) (n : ℕ) :
    ∃ t a b d : ℕ, n ≤ t ∧ n ≤ owner_l a ∧
      ∀ j, read_l V f t j = level_l V a j-level_l V b j+level_l V d j := by
  obtain ⟨s,h⟩ := bounds_l q.1 (left_l n)
  obtain ⟨t,l,w⟩ := often_drop_l (k := 1) q.1 q.2 (s+n)
  obtain ⟨a,b,d,r,x,y,e⟩ := two_set_l (h t (by omega)) w
  have high : n ≤ owner_l a := le_of_not_gt fun z =>
    (where_l a).2.not_ge ((starts_l.le_l z).trans r.le)
  refine ⟨t,a,b,d,by omega,high,fun j => ?_⟩
  change VellemanReal.sums_l ((fun i => series_l V i j) ∘ f) t = _
  rw [VellemanReal.sums_total_l,Peak.two_sum_l _ q.1.1 e x y]
  simp only [raw_sum_l]

def view_l (V : Table Cell) (t : ℝ) (n : ℕ) : ℝ :=
  dot_l t (level_l V n first) (level_l V n second)

theorem active_view_l (a : owner_l n % 4 = 0) :
    view_l (coded_l s c) t n =
      fraction_l n * dot_l t (X_l (s (owner_l n))) (Y_l (s (owner_l n))) := by
  simp only [view_l,dot_l,level_l,coded_l,a,ite_true,row_l,first,second,frame_l]
  ring

theorem idle_view_l (a : ¬ owner_l n % 4 = 0) :
    view_l (coded_l s c) t n = 0 := by
  simp [view_l,dot_l,level_l,coded_l,a,(aux_zero_l _).1,(aux_zero_l _).2]

theorem Source_l.view_lims_l (src : Source_l A B s c) (z : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    0 ≤ view_l (coded_l s c) t n ∧ view_l (coded_l s c) t n ≤ fraction_l n ∧
    view_l (coded_l s c) t n ≤ 1 := by
  obtain ⟨lo,hi⟩ := fraction_bounds_l n
  by_cases e : owner_l n % 4 = 0
  · rw [active_view_l e]
    obtain ⟨u,v,_⟩ := arc_l (src.band (owner_l n)) z
    have m := mul_le_of_le_one_right lo v
    exact ⟨mul_nonneg lo (by linarith),m,m.trans hi⟩
  rw [idle_view_l e]
  exact ⟨le_rfl,lo,zero_le_one⟩

theorem Source_l.view_error_l (src : Source_l A B s c) (z : t ∈ Set.Icc (0:ℝ) 1)
    (pos : 0 < view_l (coded_l s c) t n) :
    (s (owner_l n)-t)^2 ≤ 16 * (1-view_l (coded_l s c) t n) := by
  have e : owner_l n % 4 = 0 := Classical.byContradiction fun h => pos.ne' (idle_view_l h)
  rw [active_view_l e]
  obtain ⟨l,_,w⟩ := arc_l (src.band (owner_l n)) z
  have q := mul_le_of_le_one_left (le_trans (by norm_num : (0:ℝ) ≤ 7/8) l)
    (fraction_bounds_l n).2
  linarith

theorem Source_l.mark_l (src : Source_l A B s c) (z : t ∈ Set.Icc (0:ℝ) 1)
    (n i j : ℕ) : 0 ≤ level_l (coded_l s c) n (digit i j) ∧
      level_l (coded_l s c) n (digit i j) ≤ 2*view_l (coded_l s c) t n := by
  obtain ⟨l,r⟩ := mark_pos_l s c (owner_l n) i j
  refine ⟨mul_nonneg (fraction_bounds_l _).1 l,?_⟩
  by_cases e : owner_l n % 4 = 0
  · have a := (arc_l (src.band (owner_l n)) z).1
    rw [active_view_l e,← mul_assoc,mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith : coded_l s c (owner_l n) (digit i j) ≤ _)
      (fraction_bounds_l _).1
  simp [idle_view_l e,level_l,coded_l,e,aux_l,digit,guard]

theorem mark_value_l (s : ℕ → ℝ) (c : Codes) (e : owner_l n % 4 = 0)
    (late : d < owner_l n) :
    level_l (coded_l s c) n (digit d (c (owner_l n) d)) = fraction_l n * height_l d := by
  simp [level_l,coded_l,e,row_l,digit,frame_l,late]

end
end YesMetaZFC.PeakLimits
