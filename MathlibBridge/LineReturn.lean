import LineLocks

/-! # 回到两段的时刻，两个正端点的编号逐层趋于同一条无穷序列 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

open MeasureTheory

variable {s : ℕ → ℝ} {c : Codes} {f p w : Plan} {t : ℝ} {A : Set ℝ}
  {i j d n k : ℕ}

structure Return_l (f : Plan) (n : ℕ) where
  time : ℕ
  a : ℕ
  b : ℕ
  e : ℕ
  late : n ≤ time
  high : left_l n < a
  ab : a ≤ b
  be : b ≤ e
  state : Urn.Gone_l f time = TwoPieces_l a b e

def returns_l (q : Good_l 3 f) (n : ℕ) : Return_l f n := Classical.choice (by
  obtain ⟨s,h⟩ := bounds_l q.1 (left_l n)
  obtain ⟨t,l,w⟩ := often_drop_l (k := 1) q.1 q.2 (s+n)
  obtain ⟨a,b,e,r,x,y,state⟩ := two_set_l (h t (by omega)) w
  exact ⟨⟨t,a,b,e,by omega,r,x,y,state⟩⟩)

theorem Return_l.read_lims_l (r : Return_l f n) (q : Function.Bijective f) (V : Table I) (j : I) :
    read_l V f r.time j = level_l V r.a j - level_l V r.b j + level_l V r.e j := by
  change VellemanReal.sums_l ((fun i => series_l V i j) ∘ f) r.time = _
  rw [VellemanReal.sums_total_l,Peak.two_sum_l _ q.1 r.state r.ab r.be]
  simp only [raw_sum_l]

theorem Return_l.keys_l (r : Return_l f n) (q : Function.Bijective f)
    (big : 3/2 < read_l (column_l c d) f r.time i) :
    c (owner_l r.a) d = i ∧ c (owner_l r.e) d = i := by
  rw [r.read_lims_l q] at big
  have lo := (col_small_l c d r.b i).1
  constructor
  · by_contra u
    have h : level_l (column_l c d) r.a i = 0 := by
      simp [level_l,column_l,u]
    linarith [(col_small_l c d r.e i).2]
  by_contra u
  have h : level_l (column_l c d) r.e i = 0 := by
    simp [level_l,column_l,u]
  linarith [(col_small_l c d r.a i).2]

variable {R : ∀ n, Return_l f n}

theorem late_returns_l (R : ∀ n, Return_l f n) :
    Tendsto (fun n => (R n).time) atTop atTop :=
  tendsto_atTop_mono (fun n => (R n).late) tendsto_id

theorem return_high_l (R : ∀ n, Return_l f n) :
    Tendsto (fun n => owner_l (R n).a) atTop atTop ∧
      Tendsto (fun n => owner_l (R n).e) atTop atTop := by
  have p (n : ℕ) := owns_l (R n).high
  exact ⟨tendsto_atTop_mono p tendsto_id,tendsto_atTop_mono
    (fun n => (p n).trans (owner_mono_l ((R n).ab.trans (R n).be))) tendsto_id⟩

theorem same_word_l (R : ∀ n, Return_l f n) (q : Good_l 3 f)
    (u : Uniform_l (read_l (lineTable_l s c) f) (line_l t)) :
    ∃ w : Plan, Tendsto (fun n => c (owner_l (R n).a)) atTop (𝓝 w) ∧
      Tendsto (fun n => c (owner_l (R n).e)) atTop (𝓝 w) := by
  choose w high using fix_column_l q u
  have both (d : ℕ) : ∀ᶠ n in atTop,
      c (owner_l (R n).a) d = w d ∧ c (owner_l (R n).e) d = w d := by
    filter_upwards [(late_returns_l R).eventually (high d)] with n a
    exact (R n).keys_l q.1 a
  refine ⟨w,tendsto_pi_nhds.mpr (fun d => ?_),tendsto_pi_nhds.mpr (fun d => ?_)⟩
  · rw [nhds_discrete,tendsto_pure]
    exact (both d).mono fun _ e => e.1
  rw [nhds_discrete,tendsto_pure]
  exact (both d).mono fun _ e => e.2

end
end YesMetaZFC.PeakLimits
