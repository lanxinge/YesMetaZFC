import PeakProjection

/-! # 把可见极限还原为候选参数和真实见证 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

variable {A B : Set ℝ} {s : ℕ → ℝ} {c : Codes} {f k a b d : Plan}
  {t : ℝ} {L : Cell → ℝ} {V : Table Cell}

structure Shots_l (V : Table Cell) (f k a b d : Plan) : Prop where
  late : ∀ n, n ≤ k n
  high : ∀ n, n ≤ owner_l (a n)
  read : ∀ n i, read_l V f (k n) i = level_l V (a n) i - level_l V (b n) i + level_l V (d n) i

theorem shots_l (V : Table Cell) (q : Good_l 3 f) : ∃ k a b d, Shots_l V f k a b d := by
  choose k a b d h using three_end_l q V
  exact ⟨k,a,b,d,fun n => (h n).1,fun n => (h n).2.1,fun n => (h n).2.2⟩

theorem Shots_l.timing_l (z : Shots_l V f k a b d) :
    Tendsto k atTop atTop ∧ Tendsto (owner_l ∘ a) atTop atTop :=
  ⟨tendsto_atTop_mono z.late tendsto_id,tendsto_atTop_mono z.high tendsto_id⟩

theorem Shots_l.visible_l (z : Shots_l V f k a b d)
    (w : Weak_l (read_l V f) L) (arc : Plane_l t L) :
    Tendsto (fun n => view_l V t (a n) - view_l V t (b n) + view_l V t (d n))
      atTop (𝓝 2) := by
  have m1 := (w first).comp z.timing_l.1
  have m2 := (w second).comp z.timing_l.1
  have lim := ((tendsto_const_nhds (x := X_l t)).mul m1).add
    ((tendsto_const_nhds (x := Y_l t)).mul m2)
  have endval : X_l t * L first + Y_l t * L second = 2 := by
    have e := circle_l t
    unfold dot_l at e
    rw [arc.1,arc.2]
    linarith
  rw [endval] at lim
  apply lim.congr'
  apply Eventually.of_forall
  intro n
  simp only [Function.comp_apply,z.read,view_l,dot_l]
  ring

theorem Shots_l.tight_l (z : Shots_l (coded_l s c) f k a b d) (src : Source_l A B s c)
    (unit : t ∈ Set.Icc (0:ℝ) 1) (w : Weak_l (read_l (coded_l s c) f) L)
    (arc : Plane_l t L) (δ : ℝ) (p : 0 < δ) :
    ∀ᶠ n in atTop, 1-δ < view_l (coded_l s c) t (a n) ∧ view_l (coded_l s c) t (b n) < δ := by
  obtain ⟨N,y⟩ := Metric.tendsto_atTop.mp (z.visible_l w arc) δ p
  refine eventually_atTop.mpr ⟨N,fun n h => ?_⟩
  have x := y n h
  rw [Real.dist_eq,abs_lt] at x
  have e := (src.view_lims_l unit (a n)).2.2
  have u := (src.view_lims_l unit (b n)).1
  have v := (src.view_lims_l unit (d n)).2.2
  constructor <;> linarith

theorem Shots_l.value_l (z : Shots_l (coded_l s c) f k a b d) (src : Source_l A B s c)
    (unit : t ∈ Set.Icc (0:ℝ) 1) (w : Weak_l (read_l (coded_l s c) f) L)
    (arc : Plane_l t L) :
    Tendsto (s ∘ (owner_l ∘ a)) atTop (𝓝 t) := by
  apply Metric.tendsto_atTop.mpr
  intro ε p
  have small : 0 < min (ε^2/16) (1/2 : ℝ) := lt_min (by positivity) (by norm_num)
  obtain ⟨N,v⟩ := eventually_atTop.mp (z.tight_l src unit w arc _ small)
  refine ⟨N,fun n l => ?_⟩
  have e := (v n l).1
  have m := min_le_right (ε^2/16) (1/2 : ℝ)
  have y := min_le_left (ε^2/16) (1/2 : ℝ)
  have u := src.view_error_l unit (n := a n) (by linarith)
  rw [Function.comp_apply,Function.comp_apply,Real.dist_eq,abs_lt]
  constructor <;> nlinarith

def place_l : Cell → ℕ
  | .inr (_,j) => j
  | _ => 0

theorem Shots_l.digits_l (z : Shots_l (coded_l s c) f k a b d) (src : Source_l A B s c)
    (unit : t ∈ Set.Icc (0:ℝ) 1) (w : Uniform_l (read_l (coded_l s c) f) L)
    (van : Vanishing_l L) (arc : Plane_l t L) : Digits_l c (owner_l ∘ a) := by
  intro j
  let δ := height_l j / 8
  obtain ⟨pos,hi⟩ := heights_l j
  have p : 0 < δ := by unfold δ; positivity
  obtain ⟨S,h⟩ := van δ p
  obtain ⟨r,u⟩ := Finset.exists_nat_subset_range (S.image place_l)
  obtain ⟨N,v⟩ := w δ p
  refine ⟨r,?_⟩
  filter_upwards [z.tight_l src unit (uniform_weak_l w) arc δ p,
    eventually_ge_atTop (N+j+1)] with n e l
  let y := c (owner_l (a n)) j
  have grip := src.view_lims_l unit (a n)
  have positive : 0 < view_l (coded_l s c) t (a n) := by unfold δ at e; linarith [e.1]
  have active : owner_l (a n) % 4 = 0 :=
    Classical.byContradiction fun no => positive.ne' (idle_view_l no)
  have late : j < owner_l (a n) := by have := z.high n; omega
  have visible : height_l j/2 ≤ level_l (coded_l s c) (a n) (digit j y) := by
    unfold y
    rw [mark_value_l _ _ active late]
    have lower : 1/2 ≤ fraction_l (a n) := by unfold δ at e; linarith [e.1,grip.2.1]
    linarith [mul_le_mul_of_nonneg_right lower pos.le]
  have low := (src.mark_l unit (b n) j y).2
  have last := (src.mark_l unit (d n) j y).1
  have near := v (k n) (by have := z.late n; omega) (digit j y)
  rw [abs_lt,z.read] at near
  have mem : digit j y ∈ S := by
    by_contra no
    have small := abs_lt.mp (h _ no)
    unfold δ at e near small
    linarith [e.2]
  have inside := Finset.mem_range.mp (u (Finset.mem_image.mpr
    ⟨digit j y,mem,rfl⟩ : place_l (digit j y) ∈ S.image place_l))
  exact inside.le

theorem Source_l.norm_iff_l (src : Source_l A B s c) (unit : t ∈ Set.Icc (0:ℝ) 1) :
    Hit_l (coded_l s c) t ↔ t ∈ A := by
  refine ⟨?_,src.realize_l⟩
  rintro ⟨f,L,q,w,van,arc⟩
  obtain ⟨k,a,b,d,z⟩ := shots_l (coded_l s c) q
  exact src.exact _ z.timing_l.2 t (z.value_l src unit (uniform_weak_l w) arc)
    (z.digits_l src unit w van arc)

theorem Source_l.weak_iff_l (src : Source_l A B s c) (unit : t ∈ Set.Icc (0:ℝ) 1) :
    ShadowHit_l (coded_l s c) t ↔ t ∈ B := by
  constructor
  · rintro ⟨f,L,q,w,_,arc⟩
    obtain ⟨k,a,b,d,z⟩ := shots_l (coded_l s c) q
    exact src.closed _ z.timing_l.2 t (z.value_l src unit w arc)
  intro h
  obtain ⟨f,q,w⟩ := src.shadow_l h
  exact ⟨f,_,q,w,trace_vanish_l _,rfl,rfl⟩

end
end YesMetaZFC.PeakLimits
