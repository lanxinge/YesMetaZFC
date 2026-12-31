import PeakFinite

/-! # 两段只得零，三段分别读出给定解析集和任意闭上界

同一有理有限支撑向量级数，单项在上确界范数下趋于零。
每个可达见证中的所有坐标都共用同一个置换。
-/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

open MeasureTheory

def partial_l (a : Table Cell) (f : Plan) (t : ℕ) (i : Cell) :=
  ∑ n ∈ Finset.range t, a (f n) i

def OnlyZero_l (a : Table Cell) : Prop :=
  ∀ L, (∃ f, Good_l 2 f ∧ Uniform_l (partial_l a f) L) ↔ L = (fun _ => 0)

def UniformHit_l (a : Table Cell) (t : ℝ) : Prop :=
  ∃ f L, Good_l 3 f ∧ Uniform_l (partial_l a f) L ∧ Vanishing_l L ∧ Plane_l t L

def CoordinateHit_l (a : Table Cell) (t : ℝ) : Prop :=
  ∃ f L, Good_l 3 f ∧ Weak_l (partial_l a f) L ∧ Vanishing_l L ∧ Plane_l t L

def CoordinateZero_l (a : Table Cell) (t : ℝ) : Prop :=
  ∃ f, Good_l 3 f ∧ Weak_l (partial_l a f) (fun i => 2*trace_l t i)

theorem uniform_implies_coord_l {a : Table Cell} {t : ℝ}
    (h : UniformHit_l a t) : CoordinateHit_l a t := by
  obtain ⟨f,L,q,u,v,p⟩ := h
  exact ⟨f,L,q,uniform_weak_l u,v,p⟩

theorem shadow_implies_coord_l {a : Table Cell} {t : ℝ}
    (h : CoordinateZero_l a t) : CoordinateHit_l a t := by
  obtain ⟨f,q,u⟩ := h
  exact ⟨f,_,q,u,trace_vanish_l t,rfl,rfl⟩

theorem zero_limit_l {f : Plan} {L : Cell → ℝ}
    (h : Weak_l (partial_l (fun _ _ => 0) f) L) : L = fun _ => 0 := by
  funext i
  exact tendsto_nhds_unique (h i) (by simp [partial_l])

theorem zero_fails_l (t : ℝ) : ¬ CoordinateHit_l (fun _ _ => 0) t := by
  rintro ⟨f,L,_,h,_,p⟩
  have a := zero_limit_l h
  have u : X_l t = 0 := by
    have w := p.1
    rw [a] at w
    linarith
  have v : Y_l t = 0 := by
    have w := p.2
    rw [a] at w
    linarith
  have e := circle_l t
  simp [dot_l,u,v] at e

theorem empty_example_l : OnlyZero_l (fun _ _ => 0) := by
  intro L
  constructor
  · rintro ⟨_,_,s⟩
    exact zero_limit_l (uniform_weak_l s)
  rintro rfl
  have h : Good_l 2 id :=
    ⟨Function.bijective_id,Within_l.identity_l (fun _ => by decide)⟩
  exact ⟨id,h,fun ε p => ⟨0,fun t _ i => by simp [partial_l,p]⟩⟩

/-- 给任意解析集 A 和包含它的闭集 B，两个可见坐标运行完全相同的查询。
统一收敛时答案是 A，逐坐标收敛时答案是 B，即使要求逐坐标读法的所有
其余坐标都趋于零，答案仍是 B。两段的全部统一极限只有零。 -/
theorem analytic_arc_l {A B : Set ℝ} (analytic : AnalyticSet A) (closed : IsClosed B)
    (sub : A ⊆ B) (unit : B ⊆ Set.Icc (0:ℝ) 1) :
    ∃ a : Table Cell, (∀ n, FiniteRow_l (a n)) ∧ (∀ n i, RatValue_l (a n i)) ∧
      Uniform_l a (fun _ => 0) ∧ OnlyZero_l a ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, (UniformHit_l a t ↔ t ∈ A) ∧
        (CoordinateHit_l a t ↔ t ∈ B) ∧ (CoordinateZero_l a t ↔ t ∈ B) := by
  classical
  by_cases lived : B.Nonempty
  · obtain ⟨s,c,h⟩ := sample_l analytic closed sub unit lived
    obtain ⟨z,src,rat⟩ := h.rational_l
    have nice := fine_code_l rat c
    refine ⟨series_l (coded_l z c),nice.finite,nice.rat,nice.small,?_,fun t v => ?_⟩
    · intro L
      constructor
      · rintro ⟨f,q,w⟩
        exact guard_barrier_l q w
      rintro rfl
      exact two_exists_l (code_bound_l z c)
    have exactNorm := src.norm_iff_l v
    have exactWeak := src.weak_iff_l v
    exact ⟨exactNorm,exactWeak,⟨fun e => exactWeak.mp (shadow_implies_coord_l e),
      fun w => src.shadow_l w⟩⟩
  refine ⟨fun _ _ => 0,fun _ => ⟨∅,fun _ _ => rfl⟩,fun _ _ => RatValue_l.zero_l,
    fun ε p => ⟨0,fun _ _ _ => by simpa⟩,empty_example_l,fun t _ => ?_⟩
  have zero := zero_fails_l t
  have bad : t ∉ B := fun u => lived ⟨_,u⟩
  exact ⟨iff_of_false (fun v => zero (uniform_implies_coord_l v)) (fun h => bad (sub h)),
    iff_of_false zero bad,iff_of_false (fun v => zero (shadow_implies_coord_l v)) bad⟩

theorem all_tests_l {A : Set ℝ} (analytic : AnalyticSet A) (unit : A ⊆ Set.Icc (0:ℝ) 1) :
    ∃ a : Table Cell, (∀ n, FiniteRow_l (a n)) ∧ (∀ n i, RatValue_l (a n i)) ∧
      Uniform_l a (fun _ => 0) ∧ OnlyZero_l a ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, CoordinateZero_l a t ∧ (UniformHit_l a t ↔ t ∈ A) := by
  obtain ⟨a,finite,rat,tiny,zero,e⟩ :=
    analytic_arc_l analytic isClosed_Icc unit (Set.Subset.refl _)
  exact ⟨a,finite,rat,tiny,zero,fun t v => ⟨(e t v).2.2.mpr v,(e t v).1⟩⟩

end
end YesMetaZFC.PeakLimits
