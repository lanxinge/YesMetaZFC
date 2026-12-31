import PeakAnalytic
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! # 作为通常 Banach 空间 c₀ 中的级数陈述圆弧定理 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

open MeasureTheory
abbrev CZero := ZeroAtInftyContinuousMap Cell ℝ
abbrev value_l (x : CZero) (i : Cell) := x i

def vector_l (a : ℕ → CZero) (f : Plan) (t : ℕ) : CZero :=
  ∑ n ∈ Finset.range t, a (f n)

def BanachSum_l (a : ℕ → CZero) (k : ℕ) : Set CZero :=
  {x | ∃ f, Good_l k f ∧ Tendsto (vector_l a f) atTop (𝓝 x)}

def CoordSum_l (a : ℕ → CZero) (k : ℕ) : Set CZero :=
  {x | ∃ f, Good_l k f ∧ ∀ i : Cell, Tendsto (fun n => vector_l a f n i) atTop (𝓝 (x i))}

theorem vanish_iff_l {v : Cell → ℝ} :
    Vanishing_l v ↔ Tendsto v (cocompact Cell) (𝓝 0) := by
  classical
  rw [cocompact_eq_cofinite,Metric.tendsto_nhds]
  constructor
  · intro h ε p
    obtain ⟨S,u⟩ := h ε p
    rw [eventually_cofinite]
    refine S.finite_toSet.subset ?_
    intro i k
    by_contra m
    exact k (by rw [Real.dist_eq,sub_zero]; exact u i m)
  intro h ε p
  have bound := eventually_cofinite.mp (h ε p)
  refine ⟨bound.toFinset,fun i no => ?_⟩
  have good : dist (v i) 0 < ε :=
    Classical.byContradiction fun fail => no (bound.mem_toFinset.mpr fail)
  rwa [Real.dist_eq,sub_zero] at good

def lift_l (v : Cell → ℝ) (h : Vanishing_l v) : CZero :=
  ⟨⟨v,continuous_of_discreteTopology⟩,vanish_iff_l.mp h⟩

theorem finite_vanish_l {v : Cell → ℝ} (h : FiniteRow_l v) : Vanishing_l v := by
  obtain ⟨F,w⟩ := h
  exact fun ε p => ⟨F,fun i no => by rw [w i no,abs_zero]; exact p⟩

theorem norm_limit_l {F : ℕ → CZero} {x : CZero} :
    Tendsto F atTop (𝓝 x) ↔ Uniform_l (fun n i => F n i) (value_l x) := by
  rw [ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
  constructor
  · intro h ε p
    obtain ⟨s,v⟩ := eventually_atTop.mp (h ε p)
    exact ⟨s,fun t l i => by rw [← Real.dist_eq,dist_comm]; exact v t l i⟩
  intro h ε p
  obtain ⟨s,v⟩ := h ε p
  exact eventually_atTop.mpr ⟨s,fun t l i => by rw [dist_comm,Real.dist_eq]; exact v t l i⟩

theorem vector_eq_l (a : ℕ → CZero) (f : Plan) (t : ℕ) (i : Cell) :
    vector_l a f t i = partial_l (fun n => value_l (a n)) f t i := by
  induction t with
  | zero => simp only [vector_l,partial_l,Finset.sum_range_zero]; rfl
  | succ t ih =>
    rw [vector_l,Finset.sum_range_succ,partial_l,Finset.sum_range_succ]
    change vector_l a f t i + a (f t) i = _
    rw [ih]
    rfl

theorem banach_eq_l (a : ℕ → CZero) (k : ℕ) (x : CZero) :
    x ∈ BanachSum_l a k ↔ ∃ f, Good_l k f ∧
      Uniform_l (partial_l (fun n => value_l (a n)) f) (value_l x) := by
  simp only [BanachSum_l,Set.mem_ofPred_eq,norm_limit_l,vector_eq_l]

theorem coord_eq_l (a : ℕ → CZero) (k : ℕ) (x : CZero) :
    x ∈ CoordSum_l a k ↔ ∃ f, Good_l k f ∧
      Weak_l (partial_l (fun n => value_l (a n)) f) (value_l x) := by
  simp only [CoordSum_l,Set.mem_ofPred_eq,Weak_l,vector_eq_l]

def projection_l (x : CZero) := (x first,x second)
def arcPoint_l (t : ℝ) := (2*X_l t,2*Y_l t)

theorem norm_arc_l (a : ℕ → CZero) (t : ℝ) :
    arcPoint_l t ∈ projection_l '' BanachSum_l a 3 ↔
    UniformHit_l (fun n => value_l (a n)) t := by
  constructor
  · rintro ⟨x,e,w⟩
    obtain ⟨f,q,y⟩ := (banach_eq_l a _ _).mp e
    exact ⟨f,_,q,y,vanish_iff_l.mpr (zero_at_infty x),Prod.mk.inj w⟩
  rintro ⟨f,L,q,y,v,w⟩
  exact ⟨lift_l L v,(banach_eq_l _ _ _).mpr ⟨f,q,y⟩,Prod.ext w.1 w.2⟩

theorem coord_arc_l (a : ℕ → CZero) (t : ℝ) :
    arcPoint_l t ∈ projection_l '' CoordSum_l a 3 ↔
    CoordinateHit_l (fun n => value_l (a n)) t := by
  constructor
  · rintro ⟨x,e,w⟩
    obtain ⟨f,q,y⟩ := (coord_eq_l a _ _).mp e
    exact ⟨f,_,q,y,vanish_iff_l.mpr (zero_at_infty x),Prod.mk.inj w⟩
  rintro ⟨f,L,q,y,v,w⟩
  exact ⟨lift_l L v,(coord_eq_l _ _ _).mpr ⟨f,q,y⟩,Prod.ext w.1 w.2⟩

def planar_l (t : ℝ) : CZero := lift_l (fun i => 2*trace_l t i) (trace_vanish_l t)

theorem banach_arc_l {A B : Set ℝ} (analytic : AnalyticSet A) (closed : IsClosed B)
    (sub : A ⊆ B) (unit : B ⊆ Set.Icc (0:ℝ) 1) :
    ∃ a : ℕ → CZero, (∀ n, (Function.support (value_l (a n))).Finite) ∧
      (∀ n i, ∃ q : ℚ, (q : ℝ) = a n i) ∧ Tendsto a atTop (𝓝 0) ∧
      BanachSum_l a 2 = {0} ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1,
        (arcPoint_l t ∈ projection_l '' BanachSum_l a 3 ↔ t ∈ A) ∧
        (arcPoint_l t ∈ projection_l '' CoordSum_l a 3 ↔ t ∈ B) ∧
        (planar_l t ∈ CoordSum_l a 3 ↔ t ∈ B) := by
  obtain ⟨v,finite,rat,tiny,zero,hit⟩ := analytic_arc_l analytic closed sub unit
  let a n := lift_l (v n) (finite_vanish_l (finite n))
  refine ⟨a,?_,rat,(norm_limit_l (F := a) (x := 0)).mpr tiny,?_,?_⟩
  · intro n
    obtain ⟨s,h⟩ := finite n
    exact s.finite_toSet.subset fun i ne => Classical.byContradiction fun no => ne (h i no)
  · apply Set.ext
    intro x
    rw [banach_eq_l,Set.mem_singleton_iff]
    change (∃ f, Good_l 2 f ∧ Uniform_l (partial_l v f) (value_l x)) ↔ x = 0
    rw [zero]
    exact ⟨fun e => DFunLike.ext _ _ (congrFun e),fun e => by subst x; rfl⟩
  intro t h
  rw [norm_arc_l,coord_arc_l,coord_eq_l]
  exact hit _ h

end
end YesMetaZFC.PeakLimits
