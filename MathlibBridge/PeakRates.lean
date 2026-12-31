import AnalyticCodes
import Mathlib.Analysis.SpecificLimits.Basic

/-! # 可数连续测试的极限集仍是解析集

输入允许任意解析限制。把柯西速率加入见证后，完整极限成为连续读数。
目标完备度量空间无需预设可分性。
-/

open Filter Topology
namespace YesMetaZFC.PeakLimits
noncomputable section
universe u

open MeasureTheory

variable {Y : Type u} [MetricSpace Y]

theorem variable_index_l {X : Type} [TopologicalSpace X]
    {F : X → ℕ → Y} (c : ∀ n, Continuous fun x => F x n)
    {g : X → ℕ} (d : Continuous g) : Continuous fun x => F x (g x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (c (g x)).continuousAt.congr
  have h := d.tendsto x
  rw [nhds_discrete ℕ,tendsto_pure] at h
  filter_upwards [h] with y e
  exact congrArg (F y) e.symm

def radius_l (k : ℕ) : ℝ := 1 / ((k:ℝ) + 1)

theorem radius_zero_l : Tendsto radius_l atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def Rates_l (F : Baire → ℕ → Y) : Set Input :=
  {p | ∀ k n m, dist (F p.1 (p.2 k + n)) (F p.1 (p.2 k + m)) ≤ radius_l k}

theorem rate_time_l {F : Baire → ℕ → Y} (c : ∀ n, Continuous fun x => F x n)
    (k n : ℕ) : Continuous fun p : Input => F p.1 (p.2 k + n) :=
  variable_index_l (F := fun p : Input => F p.1) (fun i => (c i).comp continuous_fst)
    (((continuous_apply k).comp continuous_snd).add continuous_const)

theorem rate_closed_l {F : Baire → ℕ → Y} (c : ∀ n, Continuous fun x => F x n) :
    IsClosed (Rates_l F) := by
  simp only [Rates_l,Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_iInter fun n => isClosed_iInter fun m =>
    isClosed_le ((rate_time_l c k n).dist (rate_time_l c k m)) continuous_const

theorem rate_cauchy_l {F : Baire → ℕ → Y} {p : Input} (r : p ∈ Rates_l F) :
    CauchySeq (F p.1) := by
  rw [Metric.cauchySeq_iff]
  intro ε h
  obtain ⟨k,u⟩ := (radius_zero_l.eventually (gt_mem_nhds h)).exists
  refine ⟨p.2 k,fun a x b y => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le x
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le y
  exact lt_of_le_of_lt (r k n m) u

theorem has_rate_l {F : Baire → ℕ → Y} {x : Baire} (h : CauchySeq (F x)) :
    ∃ g : Baire, (x,g) ∈ Rates_l F := by
  have z k := Metric.cauchySeq_iff.mp h (radius_l k) (by unfold radius_l; positivity)
  choose g v using z
  exact ⟨g,fun k n m => (v k _ (Nat.le_add_right _ n) _ (Nat.le_add_right _ m)).le⟩

variable [CompleteSpace Y] [Nonempty Y]

def readLimit_l (F : Baire → ℕ → Y) (p : Input) := limUnder atTop (F p.1)

theorem rate_limit_l {F : Baire → ℕ → Y} {p : Input} (h : p ∈ Rates_l F) :
    Tendsto (F p.1) atTop (𝓝 (readLimit_l F p)) := by
  obtain ⟨x,t⟩ := cauchySeq_tendsto_of_complete (rate_cauchy_l h)
  rwa [readLimit_l,t.limUnder_eq]

theorem read_continuous_l {F : Baire → ℕ → Y} (c : ∀ n, Continuous fun x => F x n) :
    ContinuousOn (readLimit_l F) (Rates_l F) := by
  let G (k : ℕ) (p : Input) := F p.1 (p.2 k + 0)
  have u : TendstoUniformlyOn G (readLimit_l F) atTop (Rates_l F) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε h
    filter_upwards [radius_zero_l.eventually (gt_mem_nhds h)] with k b p r
    apply lt_of_le_of_lt _ b
    apply le_of_tendsto ((rate_limit_l r).dist (tendsto_const_nhds (x := G k p)))
    filter_upwards [eventually_ge_atTop (p.2 k)] with j e
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le e
    exact r k n 0
  exact u.continuousOn (Frequently.of_forall fun k => (rate_time_l c k 0).continuousOn)

def limits_l (F : Baire → ℕ → Y) (D : Set Baire) : Set Y :=
  {y | ∃ x ∈ D, Tendsto (F x) atTop (𝓝 y)}

theorem analytic_limits_l {F : Baire → ℕ → Y} (c : ∀ n, Continuous fun x => F x n)
    {D : Set Baire} (a : AnalyticSet D) : AnalyticSet (limits_l F D) := by
  rw [AnalyticSet] at a
  rcases a with rfl|⟨g,d,rfl⟩
  · simp [limits_l,AnalyticSet]
  let G x := F (g x)
  have w : ∀ n, Continuous fun x => G x n := fun n => (c n).comp d
  have eq : limits_l F (Set.range g) = readLimit_l G '' Rates_l G := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,t⟩
      obtain ⟨b,q⟩ := has_rate_l (F := G) (x := x) t.cauchySeq
      exact ⟨(x,b),q,t.limUnder_eq⟩
    rintro ⟨p,r,rfl⟩
    exact ⟨g p.1,⟨p.1,rfl⟩,rate_limit_l r⟩
  rw [eq]
  exact (rate_closed_l w).analyticSet.image_of_continuousOn (read_continuous_l w)

theorem analytic_sums_l {Z : Type u} [NormedAddCommGroup Z] [CompleteSpace Z] (a : ℕ → Z) {D : Set Baire} (d : AnalyticSet D) :
    AnalyticSet {y | ∃ f ∈ D, Tendsto
      (fun t => ∑ i ∈ Finset.range t, a (f i)) atTop (𝓝 y)} := by
  apply analytic_limits_l (F := fun f t => ∑ i ∈ Finset.range t, a (f i)) _ d
  intro t
  exact continuous_finsetSum _ fun i _ =>
    (show Continuous a from continuous_of_discreteTopology).comp (continuous_apply i)

end
end YesMetaZFC.PeakLimits
