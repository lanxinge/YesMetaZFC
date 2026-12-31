import PeakRates
import PeakUniversal

/-! # 任意完备赋范群中的上界与 c₀ 中两坐标投影的解析完全性 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

open MeasureTheory

open Urn

theorem prefix_open_l (n : ℕ) (P : (ℕ → Prop) → Prop) :
    IsOpen {f : Baire | P (Gone_l f n)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro f h
  have e : ∀ᶠ g : Baire in 𝓝 f, ∀ i ∈ Finset.range n, g i = f i := by
    apply (eventually_all_finset _).mpr
    intro i _
    have c : Continuous (fun g : Baire => g i) := continuous_apply i
    have a := c.tendsto f
    rwa [nhds_discrete ℕ,tendsto_pure] at a
  filter_upwards [e] with g t
  have eq : Gone_l g n = Gone_l f n := by
    ext x
    constructor
    · rintro ⟨i,b,hx⟩
      exact ⟨i,b,(t i (Finset.mem_range.mpr b)).symm.trans hx⟩
    rintro ⟨i,b,hx⟩
    exact ⟨i,b,(t i (Finset.mem_range.mpr b)).trans hx⟩
  change P (Gone_l g n)
  rwa [eq]

theorem cap_measurable_l (b : Plan) :
    MeasurableSet {f : Baire | Function.Bijective f ∧ Within_l b f} := by
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Function.Bijective,Function.Injective,Function.Surjective,Set.ofPred_and,
      imp_iff_not_or,Set.ofPred_forall,Set.ofPred_exists,Set.ofPred_or]
    refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
      (MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j => ?_)
    · exact (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).measurableSet.union
        (MeasurableSet.const _)
    exact (isClosed_eq (continuous_apply j) continuous_const).measurableSet
  simp only [Within_l,Set.ofPred_forall]
  exact MeasurableSet.iInter fun n => (prefix_open_l n (fun p => Pieces_l p (b n))).measurableSet

theorem sum_analytic_l (a : ℕ → CZero) (k : ℕ) : AnalyticSet (BanachSum_l a k) :=
  analytic_sums_l a (cap_measurable_l (fun _ => k)).analyticSet

theorem projection_continuous_l : Continuous projection_l := by
  have c (i : Cell) : Continuous fun x : CZero => x i := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h := (continuous_id (X := CZero)).tendsto x
    rw [ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly] at h
    exact h.tendsto_at i
  exact (c first).prodMk (c second)

theorem projection_analytic_l (a : ℕ → CZero) (k : ℕ) :
    AnalyticSet (projection_l '' BanachSum_l a k) :=
  (sum_analytic_l a k).image_of_continuous projection_continuous_l

/-- 所有解析集的连续一一归约均落在同一弧段上。该弧在逐坐标规则下全可达。 -/
theorem complete_arc_l :
    ∃ a : ℕ → CZero, RationalNull_l a ∧ BanachSum_l a 2 = {0} ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, planar_l t ∈ CoordSum_l a 3) ∧
      AnalyticSet (projection_l '' BanachSum_l a 3) ∧
      ReducesAll_l (projection_l '' BanachSum_l a 3) ∧
      ¬ MeasurableSet (projection_l '' BanachSum_l a 3) := by
  obtain ⟨a,q,z,c,r,b⟩ := universal_arc_l
  exact ⟨a,q,z,c,projection_analytic_l a 3,r,b⟩

end
end YesMetaZFC.PeakLimits
