import HilbertTransport
import PeakRates

/-! # 标准实 ℓ² 中无任何重排限制的解析完全和集 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

theorem measurable_perms : MeasurableSet {f : Baire | Function.Bijective f} := by
  simp only [Function.Bijective,Function.Injective,Function.Surjective,Set.ofPred_and,
    imp_iff_not_or,Set.ofPred_forall,Set.ofPred_exists,Set.ofPred_or]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
    (MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j => ?_)
  · exact (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).measurableSet.union
      (MeasurableSet.const _)
  exact (isClosed_eq (continuous_apply j) continuous_const).measurableSet

theorem analytic_range {E : Type} [NormedAddCommGroup E] [CompleteSpace E] (a : ℕ → E) :
    AnalyticSet (SumRange a) := by
  have eq : SumRange a = {y | ∃ f : Baire, Function.Bijective f ∧
      Tendsto (sums a f) atTop (𝓝 y)} := Set.ext (ordinary_iff a)
  rw [eq]
  exact PeakLimits.analytic_sums_l a measurable_perms.analyticSet

theorem slice_analytic {A : Set Baire} (h : AnalyticSet A) :
    ∃ a : ℕ → Room, NullSum a ∧ SumRange a ∩ {y | Slice y} = target '' A := by
  rw [AnalyticSet] at h
  rcases h with rfl|⟨F,c,rfl⟩
  · let a : ℕ → Room := fun _ => 0
    have zero (f : Baire) : Tendsto (sums a f) atTop (𝓝 0) := by
      have nz : sums a f = fun _ => 0 := funext fun n => by simp [sums,a]
      rw [nz]
      exact tendsto_const_nhds
    refine ⟨a,zero id,?_⟩
    rw [Set.image_empty,Set.eq_empty_iff_forall_notMem]
    rintro y ⟨⟨π,e⟩,b⟩
    have eq := tendsto_nhds_unique e (zero π)
    have z := b.2.1 0
    rw [eq,map_zero,map_zero] at z
    exact (weight_pos 0).ne z
  exact slice_image c

theorem realize_l2 {A : Set Baire} (h : AnalyticSet A) :
    ∃ (a : ℕ → L2Nat) (j : Baire → L2Nat), NullSum a ∧ Continuous j ∧
      Function.Injective j ∧ (∀ x, j x ≠ 0) ∧ j ⁻¹' SumRange a = A := by
  obtain ⟨b,w,e⟩ := slice_analytic h
  obtain ⟨a,j,z,c,i,r,p⟩ := model_in_l2 b w
  exact ⟨a,j,z,c,i,r,p.trans (slice_pull e)⟩

def unionCode (p : PeakLimits.Input) (i : ℕ) := Nat.pair (p.1 i) (p.2 i)

theorem unionCode_cont : Continuous unionCode := by
  apply continuous_pi
  intro i
  have w : Continuous (fun p : PeakLimits.Input => (p.1 i,p.2 i)) :=
    ((continuous_apply _).comp continuous_fst).prodMk ((continuous_apply _).comp continuous_snd)
  exact (show Continuous (fun q : ℕ × ℕ => Nat.pair q.1 q.2)
    from continuous_of_discreteTopology).comp w

theorem unionCode_inj : Function.Injective unionCode := by
  intro x y e
  have z (i : ℕ) : x.1 i = y.1 i ∧ x.2 i = y.2 i := Nat.pair_eq_pair.mp (congrFun e i)
  exact Prod.ext (funext fun i => (z i).1) (funext fun i => (z i).2)

def Hard {E : Type} [TopologicalSpace E] (D : Set E) : Prop :=
  ∀ B : Set Baire, AnalyticSet B → ∃ f : Baire → E,
    Continuous f ∧ Function.Injective f ∧ f ⁻¹' D = B

/-- 存在一条通常收敛于零的条件收敛实 Hilbert 空间级数。
    允许全部置换时，和集是解析集，接收所有 Baire 空间解析集的连续单射归约，且非 Borel。 -/
theorem non_borel_sum_range :
    ∃ a : ℕ → L2Nat, NullSum a ∧ ¬ Summable a ∧ ¬ Summable (fun n => ‖a n‖) ∧
      AnalyticSet (SumRange a) ∧ Hard (SumRange a) ∧
      ¬ @MeasurableSet L2Nat (borel L2Nat) (SumRange a) := by
  obtain ⟨U,hU,u⟩ := PeakLimits.universal_analytic_l
  obtain ⟨a,j,z,c,i,r,p⟩ := realize_l2 (hU.image_of_continuous unionCode_cont)
  let f := j ∘ unionCode
  have con : Continuous f := c.comp unionCode_cont
  have inj : Function.Injective f := i.comp unionCode_inj
  have pr : f ⁻¹' SumRange a = U := by
    rw [show f ⁻¹' SumRange a = unionCode ⁻¹' (j ⁻¹' SumRange a) from rfl,p,
      unionCode_inj.preimage_image]
  have n : ¬Summable a := by
    obtain ⟨d,g⟩ := u Set.univ isClosed_univ.analyticSet
    have h : (d,0) ∈ f ⁻¹' SumRange a := by rw [pr]; exact (g 0).mpr (Set.mem_univ _)
    exact distinct_means_not_summable z (x := f (d,0)) h (r _)
  refine ⟨a,z,n,fun s => n s.of_norm,analytic_range a,fun B h => ?_,?_⟩
  · obtain ⟨d,g⟩ := u B h
    refine ⟨fun x => f (d,x),con.comp (continuous_const.prodMk continuous_id),
      fun _ _ e => (Prod.mk.inj (inj e)).2,Set.ext fun x => ?_⟩
    change (d,x) ∈ f ⁻¹' SumRange a ↔ x ∈ B
    rw [pr,g]
  let _ : MeasurableSpace L2Nat := borel L2Nat
  have : BorelSpace L2Nat := ⟨rfl⟩
  intro b
  apply PeakLimits.diagonal_l u
  rw [← pr]
  exact b.preimage con.measurable

end
end YesMetaZFC.HilbertRange
