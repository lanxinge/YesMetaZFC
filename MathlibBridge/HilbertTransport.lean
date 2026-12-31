import HilbertEmbed

/-! # 只保留级数的所有项和全部输入点的闭线性包 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

def core (a : ℕ → Room) : Submodule ℝ Room :=
  (Submodule.span ℝ (Set.range a ∪ Set.range target)).topologicalClosure

instance core_complete (a : ℕ → Room) : CompleteSpace (core a) := by
  have : IsClosed (core a : Set Room) := Submodule.isClosed_topologicalClosure _
  exact IsClosed.completeSpace_coe

instance core_separable (a : ℕ → Room) : TopologicalSpace.SeparableSpace (core a) :=
  (((Set.countable_range a).isSeparable.union
    (TopologicalSpace.isSeparable_range target_cont)).span (R := ℝ)).closure.separableSpace

def trim (a : ℕ → Room) (n : ℕ) : core a :=
  ⟨a n,Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_union_left _ (Set.mem_range_self n)))⟩

def mark (a : ℕ → Room) (x : Baire) : core a :=
  ⟨target x,Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_union_right _ (Set.mem_range_self x)))⟩

theorem mark_cont (a : ℕ → Room) : Continuous (mark a) :=
  target_cont.subtype_mk _

theorem mark_inj (a : ℕ → Room) : Function.Injective (mark a) :=
  fun _ _ e => target_inj (congrArg Subtype.val e)

theorem target_ne_zero (x : Baire) : target x ≠ 0 := by
  intro h
  have t := (target_slice x).2.1 0
  rw [h,map_zero,map_zero] at t
  exact (weight_pos 0).ne t

theorem sums_val (a : ℕ → Room) (f : Baire) (n : ℕ) :
    (sums (trim a) f n).val = sums a f n := by
  rw [sums,Submodule.coe_sum]
  rfl

theorem trim_limit (a : ℕ → Room) (f : Baire) (y : core a) :
    Tendsto (sums (trim a) f) atTop (𝓝 y) ↔ Tendsto (sums a f) atTop (𝓝 y.val) := by
  rw [tendsto_subtype_rng]
  simp only [sums_val]

variable {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ G]

theorem isometry_limit (e : E →ₗᵢ[ℝ] G) (a : ℕ → E) (f : Baire) (y : E) :
    Tendsto (sums (e ∘ a) f) atTop (𝓝 (e y)) ↔ Tendsto (sums a f) atTop (𝓝 y) := by
  rw [e.isometry.isEmbedding.tendsto_nhds_iff (f := sums a f)]
  simp only [sums,Function.comp_def,map_sum]
  rfl

theorem model_in_l2 (a : ℕ → Room) (z : NullSum a) :
    ∃ (b : ℕ → L2Nat) (j : Baire → L2Nat), NullSum b ∧ Continuous j ∧
      Function.Injective j ∧ (∀ x, j x ≠ 0) ∧ j ⁻¹' SumRange b = target ⁻¹' SumRange a := by
  obtain ⟨e⟩ := into_nat (core a)
  refine ⟨e ∘ trim a,e ∘ mark a,?_,e.continuous.comp (mark_cont _),
    e.injective.comp (mark_inj _),?_,?_⟩
  · have a0 := (isometry_limit e (trim a) id 0).mpr ((trim_limit a id 0).mpr z)
    simpa only [map_zero,NullSum] using a0
  · intro x h
    have w := e.injective (h.trans (map_zero e).symm)
    exact target_ne_zero x (congrArg Subtype.val w)
  ext x
  simp only [Set.mem_preimage,SumRange,Set.mem_ofPred_eq,Function.comp_apply]
  apply exists_congr
  intro π
  rw [isometry_limit,trim_limit]
  rfl

end
end YesMetaZFC.HilbertRange
