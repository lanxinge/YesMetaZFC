import HilbertOrder

/-! # 组端点绝对收敛且组内偏差消失时存在逐项收敛置换 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

variable {ι κ : Type} {key : ι → κ} {α : Type} [NormedAddCommGroup α]

def prior {u : κ → ℕ} (inj : Function.Injective u) (j : κ) :=
  ((Set.finite_Iio (u j)).preimage inj.injOn).toFinset

theorem in_prior {u : κ → ℕ} (inj : Function.Injective u) (j i : κ) :
    i ∈ prior inj j ↔ u i < u j :=
  ((Set.finite_Iio (u j)).preimage inj.injOn).mem_toFinset

theorem prior_high {u : κ → ℕ} (inj : Function.Injective u) :
    Tendsto (prior inj) cofinite atTop := by
  have v := (injective_fibers inj).tendsto
  rw [Nat.cofinite_eq_atTop] at v
  rw [tendsto_atTop]
  intro s
  have h : ∀ᶠ j in cofinite, ∀ i ∈ s, i ∈ prior inj j := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    exact (v.eventually (eventually_gt_atTop (u i))).mono fun j e => (in_prior inj j i).mpr e
  exact h.mono fun _ h _ e => h _ e

def Dropping (key : ι → κ) (a : ι → α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in cofinite,
    ∀ s : Finset ι, (∀ i ∈ s, key i = j) → ‖∑ i ∈ s, a i‖ < ε

def packetSum {key : ι → κ} (finite : FiniteFibers key) (a : ι → α) (k : κ) :=
  ∑ i ∈ blocks finite k, a i

theorem split_here [DecidableEq ι] (finite : FiniteFibers key) (a : ι → α) {u : κ → ℕ}
    (inj : Function.Injective u) (r : ℕ ≃ ι) (h : Monotone ((u ∘ key) ∘ r)) (n : ℕ) :
    ∃ s : Finset ι, (∀ i ∈ s, key i = key (r n)) ∧
      (∑ i ∈ (Finset.range n).image r, a i) =
        (∑ j ∈ prior inj (key (r n)), packetSum finite a j) + ∑ i ∈ s, a i := by
  classical
  let S := (Finset.range n).image r
  let J := prior inj (key (r n))
  have full (j : κ) (e : j ∈ J) : S.filter (fun i => key i = j) = blocks finite j := by
    ext i
    rw [Finset.mem_filter,mem_blocks]
    refine ⟨And.right,fun w => ⟨?_,w⟩⟩
    obtain ⟨k,rfl⟩ := r.surjective i
    apply Finset.mem_image.mpr
    refine ⟨k,Finset.mem_range.mpr ?_,rfl⟩
    by_contra! b
    have le : u (key (r n)) ≤ u (key (r k)) := h b
    rw [w] at le
    exact le.not_gt ((in_prior inj _ _).mp e)
  have eq : (∑ j ∈ J, packetSum finite a j) = ∑ i ∈ S with key i ∈ J, a i := by
    rw [← Finset.sum_fiberwise_eq_sum_filter]
    exact Finset.sum_congr rfl fun j e => by rw [full _ e]; rfl
  refine ⟨S.filter (fun i => key i ∉ J),fun i v => ?_,?_⟩
  · obtain ⟨w,b⟩ := Finset.mem_filter.mp v
    obtain ⟨k,l,rfl⟩ := Finset.mem_image.mp w
    exact inj (le_antisymm (h (Finset.mem_range.mp l).le) (le_of_not_gt fun e =>
      b ((in_prior inj _ _).mpr e)))
  rw [eq]
  exact (Finset.sum_filter_add_sum_filter_not S (fun i => key i ∈ J) a).symm

theorem by_packets [Countable ι] [Infinite ι] [Countable κ] [DecidableEq ι]
    {a : ι → α} (finite : FiniteFibers key) (small : Dropping key a)
    {y : α} (total : HasSum (packetSum finite a) y) :
    ∃ π : ℕ → ι, Function.Bijective π ∧
      Tendsto (fun n => ∑ i ∈ (Finset.range n).image π, a i) atTop (𝓝 y) := by
  classical
  obtain ⟨u,inj⟩ := Countable.exists_injective_nat κ
  obtain ⟨r,h⟩ := sorted (finite.compose inj)
  have esc := finite.tendsto.comp (injective_fibers r.injective).tendsto
  rw [Nat.cofinite_eq_atTop] at esc
  choose S part eq using split_here finite a inj r h
  have t : Tendsto (fun n => ∑ i ∈ S n, a i) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε p
    filter_upwards [esc.eventually (small ε p)] with n e
    rw [dist_zero_right]
    exact e _ (part n)
  have stop : Tendsto (fun n => ∑ j ∈ prior inj (key (r n)), packetSum finite a j)
      atTop (𝓝 y) := total.comp ((prior_high inj).comp esc)
  refine ⟨r,r.bijective,?_⟩
  have g := stop.add t
  rw [add_zero] at g
  exact g.congr' (Eventually.of_forall fun n => (eq n).symm)

end
end YesMetaZFC.HilbertRange
