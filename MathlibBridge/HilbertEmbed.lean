import HilbertRanges

/-! # 可分实 Hilbert 空间线性等距嵌入标准实 ℓ² -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

abbrev Square (ι : Type) := lp (fun _ : ι => ℝ) 2
abbrev L2Nat := Square ℕ

variable {ι : Type} {e : ι → ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def pad (e : ι → ℕ) (x : Square ι) := Function.extend e (⇑x) (fun _ => (0:ℝ))

theorem pad_on (u : Function.Injective e) (x : Square ι) (i : ι) :
    pad e x (e i) = x i := u.extend_apply _ _ _

theorem pad_off (x : Square ι) {i : ℕ} (no : i ∉ Set.range e) :
    pad e x i = 0 := Function.extend_apply' _ _ i no

theorem pad_sum (u : Function.Injective e) (x : Square ι) :
    HasSum (fun i => ‖pad e x i‖^(2:ℕ)) (‖x‖^(2:ℕ)) := by
  have h (i : ℕ) (no : i ∉ Set.range e) : ‖pad e x i‖^(2:ℕ) = 0 := by
    simp [pad_off x no]
  rw [← u.hasSum_iff (f := fun i => ‖pad e x i‖^(2:ℕ)) h]
  simp only [Function.comp_def,pad_on u]
  simpa using lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) x

def expand (u : Function.Injective e) (x : Square ι) : L2Nat :=
  ⟨pad e x,memℓp_gen (by simpa using (pad_sum u x).summable)⟩

def spread (u : Function.Injective e) : Square ι →ₗᵢ[ℝ] L2Nat where
  toFun := expand u
  map_add' x y := by
    apply lp.ext
    funext i
    change pad e (x+y) i = pad e x i + pad e y i
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [pad_on u,pad_on u,pad_on u]; rfl
    simp [pad_off _ h]
  map_smul' t x := by
    apply lp.ext
    funext i
    change pad e (t • x) i = t • pad e x i
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [pad_on u,pad_on u]; rfl
    simp [pad_off _ h]
  norm_map' x := by
    have h : HasSum (fun n => ‖pad e x n‖^2) (‖expand u x‖^2) := by
      have a : HasSum (fun n => ‖expand u x n‖^2) (‖expand u x‖^2) := by
        simpa using lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (expand u x)
      exact a
    have w := h.unique (pad_sum u x)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp w

theorem orthogonal_countable [TopologicalSpace.SeparableSpace E]
    {u : ι → E} (h : Orthonormal ℝ u) : Countable ι := by
  have a := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq E)
  choose f v using fun i => a (u i) (1/2) (by norm_num)
  have b : Function.Injective f := by
    intro i j e
    by_contra ne
    have p := v i
    rw [e] at p
    have t : dist (u i) (u j) < 1 := by
      have k := dist_triangle (u i) (TopologicalSpace.denseSeq E (f j)) (u j)
      rw [dist_comm (TopologicalSpace.denseSeq E (f j)) (u j)] at k
      linarith [v j]
    have sq := norm_sub_sq_real (u i) (u j)
    rw [h.norm_eq_one,h.norm_eq_one,h.inner_eq_zero ne] at sq
    rw [dist_eq_norm] at t
    nlinarith [norm_nonneg (u i-u j)]
  exact b.countable

theorem into_nat (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] : Nonempty (E →ₗᵢ[ℝ] L2Nat) := by
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℝ E
  have : Countable s := orthogonal_countable b.orthonormal
  obtain ⟨e,u⟩ := Countable.exists_injective_nat s
  exact ⟨(spread u).comp b.repr.toLinearIsometry⟩

end
end YesMetaZFC.HilbertRange
