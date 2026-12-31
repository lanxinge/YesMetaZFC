import HilbertObserve

/-! # 整个仿射截面使用同一条连续单射 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

abbrev Baire := ℕ → ℕ
def rho (i : ℕ) : ℝ := 1/((i:ℝ)+1)

theorem rho_small (i : ℕ) : |rho i| ≤ 1 := by
  rw [rho,abs_of_pos (by positivity : 0 < 1/((i:ℝ)+1))]
  exact div_le_self zero_le_one (by simp)

theorem rho_inj : Function.Injective rho := by
  intro x y h
  unfold rho at h
  simp only [one_div,inv_inj,add_left_inj,Nat.cast_inj] at h
  exact h

theorem weight_summable : Summable weight :=
  (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num))

def emit (x : Baire) (d : ℕ) := showPublic (base d (rho (x d)))
def target (x : Baire) : Room := ∑' d, emit x d

theorem emit_small (d : ℕ) (x : Baire) : ‖emit x d‖ ≤ 2*weight d := by
  rw [emit,norm_show]
  exact norm_base _ (rho_small _)

theorem emits (x : Baire) : Summable (emit x) :=
  Summable.of_norm_bounded (weight_summable.mul_left 2) (fun d => emit_small d x)

theorem target_cont : Continuous target := by
  refine continuous_tsum (f := fun d x => emit x d) ?_ (weight_summable.mul_left 2) emit_small
  intro d
  exact (show Continuous (fun i : ℕ => showPublic (base d (rho i))) from
    continuous_of_discreteTopology).comp (continuous_apply d)

theorem gate_target (x : Baire) (d : ℕ) (i : Fin 3) :
    gate (d,i) (publicPart (target x)) = gate (d,i) (base d (rho (x d))) := by
  let l := (gate (d,i)).comp publicPart
  change l (∑' n, emit x n) = _
  rw [l.map_tsum (emits x),tsum_eq_single d]
  · rfl
  intro n e
  simp [l,emit,base,gate_unit,e]

theorem target_slice (x : Baire) : Slice (target x) := by
  refine ⟨?_,fun d => ?_,fun d => ?_⟩
  · rw [target,privatePart.map_tsum (emits x)]
    simp [emit]
  · rw [gate_target]
    simp [base,gate_unit]
  rw [gate_target]
  simp [base,gate_unit]

theorem target_out (x : Baire) (d : ℕ) :
    gate (d,1) (publicPart (target x)) = weight d * rho (x d) := by
  rw [gate_target]
  simp [base,gate_unit]

theorem target_inj : Function.Injective target := by
  intro x y e
  funext d
  apply rho_inj
  apply mul_left_cancel₀ (weight_pos d).ne'
  rw [← target_out,← target_out,e]

theorem determined {y : Room} (m : Slice y) {x : Baire}
    (h : ∀ d, gate (d,1) (publicPart y) = weight d * rho (x d)) :
    y = target x := by
  apply room_eq
  · rintro ⟨d,i⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · rw [m.2.1,(target_slice x).2.1]
    · rw [h,target_out]
    rw [m.2.2,(target_slice x).2.2]
  rw [m.1,(target_slice x).1]

end
end YesMetaZFC.HilbertRange
