import HilbertRounding
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # 公共坐标与独立私有坐标的正交直和 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

abbrev Slot := ℕ × ℕ
abbrev Entry := Slot × Term
abbrev Gate := ℕ × Fin 3

abbrev Public := lp (fun _ : Gate => ℝ) 2
abbrev Private := lp (fun _ : Slot => Energy) 2
abbrev Room := WithLp 2 (Public × Private)

example : InnerProductSpace ℝ Room := inferInstance
example : CompleteSpace Room := inferInstance

def weight (d : ℕ) : ℝ := (1/2)^(d+1)
theorem weight_pos (d : ℕ) : 0 < weight d := by unfold weight; positivity

theorem weight_max (d : ℕ) : weight d ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem weight_next (d : ℕ) : weight d = 2*weight (d+1) := by
  unfold weight
  rw [pow_succ _ (d+1)]
  ring

def publicPart : Room →L[ℝ] Public := WithLp.fstL 2 ℝ Public Private
def privatePart : Room →L[ℝ] Private := WithLp.sndL 2 ℝ Public Private

def gate (g : Gate) : Public →L[ℝ] ℝ := lp.evalCLM ℝ _ 2 g
def slot (q : Slot) : Private →L[ℝ] Energy := lp.evalCLM ℝ _ 2 q

def showPublic : Public →+ Room where
  toFun v := WithLp.toLp 2 (v,0)
  map_zero' := rfl
  map_add' f g := by
    change WithLp.toLp 2 (f+g,(0:Private)) = WithLp.toLp 2 (f+g,0+0)
    rw [zero_add]

theorem public_eq (v : Room) : publicPart v = v.fst := rfl
theorem private_eq (v : Room) : privatePart v = v.snd := rfl
@[simp] theorem show_fst (v : Public) : publicPart (showPublic v) = v := rfl
@[simp] theorem show_snd (v : Public) : privatePart (showPublic v) = 0 := rfl
@[simp] theorem norm_show (v : Public) : ‖showPublic v‖ = ‖v‖ :=
  WithLp.norm_toLp_fst 2 Public Private v

theorem show_cont : Continuous showPublic := by
  have isom : Isometry showPublic := isometry_iff_dist_eq.mpr fun x y => by
    rw [dist_eq_norm,← map_sub,norm_show,dist_eq_norm]
  exact isom.continuous

theorem room_eq {x y : Room}
    (h : ∀ g, gate g (publicPart x) = gate g (publicPart y))
    (p : privatePart x = privatePart y) : x = y := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (lp.ext (funext h)) p

theorem norm_room (x : Room) : ‖x‖ ≤ ‖publicPart x‖ + ‖privatePart x‖ := by
  rw [public_eq,private_eq,WithLp.prod_norm_eq_of_L2]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [mul_nonneg (norm_nonneg x.fst) (norm_nonneg x.snd)]

theorem row_energy (v : Private) (d : ℕ) (s : Finset ℕ) :
    (∑ i ∈ s, ‖slot (d,i) v‖^2) ≤ ‖v‖^2 := by
  have h : HasSum (fun i => ‖v i‖^2) (‖v‖^2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) v
  have bound := h.summable.sum_le_tsum (s.image fun i => (d,i))
    (fun _ _ => sq_nonneg _)
  rw [h.tsum_eq,Finset.sum_image (fun i _ j _ e => (Prod.mk.inj e).2)] at bound
  exact bound

end
end YesMetaZFC.HilbertRange
