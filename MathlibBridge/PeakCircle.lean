import PeakSource

/-! # 有理圆弧的两个可见坐标及定量极值 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

def param_l (t : ℝ) := (1+t)/4
def X_l (t : ℝ) := (1-(param_l t)^2)/(1+(param_l t)^2)
def Y_l (t : ℝ) := 2*param_l t/(1+(param_l t)^2)
def dot_l (t a b : ℝ) := X_l t * a + Y_l t * b

theorem continuousX_l : Continuous X_l := by
  have c : Continuous param_l := (continuous_const.add continuous_id).div_const _
  exact (continuous_const.sub (c.pow 2)).div (continuous_const.add (c.pow 2)) (fun _ => by
    change 1 + (param_l _)^2 ≠ 0
    positivity)

theorem continuousY_l : Continuous Y_l := by
  have c : Continuous param_l := (continuous_const.add continuous_id).div_const _
  exact (continuous_const.mul c).div (continuous_const.add (c.pow 2)) (fun _ => by
    change 1 + (param_l _)^2 ≠ 0
    positivity)

theorem circle_l (t : ℝ) : dot_l t (X_l t) (Y_l t) = 1 := by
  unfold dot_l X_l Y_l
  field_simp
  ring

theorem unit_l (t : ℝ) : |X_l t| ≤ 1 ∧ |Y_l t| ≤ 1 := by
  have e := circle_l t
  unfold dot_l at e
  have x := sq_nonneg (X_l t)
  have y := sq_nonneg (Y_l t)
  rw [abs_le,abs_le]
  exact ⟨⟨by nlinarith,by nlinarith⟩,⟨by nlinarith,by nlinarith⟩⟩

theorem distance_identity_l (s t : ℝ) :
    1-dot_l t (X_l s) (Y_l s) =
      (s-t)^2 / (8 * (1+(param_l s)^2) * (1+(param_l t)^2)) := by
  unfold dot_l X_l Y_l
  field_simp
  unfold param_l
  ring

theorem arc_l {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    7/8 ≤ dot_l t (X_l s) (Y_l s) ∧ dot_l t (X_l s) (Y_l s) ≤ 1 ∧
      (s-t)^2 ≤ 16*(1-dot_l t (X_l s) (Y_l s)) := by
  let D := 8 * (1+(param_l s)^2) * (1+(param_l t)^2)
  have upper (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 1) : (param_l x)^2 ≤ 1/4 := by
    unfold param_l
    nlinarith [h.1,h.2]
  have u : D ≤ 16 := by
    have e := mul_le_mul (upper s hs) (upper t ht) (sq_nonneg _) (by norm_num)
    unfold D
    nlinarith [upper s hs,upper t ht]
  have lo : 8 ≤ D := by
    unfold D
    nlinarith [sq_nonneg (param_l s),sq_nonneg (param_l t),
      mul_nonneg (sq_nonneg (param_l s)) (sq_nonneg (param_l t))]
  have d : 0 < D := by linarith
  have hi : (s-t)^2 ≤ 1 := by nlinarith [hs.1,hs.2,ht.1,ht.2]
  have q : 1-dot_l t (X_l s) (Y_l s) = (s-t)^2/D := distance_identity_l s t
  have y : (s-t)^2/D ≤ 1/8 := (div_le_div₀ zero_le_one hi (by norm_num) lo)
  have z := div_nonneg (sq_nonneg (s-t)) d.le
  have w := mul_le_mul_of_nonneg_right u z
  rw [mul_div_cancel₀ _ d.ne'] at w
  exact ⟨by linarith,by linarith,by linarith⟩

end
end YesMetaZFC.PeakLimits
