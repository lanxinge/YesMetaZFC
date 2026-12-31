import HilbertIndependence

/-! # 切口两边独立时，左边均值的小数部分追踪切口进度 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

variable {L R B F : Signal} {k : ℕ} {z : ℤ}

def Binary (F : Signal) := ∀ ω, F ω = 0 ∨ F ω = 1

structure Cut (F : Signal) (k : ℕ) where
  l : Signal
  r : Signal
  b : Signal
  left : Depends (Set.Iic k) l
  right : Depends (Set.Ioi k) r
  intL : ZVal l
  intR : ZVal r
  bit : Binary b
  read : F = l+r-b

def Near (F : Signal) (z : ℤ) := ‖embed (F-constant z)‖ < 1/100

theorem Near.mean (e : Near F z) : |expect F-(z:ℝ)| < 1/100 := by
  have w := (mean_le _).trans_lt e
  rwa [map_sub,expect_const] at w

theorem almost_bit {A D B : Signal} (r : A = B+D) (b : Binary B)
    (d : ‖embed D‖ < 1/100) :
    expect (A*A-A) < 11/1000 := by
  have le : expect (A*A-A) ≤ expect (constant 51*(D*D)+constant (1/200)) := by
    apply expect_mono
    intro x
    simp only [r,add_apply,sub_apply,mul_apply,constant_at]
    rcases b x with h|h
    · rw [h]; nlinarith [sq_nonneg (10*D x + 1/10)]
    rw [h]; nlinarith [sq_nonneg (10*D x - 1/10)]
  rw [map_add,expect_mul,expect_const,← sq_norm] at le
  nlinarith [norm_nonneg (embed D)]

theorem Cut.bound (v : Cut F k) (e : Near F z) (j : ℤ) :
    2*(expect v.l-j)*(expect v.r-((z:ℝ)-j)) < 11/1000 ∧
    2*(expect v.l-j-1)*(expect v.r-((z:ℝ)-j)) < 11/1000 := by
  let U := v.l - constant j
  let V := v.r - constant (z-j : ℤ)
  have eq : U+V = v.b + (F-constant z) := by
    apply SimpleFunc.ext
    intro x
    simp only [U,V,v.read,add_apply,sub_apply,constant_at,Int.cast_sub]
    ring
  have ind : IndepFun U V P := (v.left.sub_const _).indep (v.right.sub_const _) (by
    exact Set.disjoint_left.mpr fun i l h => Nat.not_lt_of_ge (show i ≤ k from l) (show k < i from h))
  have h := lt_of_le_of_lt
    (cross_bound (v.intL.sub (ZVal.integer j)) (v.intR.sub (ZVal.integer (z-j))) ind)
    (almost_bit eq v.bit e)
  have g := lt_of_le_of_lt
    (cross_bound_prev (v.intL.sub (ZVal.integer j)) (v.intR.sub (ZVal.integer (z-j))) ind)
    (almost_bit eq v.bit e)
  simpa only [map_sub,expect_const,Int.cast_sub] using And.intro h g

theorem Cut.track (v : Cut F k) (e : Near F z) {j : ℤ}
    (lo : 3/16 ≤ expect v.l-(j:ℝ)) (hi : expect v.l-(j:ℝ) ≤ 13/16) :
    |expect v.b-(expect v.l-j)| < 1/25 := by
  have eq := e.mean
  rw [v.read,map_sub,map_add,abs_lt] at eq
  obtain ⟨a,b⟩ := v.bound e j
  rw [abs_lt]
  constructor
  · by_contra! w
    have small : expect v.r-((z:ℝ)-j) < -(3/100) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr small.le)]
  by_contra! w
  have big : 3/100 < expect v.r-((z:ℝ)-j) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr big.le)]

end
end YesMetaZFC.HilbertRange
