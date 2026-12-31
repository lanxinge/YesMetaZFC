import HilbertSignals

/-! # 中心化的平方范数正好是方差 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

variable {ι : Type} {f g : Signal}

def eval (ω : Ω) : Signal →+ ℝ where
  toFun f := f ω
  map_zero' := rfl
  map_add' _ _ := rfl

theorem eval_sum (ω : Ω) (s : Finset ι) (u : ι → Signal) :
    (∑ i ∈ s, u i) ω = ∑ i ∈ s, u i ω := map_sum (eval ω) u s

@[simp] theorem zero_at (ω : Ω) : (0 : Signal) ω = 0 := rfl
@[simp] theorem one_at (ω : Ω) : (1 : Signal) ω = 1 := rfl
@[simp] theorem constant_zero : constant 0 = 0 := rfl
@[simp] theorem constant_one : constant 1 = 1 := rfl
@[simp] theorem expect_one : expect 1 = 1 := expect_const 1

theorem expect_mul (r : ℝ) (f : Signal) : expect (constant r * f) = r * expect f :=
  integral_const_mul r f

theorem expect_right (r : ℝ) (f : Signal) : expect (f * constant r) = expect f * r := by
  rw [mul_comm,expect_mul,mul_comm]

theorem embed_constant (a : ℝ) : embed (constant a) = Lp.const 2 P a :=
  MemLp.toLp_const _ _ _

theorem norm_const (a : ℝ) : ‖Lp.const 2 P a‖ = |a| := by
  simp [Lp.norm_const _ _ _ (by norm_num : (2 : ℝ≥0∞) ≠ 0)]

theorem center_eq (f : Signal) : centered f = embed (f - constant (expect f)) := by
  rw [map_sub,embed_constant]
  rfl

@[simp] theorem centered_const (a : ℝ) : centered (constant a) = 0 := by
  rw [center_eq,expect_const,sub_self,map_zero]

@[simp] theorem centered_one : centered 1 = 0 := centered_const 1

theorem sq_error (f : Signal) (m : ℝ) :
    ‖embed (f-constant m)‖^2 = expect (f*f) - 2*m*expect f + m^2 := by
  rw [sq_norm,sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub,expect_right,expect_mul,
    expect_mul,expect_const]
  ring

theorem variance_eq (f : Signal) :
    ‖centered f‖^2 = expect (f*f) - (expect f)^2 := by
  rw [center_eq,sq_error]
  ring

theorem mean_le (f : Signal) : |expect f| ≤ ‖embed f‖ := by
  have h := sq_nonneg ‖centered f‖
  rw [variance_eq,← sq_norm] at h
  nlinarith [sq_abs (expect f),norm_nonneg (embed f),abs_nonneg (expect f)]

theorem centered_le (f : Signal) : ‖centered f‖ ≤ ‖embed f‖ := by
  have h := variance_eq f
  rw [← sq_norm] at h
  nlinarith [sq_nonneg (expect f),norm_nonneg (centered f),norm_nonneg (embed f)]

theorem total_error (f : Signal) (m : ℝ) :
    ‖embed (f-constant m)‖^2 = ‖centered f‖^2 + (expect f-m)^2 := by
  rw [variance_eq,sq_error]
  ring

def ZVal (f : Signal) := ∀ ω, ∃ z : ℤ, f ω = (z:ℝ)

theorem ZVal.add (a : ZVal f) (b : ZVal g) : ZVal (f+g) := by
  intro ω
  obtain ⟨m,u⟩ := a ω
  obtain ⟨n,v⟩ := b ω
  exact ⟨m+n,by rw [add_apply,u,v,Int.cast_add]⟩

theorem ZVal.neg (a : ZVal f) : ZVal (-f) := by
  intro ω
  obtain ⟨m,u⟩ := a ω
  exact ⟨-m,by rw [neg_apply,u,Int.cast_neg]⟩

theorem ZVal.sub (a : ZVal f) (b : ZVal g) : ZVal (f-g) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

theorem ZVal.integer (k : ℤ) : ZVal (constant k) := fun _ => ⟨k,rfl⟩

theorem ZVal.zero : ZVal 0 := fun _ => ⟨0,by simp⟩

theorem ZVal.sum {s : Finset ι} {u : ι → Signal} (h : ∀ i, ZVal (u i)) :
    ZVal (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ZVal.zero
  | @insert x s hx ih => rw [Finset.sum_insert hx]; exact (h x).add ih

theorem ZVal.moment (h : ZVal f) : expect f ≤ expect (f*f) := by
  apply expect_mono
  intro ω
  obtain ⟨k,v⟩ := h ω
  rw [mul_apply,v]
  rcases (show k ≤ 0 ∨ 1 ≤ k by omega) with u|u
  · have b : (k:ℝ) ≤ 0 := by exact_mod_cast u
    nlinarith [sq_nonneg (k:ℝ)]
  have b : 1 ≤ (k:ℝ) := by exact_mod_cast u
  nlinarith

def closest (x : ℝ) : ℤ := ⌊x + 1/2⌋

theorem near_closest (x : ℝ) : |x-(closest x:ℝ)| ≤ 1/2 := by
  rw [abs_le,closest]
  constructor <;> linarith [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]

theorem ZVal.round (h : ZVal f) :
    |expect f - (closest (expect f):ℝ)| ≤ 2*‖centered f‖^2 := by
  let k := closest (expect f)
  have a := h.sub (ZVal.integer k)
  have b := a.moment
  have c := a.neg.moment
  rw [map_neg,neg_mul_neg] at c
  rw [← sq_norm,total_error,map_sub,expect_const] at b c
  have d : |expect f-(k:ℝ)| ≤ ‖centered f‖^2+(expect f-k)^2 := abs_le.mpr ⟨by linarith,b⟩
  have e : |expect f-(k:ℝ)| ≤ 1/2 := near_closest _
  change |expect f-(k:ℝ)| ≤ _
  nlinarith [sq_abs (expect f-(k:ℝ)),abs_nonneg (expect f-(k:ℝ))]

theorem integer_gap {a b : ℤ} (h : |(a:ℝ)-b| < 1) : a = b := by
  rw [abs_lt] at h
  have x : a < b+1 := by exact_mod_cast (show (a:ℝ)<b+1 by linarith)
  have y : b < a+1 := by exact_mod_cast (show (b:ℝ)<a+1 by linarith)
  omega

theorem no_jump {x y : ℝ} {a b : ℤ} (p : |x-(a:ℝ)| < 1/8)
    (q : |y-(b:ℝ)| < 1/8) (r : |x-y| ≤ 1/16) : a = b := by
  apply integer_gap
  rw [abs_lt] at p q ⊢
  rw [abs_le] at r
  constructor <;> linarith

end
end YesMetaZFC.HilbertRange
