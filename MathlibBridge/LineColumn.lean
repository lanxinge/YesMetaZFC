import LineAttain

/-! # 按编号对第一坐标分账，分账只用于证明，不增加实际坐标 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

open MeasureTheory

variable {s : ℕ → ℝ} {c : Codes} {f p w : Plan} {t : ℝ} {A : Set ℝ}
  {i j d n k : ℕ}

def active_l (n : ℕ) : ℝ := if n%4 = 0 then 1 else 0
def amount_l (n : ℕ) : ℝ := fraction_l n * active_l (owner_l n)
def token_l (c : Codes) (d n : ℕ) : Token_l where
  key := c (owner_l n) d
  mass := amount_l n
  signed := sign_l (owner_l n) * amount_l n
  magnitude := by
    have v : 0 ≤ amount_l n := by
      unfold amount_l active_l
      split <;> simp [(fraction_bounds_l _).1]
    rw [abs_mul,sign_abs_l,one_mul,abs_of_nonneg v]

def column_l (c : Codes) (d : ℕ) : Table ℕ :=
  fun n j => if c n d = j then active_l n else 0

theorem amount_bounds_l (n : ℕ) : 0 ≤ amount_l n ∧ amount_l n ≤ 1 := by
  unfold amount_l active_l
  split
  · rw [mul_one]; exact fraction_bounds_l n
  simp

theorem column_bound_l (c : Codes) (d n j : ℕ) : |column_l c d n j| ≤ 1 := by
  unfold column_l active_l
  split
  · split <;> simp
  simp

theorem column_step_l (c : Codes) (d : ℕ) (f : Plan) (n i : ℕ) :
    |read_l (column_l c d) f (n+1) i - read_l (column_l c d) f n i| ≤ 1 := by
  rw [read_l,read_l,Finset.sum_range_succ,add_sub_cancel_left]
  have small {k : ℕ} : |height_l k * column_l c d k i| ≤ 1 := by
    rw [abs_mul,abs_of_pos (heights_l _).1]
    exact (mul_le_of_le_one_right (heights_l _).1.le (column_bound_l _ _ _ _)).trans
      (heights_l _).2
  rcases raw_sign_l (column_l c d) (f n) with h|h
  · rw [h]; exact small
  rw [h,abs_neg]; exact small

theorem first_amount_l (s : ℕ → ℝ) (c : Codes) (n : ℕ) :
    level_l (lineTable_l s c) n first = amount_l n := by
  simp only [level_l,lineTable_l,amount_l,active_l]
  split
  · rfl
  simp [aux_l,guard,first]

theorem second_amount_l (s : ℕ → ℝ) (c : Codes) (n : ℕ) :
    level_l (lineTable_l s c) n second = amount_l n * s (owner_l n) := by
  simp only [level_l,lineTable_l,amount_l,active_l]
  split
  · rw [mul_one]; rfl
  simp [aux_l,guard,second]

theorem column_level_l (c : Codes) (d n j : ℕ) :
    level_l (column_l c d) n j = (token_l c d n).amt j := by
  by_cases h : c (owner_l n) d = j <;>
    simp [Token_l.amt,token_l,amount_l,level_l,column_l,h]

theorem marker_level_l (s : ℕ → ℝ) (c : Codes) (j : ℕ) (late : d < owner_l n) :
    level_l (lineTable_l s c) n (digit d j) = (token_l c d n).mark j * height_l d := by
  simp only [Token_l.mark,token_l,amount_l,level_l,lineTable_l,active_l]
  split
  · simp only [signedRow_l,digit,page_l,late,true_and]
    split <;> ring
  simp [aux_l,digit,guard]

theorem owns_l (u : left_l d < n) : d ≤ owner_l n :=
  le_of_not_gt fun e => (where_l n).2.not_ge ((starts_l.le_l e).trans u.le)

theorem owner_mono_l : Monotone owner_l := fun _ _ u =>
  le_of_not_gt fun e => (where_l _).2.not_ge
    ((starts_l.le_l e).trans ((where_l _).1.trans u))

theorem col_small_l (c : Codes) (d n i : ℕ) :
    0 ≤ level_l (column_l c d) n i ∧ level_l (column_l c d) n i ≤ 1 := by
  rw [column_level_l,Token_l.amt]
  split
  · exact amount_bounds_l n
  simp

end
end YesMetaZFC.PeakLimits
