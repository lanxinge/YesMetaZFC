import HilbertTerms

/-! # 将一个有限状态分成切口左部、右部和零一边界 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

open Term
variable {k m b : ℕ} {s : Finset Term}

def left (k : ℕ) : Term → Signal
  | pos n i => if n ≤ k then term (pos n i) else 0
  | neg n i j => if n < k then term (neg n i j) else 0

def right (k : ℕ) (a : Term) := if k < level a then term a else 0

def boundary (k : ℕ) : Term → Signal
  | pos _ _ => 0
  | neg n i j => if n = k then -term (neg n i j) else 0

def layerPos (k : ℕ) : Term → Signal
  | pos n i => if n = k then term (pos n i) else 0
  | neg _ _ _ => 0

theorem boundary_at (k : ℕ) (a : Term) (ω : Ω) :
    boundary k a ω = if a = neg k (ω k) (ω (k+1)) then 1 else 0 := by
  cases a with
  | pos n i => simp [boundary]
  | neg n i j =>
    by_cases h : n = k
    · subst n
      simp [boundary,term,mul_apply,atom_val,eq_comm]
      split <;> split <;> simp_all
    simp [boundary,h]

theorem layer_at (k : ℕ) (a : Term) (ω : Ω) :
    layerPos k a ω = if a = pos k (ω k) then 1 else 0 := by
  cases a with
  | pos n i =>
    by_cases h : n = k
    · subst n
      simp [layerPos,term,atom_val,eq_comm]
    simp [layerPos,h]
  | neg n i j => simp [layerPos]

theorem boundary_sum (s : Finset Term) (k : ℕ) (ω : Ω) :
    (∑ a ∈ s, boundary k a) ω = if neg k (ω k) (ω (k+1)) ∈ s then 1 else 0 := by
  rw [eval_sum]
  simp only [boundary_at,Finset.sum_ite_eq']

theorem layer_sum (s : Finset Term) (k : ℕ) (ω : Ω) :
    (∑ a ∈ s, layerPos k a) ω = if pos k (ω k) ∈ s then 1 else 0 := by
  rw [eval_sum]
  simp only [layer_at,Finset.sum_ite_eq']

theorem bit_boundary (s : Finset Term) (k : ℕ) : Binary (∑ a ∈ s, boundary k a) := by
  intro ω
  rw [boundary_sum]
  split <;> simp

theorem mono_boundary {s v : Finset Term} (h : s ⊆ v) (k : ℕ) :
    expect (∑ a ∈ s, boundary k a) ≤ expect (∑ a ∈ v, boundary k a) := by
  apply expect_mono
  intro ω
  rw [boundary_sum,boundary_sum]
  split
  · next e => rw [ite_eq_left (h e)]
  split <;> norm_num

theorem decompose (k : ℕ) (a : Term) : term a = left k a + right k a - boundary k a := by
  cases a with
  | pos n i =>
    rcases le_or_gt n k with h|h
    · simp [left,right,boundary,h,not_lt_of_ge h]
    simp [left,right,boundary,h,not_le_of_gt h]
  | neg n i j =>
    rcases lt_trichotomy n k with e|e|e
    · simp [left,right,boundary,e,not_lt_of_ge e.le,e.ne]
    · subst n
      simp [left,right,boundary]
    simp [left,right,boundary,e,not_lt_of_ge e.le,e.ne']

theorem left_layers (k : ℕ) (a : Term) :
    left k a = (∑ m ∈ Finset.range (k+1), layerPos m a) -
      ∑ m ∈ Finset.range k, boundary m a := by
  cases a with
  | pos n i => simp [left,layerPos,boundary,Finset.sum_ite_eq]
  | neg n i j =>
    simp [left,layerPos,boundary,Finset.sum_ite_eq]
    split <;> simp

theorem small_left (k : ℕ) (a : Term) : |expect (left k a)| ≤ 1/16 := by
  cases a <;> simp only [left] <;> split
  · exact small_term _
  · norm_num
  · exact small_term _
  norm_num

end
end YesMetaZFC.HilbertRange
