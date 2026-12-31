import HilbertRectangles

/-! # 每组读完时只有被选中的首层留下读数 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

open Term
variable {w : Switch} {q : Slot} {s : Finset Entry} {k : ℕ} {i : Face k}

theorem whole_initial (w : Switch) (q : Slot) :
    value (visits (whole w q none) q) = if w q then 1 else 0 := by
  apply SimpleFunc.ext
  intro ω
  rw [(whole_same w q none).read_initial]
  cases h : w q <;> simp [whole_parts,label,h]

theorem whole_off (w : Switch) (q : Slot) (k : ℕ) (i : Face k)
    (e : w q = false) :
    value (visits (whole w q (some ⟨k,i⟩)) q) = 0 := by
  apply SimpleFunc.ext
  intro ω
  rw [(whole_same w q _).read_row e]
  by_cases h : start q ≤ k
  · simp [whole_parts,label,e,not_lt_of_ge h,h]
  simp [whole_parts,h]

theorem whole_on (w : Switch) (q : Slot) (k : ℕ) (j : Face (k+1))
    (e : w q = true) :
    value (visits (whole w q (some ⟨k+1,j⟩)) q) = 0 := by
  apply SimpleFunc.ext
  intro ω
  rw [(whole_same w q _).read_column e]
  by_cases h : start q ≤ k
  · have lt : start q < k+1 := Nat.lt_succ_of_le h
    simp [whole_parts,label,e,h,not_lt_of_ge h,lt.ne',lt.le,not_lt_of_ge lt.le]
  by_cases eq : k+1 = start q
  · simp [whole_parts,label,e,eq,h]
  have u : ¬start q ≤ k+1 := by omega
  simp [whole_parts,h,u]

theorem whole_zero (w : Switch) (q : Slot) (k : ℕ) (i : Face k) :
    value (visits (whole w q (some ⟨k,i⟩)) q) = 0 := by
  cases h : w q with
  | false => exact whole_off w q k i h
  | true =>
    cases k with
    | zero => rw [(whole_same w q _).col_empty h]; simp [value]
    | succ k => exact whole_on w q k i h

theorem sum_initial (w : Switch) (v : Bank) (q : Slot) :
    packetSum (finite_dest w) (entries v) (q,none) =
      if w q then showPublic (v q) else 0 := by
  change ledger v (whole w q none) = _
  rw [(whole_same w q _).signal,whole_initial]
  split <;> simp

theorem sum_rest (w : Switch) (v : Bank) (q : Slot) (k : ℕ) (i : Face k) :
    packetSum (finite_dest w) (entries v) (q,some ⟨k,i⟩) = 0 := by
  change ledger v (whole w q _) = _
  rw [(whole_same w q _).signal,whole_zero,map_zero]

theorem Same.off_initial (h : Same w q none s) (off : w q = false) :
    value (visits s q) = 0 := by
  have e : visits s q = ∅ := Finset.eq_empty_of_forall_notMem fun _ u => by
    have x := (h.initial u).1
    simp [off] at x
  simp [e,value]

theorem Same.before (h : Same w q (some ⟨k,i⟩) s) (low : k < start q) :
    value (visits s q) = 0 := by
  have e : visits s q = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a l
    obtain ⟨r,u⟩ := h.parts l
    have z := within (w q) (start q) a
    rw [u,cap] at z
    omega
  simp [e,value]

end
end YesMetaZFC.HilbertRange
