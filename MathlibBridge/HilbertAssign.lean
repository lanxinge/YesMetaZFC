import HilbertPackets

/-! # 按行、按列与首层激活的有限组划分 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

open Term
abbrev Block := Option (Σ k : ℕ, Face k)
abbrev Key := Slot × Block
abbrev Switch := Slot → Bool

def label (on : Bool) (b : ℕ) : Term → Block
  | pos k i =>
    if k < b ∨ (on = true ∧ k = b) then none else some ⟨k,i⟩
  | neg k i j =>
    if k < b then none else if on then some ⟨k+1,j⟩ else some ⟨k,i⟩

def dest (w : Switch) (e : Entry) : Key := (e.1,label (w e.1) (start e.1) e.2)
def cap (b : ℕ) : Block → ℕ
  | none => b
  | some ⟨k,_⟩ => k

theorem within (on : Bool) (b : ℕ) (a : Term) : level a ≤ cap b (label on b a) := by
  cases a with
  | pos k i => simp only [level_pos,label]; split <;> simp only [cap] <;> omega
  | neg k i j =>
    simp only [level_neg,label]
    split
    · simp only [cap]; omega
    split <;> simp only [cap] <;> omega

theorem finite_dest (w : Switch) : FiniteFibers (dest w) := by
  rintro ⟨q,b⟩
  let J := (Finset.range (cap (start q) b+1)).biUnion ids
  apply (J.finite_toSet.image (fun a => (q,a))).subset
  rintro ⟨p,a⟩ e
  obtain ⟨eq,r⟩ := Prod.mk.inj (show (p,label (w p) (start p) a) = (q,b) from e)
  subst p b
  refine ⟨a,?_,rfl⟩
  exact Finset.mem_biUnion.mpr ⟨level a,Finset.mem_range.mpr
    (Nat.lt_succ_of_le (within _ _ _)),in_ids a⟩

def Same (w : Switch) (q : Slot) (b : Block) (s : Finset Entry) :=
  ∀ e ∈ s, dest w e = (q,b)

variable {w : Switch} {q : Slot} {b : Block} {s : Finset Entry} {a : Term}

theorem Same.key (h : Same w q b s) {e : Entry} (x : e ∈ s) : e.1 = q :=
  congrArg Prod.fst (h e x)

theorem Same.signal (h : Same w q b s) (v : Bank) : ledger v s = deposit v q (value (visits s q)) := by
  rw [visits_value,map_sum,ledger]
  apply Finset.sum_congr rfl
  intro e x
  rw [ite_eq_left (h.key x),entries,h.key x]

theorem Same.parts (h : Same w q b s) {a : Term} (m : a ∈ visits s q) :
    start q ≤ level a ∧ label (w q) (start q) a = b := by
  obtain ⟨r,g⟩ := mem_visits.mp m
  exact ⟨g,congrArg Prod.snd (h _ r)⟩

def whole (w : Switch) (q : Slot) (b : Block) := blocks (finite_dest w) (q,b)
theorem whole_same (w : Switch) (q : Slot) (b : Block) : Same w q b (whole w q b) :=
  fun _ m => (mem_blocks _ _ _).mp m

theorem whole_parts (w : Switch) (q : Slot) (b : Block) (a : Term) :
    a ∈ visits (whole w q b) q ↔
      start q ≤ level a ∧ label (w q) (start q) a = b := by
  refine ⟨(whole_same w q b).parts,fun h => mem_visits.mpr ⟨?_,h.1⟩⟩
  exact (mem_blocks _ _ _).mpr (Prod.ext rfl h.2)

end
end YesMetaZFC.HilbertRange
