import HilbertAssign

/-! # 读取任意一份行组或列组的中间状态 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

open Term
variable {w : Switch} {q : Slot} {s : Finset Entry}
  {k m : ℕ} {i : Face k} {j : Face (k+1)} {T : Finset Term}

theorem selection {n m : ℕ} (h : ∀ a ∈ T, term a = layerPos n a - boundary m a)
    (ω : Ω) :
    value T ω = (if pos n (ω n) ∈ T then 1 else 0) -
                (if neg m (ω m) (ω (m+1)) ∈ T then 1 else 0) := by
  unfold value
  rw [Finset.sum_congr rfl h,Finset.sum_sub_distrib,sub_apply,layer_sum,boundary_sum]

theorem Same.initial (h : Same w q none s) {a : Term} (e : a ∈ visits s q) :
    w q = true ∧ ∃ i, a = pos (start q) i := by
  obtain ⟨y,z⟩ := h.parts e
  cases a with
  | pos n r =>
    simp only [level_pos] at y
    simp only [label,not_lt_of_ge y,false_or,ite_eq_left_iff,reduceCtorEq,imp_false,
      not_not] at z
    obtain ⟨on,rfl⟩ := z
    exact ⟨on,r,rfl⟩
  | neg n r t =>
    simp only [level_neg] at y
    simp only [label,not_lt_of_ge y,ite_false] at z
    split at z <;> contradiction

theorem Same.row (h : Same w q (some ⟨k,i⟩) s) (off : w q = false)
    {a : Term} (e : a ∈ visits s q) :
    start q ≤ k ∧ (a = pos k i ∨ ∃ j, a = neg k i j) := by
  obtain ⟨y,z⟩ := h.parts e
  rw [off] at z
  cases a with
  | pos n r =>
    simp only [level_pos] at y
    simp [label,not_lt_of_ge y] at z
    obtain ⟨rfl,t⟩ := z
    exact ⟨y,Or.inl (by rw [eq_of_heq t])⟩
  | neg n r t =>
    simp only [level_neg] at y
    simp [label,not_lt_of_ge y] at z
    obtain ⟨rfl,g⟩ := z
    exact ⟨y,Or.inr ⟨t,by rw [eq_of_heq g]⟩⟩

theorem Same.col (h : Same w q (some ⟨k,i⟩) s) (on : w q = true)
    {a : Term} (e : a ∈ visits s q) : start q < k := by
  obtain ⟨y,z⟩ := h.parts e
  rw [on] at z
  cases a with
  | pos n r =>
    simp only [level_pos] at y
    simp [label,not_lt_of_ge y] at z
    omega
  | neg n r t =>
    simp only [level_neg] at y
    simp [label,not_lt_of_ge y] at z
    omega

theorem Same.column (h : Same w q (some ⟨k+1,j⟩) s) (on : w q = true)
    {a : Term} (e : a ∈ visits s q) :
    a = pos (k+1) j ∨ ∃ i, a = neg k i j := by
  obtain ⟨y,z⟩ := h.parts e
  have b := h.col on e
  rw [on] at z
  cases a with
  | pos n r =>
    simp only [level_pos] at y
    have n : n = k+1 := by
      simp only [label,not_lt_of_ge y,false_or,true_and] at z
      split at z
      · contradiction
      exact congrArg Sigma.fst (Option.some.inj z)
    subst n
    simp [label,not_lt_of_ge y,b.ne'] at z
    exact Or.inl (by rw [z])
  | neg n r t =>
    simp only [level_neg] at y
    simp [label,not_lt_of_ge y] at z
    obtain ⟨rfl,g⟩ := z
    exact Or.inr ⟨r,by rw [eq_of_heq g]⟩

theorem Same.read_initial (h : Same w q none s) (ω : Ω) :
    value (visits s q) ω =
      if pos (start q) (ω (start q)) ∈ visits s q then 1 else 0 := by
  have e : value (visits s q) = ∑ a ∈ visits s q, layerPos (start q) a := by
    apply Finset.sum_congr rfl
    intro a x
    obtain ⟨i,rfl⟩ := (h.initial x).2
    simp [layerPos]
  rw [e,layer_sum]

theorem Same.read_row (h : Same w q (some ⟨k,i⟩) s) (off : w q = false) (ω : Ω) :
    value (visits s q) ω =
      (if pos k (ω k) ∈ visits s q then 1 else 0) -
        (if neg k (ω k) (ω (k+1)) ∈ visits s q then 1 else 0) := by
  apply selection
  intro a t
  rcases (h.row off t).2 with rfl|⟨l,rfl⟩ <;> simp [boundary,layerPos]

theorem Same.read_column (h : Same w q (some ⟨k+1,j⟩) s) (on : w q = true) (ω : Ω) :
    value (visits s q) ω =
      (if pos (k+1) (ω (k+1)) ∈ visits s q then 1 else 0) -
        (if neg k (ω k) (ω (k+1)) ∈ visits s q then 1 else 0) := by
  apply selection
  intro a t
  rcases h.column on t with rfl|⟨l,rfl⟩ <;> simp [boundary,layerPos]

theorem Same.col_empty {i : Face 0} (h : Same w q (some ⟨0,i⟩) s) (on : w q = true) :
    visits s q = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ u => Nat.not_lt_zero _ (h.col on u)

end
end YesMetaZFC.HilbertRange
