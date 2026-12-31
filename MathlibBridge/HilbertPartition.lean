import HilbertBoundary

/-! # 有限状态的切口和完整左端点 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

open Term
variable {k m b : ℕ} {s : Finset Term}

def value (s : Finset Term) : Signal := ∑ a ∈ s, term a

theorem term_local (a : Term) (x y : Ω) (h : x (level a) = y (level a))
    (g : x (level a+1) = y (level a+1)) : term a x = term a y := by
  cases a with
  | pos k i =>
    simp only [level_pos] at h
    simp only [term,atom_val,h]
  | neg k i j =>
    simp only [level_neg] at h g
    simp only [term,neg_apply,mul_apply,atom_val,h,g]

theorem left_local (k : ℕ) (a : Term) : Depends (Set.Iic k) (left k a) := by
  intro x y h
  cases a with
  | pos n i =>
    rw [left]
    split
    · next r => rw [term,atom_val,atom_val,h n r]
    rfl
  | neg n i j =>
    rw [left]
    split
    · next r => exact term_local _ x y (h n (Nat.le_of_lt r)) (h (n+1) r)
    rfl

theorem right_local (k : ℕ) (a : Term) : Depends (Set.Ioi k) (right k a) := by
  unfold right
  split
  · next p => exact fun x y h => term_local a x y (h _ p) (h _ (Nat.lt_succ_of_lt p))
  exact Depends.zero _

def divide (s : Finset Term) (k : ℕ) : Cut (value s) k where
  l := ∑ a ∈ s, left k a
  r := ∑ a ∈ s, right k a
  b := ∑ a ∈ s, boundary k a
  left := Depends.sum fun a _ => left_local k a
  right := Depends.sum fun a _ => right_local k a
  intL := ZVal.sum fun a => by
    cases a <;> rw [left] <;> split
    · exact integral_term _
    · exact ZVal.zero
    · exact integral_term _
    exact ZVal.zero
  intR := ZVal.sum fun a => by
    unfold right
    split
    · exact integral_term _
    exact ZVal.zero
  bit := bit_boundary s k
  read := by
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => decompose k a

theorem initial_left (h : ∀ a ∈ s, level a < k) :
    (divide s k).l = value s := by
  apply Finset.sum_congr rfl
  intro a z
  have l := h _ z
  cases a with
  | pos n i => exact ite_eq_left (show n ≤ k from l.le)
  | neg n i j => exact ite_eq_left (show n < k from l)

theorem final_left (bk : b ≤ k) (h : ∀ a, level a ≤ k → (a ∈ s ↔ b ≤ level a)) :
    (divide s k).l = 1 := by
  have full (n : ℕ) (le : n ≤ k) : (∑ a ∈ s, layerPos n a) = ∑ a ∈ s, boundary n a := by
    apply SimpleFunc.ext
    intro ω
    rw [layer_sum,boundary_sum]
    simp only [h (pos n (ω n)) le,h (neg n (ω n) (ω (n+1))) le,level_pos,level_neg]
  have last : (∑ a ∈ s, layerPos k a) = 1 := by
    apply SimpleFunc.ext
    intro ω
    rw [layer_sum,ite_eq_left ((h (pos k (ω k)) (Nat.le_refl k)).mpr bk),one_at]
  change (∑ a ∈ s, left k a) = 1
  simp only [left_layers,Finset.sum_sub_distrib]
  rw [Finset.sum_comm,Finset.sum_comm (s := s) (t := Finset.range k),
    Finset.sum_range_succ,last,Finset.sum_congr rfl
      (fun n h => full n (Finset.mem_range.mp h).le)]
  abel

structure Walk (b : ℕ) (S : ℕ → Finset Term) : Prop where
  step : ∀ n, S (n+1) = S n ∨ ∃ a ∉ S n, S (n+1) = insert a (S n)
  allowed : ∀ n a, a ∈ S n → b ≤ level a
  all : ∀ a, b ≤ level a → ∀ᶠ n in atTop, a ∈ S n

variable {S : ℕ → Finset Term}

theorem Walk.mono (p : Walk b S) : Monotone S := by
  apply monotone_nat_of_le_succ
  intro n
  rcases p.step n with h|⟨a,_,h⟩
  · exact h.ge
  rw [h]
  exact Finset.subset_insert _ _

theorem Walk.steps (p : Walk b S) (v : Term → Signal) (small : ∀ a, |expect (v a)| ≤ 1/16)
    (n : ℕ) :
    |expect (∑ a ∈ S (n+1), v a) - expect (∑ a ∈ S n, v a)| ≤ 1/16 := by
  rcases p.step n with h|⟨a,u,h⟩
  · rw [h,sub_self,abs_zero]; norm_num
  rw [h,Finset.sum_insert u,map_add,add_sub_cancel_right]
  exact small a

theorem Walk.last (p : Walk b S) (bk : b ≤ k) :
    ∀ᶠ n in atTop, (divide (S n) k).l = 1 := by
  have h : ∀ᶠ n in atTop, ∀ a ∈ (Finset.range (k+1)).biUnion ids,
      b ≤ level a → a ∈ S n := by
    rw [eventually_all_finset]
    intro a _
    by_cases b : b ≤ level a
    · exact (p.all a b).mono fun _ y _ => y
    exact Eventually.of_forall fun _ y => (b y).elim
  filter_upwards [h] with n u
  exact final_left bk fun a low => ⟨p.allowed n a,u a (Finset.mem_biUnion.mpr
    ⟨level a,Finset.mem_range.mpr (by omega),in_ids a⟩)⟩

theorem Walk.binary (p : Walk b S) {z : ℤ}
    (near : ∀ᶠ n in atTop, Near (value (S n)) z) : z = 0 ∨ z = 1 := by
  obtain ⟨s,e⟩ := eventually_atTop.mp near
  let k := b + (S s).sup level + 1
  apply only_bits (k := k) (fun n => divide (S n) k) e
  · exact initial_left (fun a r => by
      have t : level a ≤ (S s).sup level := Finset.le_sup r
      unfold k
      omega)
  · exact p.last (by unfold k; omega)
  · exact p.steps (left k) (small_left k)
  exact fun _ _ w => mono_boundary (p.mono w) _

end
end YesMetaZFC.HilbertRange
