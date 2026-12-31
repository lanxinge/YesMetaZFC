import HilbertBinary

/-! # Kadets 的独立分割与相邻矩形 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

inductive Term where
  | pos (k : ℕ) (i : Face k)
  | neg (k : ℕ) (i : Face k) (j : Face (k+1))
  deriving DecidableEq

open Term

def level : Term → ℕ
  | pos k _ | neg k _ _ => k

def ids (k : ℕ) : Finset Term :=
  (Finset.univ.image (pos k)) ∪
    (Finset.univ.image (fun p : Face k × Face (k+1) => neg k p.1 p.2))

@[simp] theorem level_pos (k : ℕ) (i : Face k) : level (pos k i) = k := rfl
@[simp] theorem level_neg (k : ℕ) (i : Face k) (j : Face (k+1)) :
    level (neg k i j) = k := rfl

theorem in_ids (u : Term) : u ∈ ids (level u) := by
  cases u with
  | pos k i => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  | neg k i j =>
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)

instance : Countable Term := by
  rw [← Set.countable_univ_iff]
  exact (Set.countable_iUnion fun k => (ids k).finite_toSet.countable).mono
    fun u _ => Set.mem_iUnion.mpr ⟨level u,in_ids u⟩

instance : Infinite Term :=
  Infinite.of_injective (fun k => pos k 0) (fun _ _ e => congrArg level e)

variable {k b : ℕ} {s : Finset Term}

def atom (k : ℕ) (i : Face k) : Signal :=
  SimpleFunc.piecewise (get k ⁻¹' {i}) ((get_meas k) (measurableSet_singleton i)) 1 0

theorem atom_val (k : ℕ) (i : Face k) (ω : Ω) :
    atom k i ω = if ω k = i then 1 else 0 := by
  classical
  simp [atom,SimpleFunc.piecewise_apply,get]

theorem atom_prob (k : ℕ) (i : Face k) : expect (atom k i) = 1/(size k:ℝ) := by
  let S := get k ⁻¹' {i}
  have m : MeasurableSet S := (get_meas k) (measurableSet_singleton i)
  have eq : ⇑(atom k i) = S.indicator 1 := by
    funext ω
    by_cases h : ω k = i <;> simp [S,atom_val,get,h,Set.indicator]
  change (∫ ω, atom k i ω ∂P) = _
  rw [eq,integral_indicator_one m,Measure.real]
  unfold S
  rw [← Measure.map_apply (get_meas k)
    (measurableSet_singleton i),get_law,law,Measure.uniformOfFinset_apply_singleton_of_mem
    (Finset.mem_univ _)]
  simp [Face]

theorem unit_bound (k : ℕ) : 0 < 1/(size k:ℝ) ∧ 1/(size k:ℝ) ≤ 1/16 := by
  have b : 16 ≤ size k := pow_le_pow_right₀ (a := 4) (by decide) (Nat.le_add_left 2 k)
  have z : 16 ≤ (size k:ℝ) := by exact_mod_cast b
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) z⟩

def term : Term → Signal
  | pos k i => atom k i
  | neg k i j => -(atom k i * atom (k+1) j)

theorem integral_term (u : Term) : ZVal (term u) := by
  cases u with
  | pos k i =>
    intro ω
    rw [term,atom_val]
    split
    · exact ⟨1,by simp⟩
    exact ⟨0,by simp⟩
  | neg k i j =>
    intro ω
    rw [term,neg_apply,mul_apply,atom_val,atom_val]
    split
    · split
      · exact ⟨-1,by norm_num⟩
      exact ⟨0,by norm_num⟩
    exact ⟨0,by simp⟩

theorem small_term (u : Term) : |expect (term u)| ≤ 1/16 := by
  cases u with
  | pos k i =>
    rw [term,atom_prob,abs_of_pos (unit_bound _).1]
    exact (unit_bound _).2
  | neg k i j =>
    have a (n : ℕ) (p : Face n) : Depends {n} (atom n p) := by
      intro x y h
      rw [atom_val,atom_val,h _ rfl]
    have v := (a k i).indep (a (k+1) j) (by simp)
    rw [term,map_neg,abs_neg,factor v,atom_prob,atom_prob,abs_of_pos
      (mul_pos (unit_bound _).1 (unit_bound _).1)]
    exact (mul_le_of_le_one_right (unit_bound _).1.le
      ((unit_bound _).2.trans (by norm_num))).trans (unit_bound _).2

end
end YesMetaZFC.HilbertRange
