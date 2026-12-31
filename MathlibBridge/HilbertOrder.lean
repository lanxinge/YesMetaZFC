import HilbertLabels

/-! # 可数多组有限项有按组顺序完整读出的置换 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

variable {ι κ : Type}

def FiniteFibers (key : ι → κ) := ∀ j, Set.Finite {i | key i = j}

variable {key : ι → κ}

def blocks (p : FiniteFibers key) (j : κ) := (p j).toFinset
@[simp] theorem mem_blocks (p : FiniteFibers key) (i : ι) (j : κ) :
    i ∈ blocks p j ↔ key i = j := (p j).mem_toFinset

theorem FiniteFibers.tendsto (p : FiniteFibers key) : Tendsto key cofinite cofinite := by
  rw [tendsto_def]
  intro s h
  have a : (⋃ j ∈ sᶜ, {i | key i = j}).Finite := h.biUnion (fun j _ => p j)
  apply a.subset
  intro i hi
  exact Set.mem_biUnion hi (show key i = key i from rfl)

theorem FiniteFibers.compose {α : Type} {g : κ → α} (p : FiniteFibers key)
    (b : Function.Injective g) : FiniteFibers (g ∘ key) := by
  intro j
  by_cases h : ∃ i, (g ∘ key) i = j
  · obtain ⟨i,rfl⟩ := h
    exact (p (key i)).subset fun a e => b e
  exact Set.finite_empty.subset fun i e => (h ⟨i,e⟩).elim

theorem injective_fibers {f : ι → κ} (p : Function.Injective f) : FiniteFibers f := by
  intro j
  apply Set.Subsingleton.finite
  exact fun _ u _ v => p (Eq.trans u (Eq.symm v))

def offset (m : ℕ → ℕ) : ℕ → ℕ := Nat.rec 0 fun n v => v + m n + 1

theorem space_between (m : ℕ → ℕ) {a b : ℕ} (h : a < b) :
    offset m a + m a < offset m b := by
  have mono : Monotone (offset m) := by
    apply monotone_nat_of_le_succ
    intro i
    change offset m i ≤ offset m i + m i + 1
    omega
  have first : offset m a + m a + 1 = offset m (a+1) := rfl
  exact first.le.trans (mono h)

theorem ordered_index [Countable ι] {k : ι → ℕ} (finite : FiniteFibers k) :
    ∃ f : ι → ℕ, Function.Injective f ∧ ∀ i j, k i < k j → f i < f j := by
  obtain ⟨u,inj⟩ := Countable.exists_injective_nat ι
  let m j := (blocks finite j).sup u
  let f i := offset m (k i) + u i
  have b (i : ι) : u i ≤ m (k i) := Finset.le_sup ((mem_blocks finite _ _).mpr rfl)
  have inc i j (h : k i < k j) : f i < f j := by
    unfold f
    exact lt_of_le_of_lt (Nat.add_le_add_left (b i) _) ((space_between m h).trans_le
      (Nat.le_add_right _ _))
  refine ⟨f,fun i j e => ?_,inc⟩
  rcases lt_trichotomy (k i) (k j) with l|l|l
  · exact ((inc i j l).ne e).elim
  · unfold f at e
    rw [l] at e
    exact inj (Nat.add_left_cancel e)
  exact ((inc j i l).ne e.symm).elim

theorem sorted [Countable ι] [Infinite ι] {k : ι → ℕ} (finite : FiniteFibers k) :
    ∃ e : ℕ ≃ ι, Monotone (k ∘ e) := by
  obtain ⟨f,inj,inc⟩ := ordered_index finite
  have : Infinite (Set.range f) := (Set.infinite_range_of_injective inj).to_subtype
  let r := Nat.Subtype.orderIsoOfNat (Set.range f)
  let e := r.toEquiv.trans (Equiv.ofInjective _ inj).symm
  have ok (n : ℕ) : f (e n) = (r n).val :=
    congrArg Subtype.val ((Equiv.ofInjective _ inj).apply_symm_apply (r n))
  refine ⟨e,fun a b u => ?_⟩
  by_contra! v
  have w : f (e b) < f (e a) := inc _ _ v
  rw [ok,ok] at w
  exact (not_lt_of_ge (show (r a).val ≤ (r b).val from r.monotone u)) w

end
end YesMetaZFC.HilbertRange
