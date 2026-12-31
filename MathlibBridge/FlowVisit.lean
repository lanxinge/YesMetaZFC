import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp


/-! # 单向概率流在各顶点的总访问量

列和至多为 1 的非负矩阵，只允许从低价到高价的非零条目。
反向迭代时，同一个顶点最多收到初始总质量。证明仅用非负级数换序。
-/

open scoped ENNReal
open Filter Topology
namespace YesMetaZFC.Envelopes
noncomputable section
universe u
variable {V : Type u}

structure OrderedKernel_l (x : V → ℝ) (R : V → V → ℝ≥0∞) : Prop where
  up : ∀ i j, R i j ≠ 0 → x i < x j
  bound : ∀ j, ∑' i, R i j ≤ 1

def move_l (R : V → V → ℝ≥0∞) (a : V → ℝ≥0∞) (i : V) := ∑' j, R i j * a j
def level_l (R : V → V → ℝ≥0∞) (a : V → ℝ≥0∞) : ℕ → V → ℝ≥0∞
  | 0 => a
  | n+1 => move_l R (level_l R a n)
def above_l (x : V → ℝ) (i : V) (a : V → ℝ≥0∞) :=
  ∑' j, if x i ≤ x j then a j else 0
def visits_l (R : V → V → ℝ≥0∞) (a : V → ℝ≥0∞) (i : V) :=
  ∑' n, level_l R a n i

variable {x : V → ℝ} {R : V → V → ℝ≥0∞} {a : V → ℝ≥0∞}

theorem OrderedKernel_l.step_l (h : OrderedKernel_l x R) (a : V → ℝ≥0∞) (i : V) :
    a i + above_l x i (move_l R a) ≤ above_l x i a := by
  classical
  let c j k := if x i ≤ x k then R k j * a j else 0
  have eq : above_l x i (move_l R a) = ∑' j, ∑' k, c j k := by
    rw [tsum_comm (f := c)]
    apply tsum_congr
    intro k
    by_cases l : x i ≤ x k
    · simp only [c,l,ite_true,move_l]
    simp [c,l]
  have split : a i + (∑' j, if x i < x j then a j else 0) ≤ above_l x i a := by
    have one : a i = ∑' j, if j = i then a j else 0 := (tsum_ite_eq i a).symm
    rw [one,← tsum_add]
    apply tsum_le_tsum
    intro j
    by_cases e : j = i
    · subst j
      simp
    by_cases h : x i < x j
    · simp [e,h,h.le]
    simp [e,h]
  rw [eq]
  apply le_trans _ split
  apply add_le_add_right
  apply tsum_le_tsum
  intro j
  dsimp only
  split
  · calc
      ∑' k, c j k ≤ ∑' k, R k j * a j := tsum_le_tsum (fun k => by
        unfold c
        split <;> simp)
      _ ≤ a j := by
        rw [ENNReal.tsum_mul_right]
        simpa using mul_le_mul_left (h.bound j) (a j)
  · next no =>
    have zero k : c j k = 0 := by
      unfold c
      split
      · next w =>
        have bad : R k j = 0 := Classical.byContradiction fun n => no (w.trans_lt (h.up _ _ n))
        rw [bad,zero_mul]
      rfl
    simp [zero]

theorem OrderedKernel_l.visits_le_l (h : OrderedKernel_l x R)
    (bound : ∑' i, a i ≤ 1) (i : V) : visits_l R a i ≤ 1 := by
  have cap (n : ℕ) : (∑ k ∈ Finset.range n, level_l R a k i) +
      above_l x i (level_l R a n) ≤ 1 := by
    induction n with
    | zero =>
      rw [Finset.sum_range_zero,zero_add,level_l]
      exact (tsum_le_tsum (f := fun j => if x i ≤ x j then a j else 0)
        (fun j => by dsimp only; split <;> simp)).trans bound
    | succ n ih =>
      rw [Finset.sum_range_succ,add_assoc,level_l]
      exact (add_le_add_right (h.step_l _ i) _).trans ih
  rw [visits_l,ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n => le_self_add.trans (cap n)

theorem visit_equation_l (a : V → ℝ≥0∞) (R : V → V → ℝ≥0∞) (i : V) :
    visits_l R a i = a i + ∑' j, R i j * visits_l R a j := by
  unfold visits_l
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [level_l,move_l,← ENNReal.tsum_mul_left]
  rw [tsum_comm (f := fun n j => R i j * level_l R a n j)]

end
end YesMetaZFC.Envelopes
