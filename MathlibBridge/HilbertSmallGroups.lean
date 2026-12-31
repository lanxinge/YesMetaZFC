import HilbertExcursion

/-! # 除了有限多组，各组内的任何部分选择都很小 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

def Sparse (w : Switch) := ∃ p : Baire, ∀ d i, w (d,i) = true → i = p d

def exceptional (p : Baire) (N : ℕ) : Finset Key :=
  ((Finset.range N).image (fun d => ((d,p d),none))) ∪
  (Finset.range N).biUnion fun d => (Finset.range N).biUnion fun i =>
    (Finset.range N).biUnion fun k =>
      Finset.univ.image (fun j : Face k => ((d,i),some ⟨k,j⟩))

theorem exceptional_group {d i k N : ℕ} (p : Baire) (j : Face k) (l : d+i ≤ k) (r : k < N) :
    ((d,i),some ⟨k,j⟩) ∈ exceptional p N := by
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨d,Finset.mem_range.mpr (by omega),?_⟩
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),?_⟩
  exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr r,Finset.mem_image.mpr
    ⟨j,Finset.mem_univ _,rfl⟩⟩

theorem groups_shrink {w : Switch} (sp : Sparse w) {v : Bank} (b : Bounded v) :
    Dropping (dest w) (entries v) := by
  obtain ⟨p,h⟩ := sp
  intro ε pos
  have z : Tendsto (fun i => 9*weight i) atTop (𝓝 0) := by
    simpa using weight_summable.tendsto_atTop_zero.const_mul 9
  obtain ⟨N,t⟩ := eventually_atTop.mp (z.eventually (gt_mem_nhds pos))
  have ev : ∀ᶠ j in cofinite, j ∉ exceptional p N := by
    rw [eventually_cofinite]
    simp
  filter_upwards [ev] with j outside s g
  rcases j with ⟨⟨d,i⟩,key⟩
  change Same w (d,i) key s at g
  change ‖ledger v s‖ < ε
  rw [g.signal]
  rcases key with _|⟨k,r⟩
  · cases e : w (d,i) with
    | false =>
      rw [g.off_initial e,map_zero,norm_zero]
      exact pos
    | true =>
      have hi : N ≤ d := by
        by_contra! low
        exact outside (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨d,Finset.mem_range.mpr low,by rw [h d i e]⟩))
      have a := dep_norm b (d,i) (value (visits s (d,i)))
      exact a.trans_lt ((mul_le_of_le_one_right
        (mul_nonneg (by norm_num) (weight_pos d).le) g.initial_bound).trans_lt (t d hi))
  rcases lt_or_ge k (d+i) with l|l
  · rw [g.before l,map_zero,norm_zero]
    exact pos
  have hi := le_of_not_gt fun u => outside (exceptional_group p r l u)
  have a := dep_norm b (d,i) (value (visits s (d,i)))
  have wlt : 9*weight d ≤ (9:ℝ) := by linarith [weight_max d]
  exact a.trans_lt ((mul_le_mul wlt g.small (norm_nonneg _) (by norm_num)).trans_lt (t k hi))

def noneOn : Switch := fun _ => false
def oneOn (p : Baire) : Switch := fun q => decide (q.2 = p q.1)

theorem sparse_none : Sparse noneOn :=
  ⟨fun _ => 0,fun _ _ h => (Bool.false_ne_true h).elim⟩

theorem sparse_one (p : Baire) : Sparse (oneOn p) :=
  ⟨p,fun _ _ h => of_decide_eq_true h⟩

end
end YesMetaZFC.HilbertRange
