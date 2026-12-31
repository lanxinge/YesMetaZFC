import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalWeights

/-! # 相邻权重可比时，交错级数的两侧阈值一致

把最大前缀计数的跳点依正负分组。不合所需符号的一组全部向右移一步，
保留资格不变，质量至多损失一半。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Arrival
open Urn Masks Classical Lean.Grind
universe u
variable {M : Type u} [IntModule M] [LE M] [LT M] [Std.LawfulOrderLT M]
  [Std.IsLinearOrder M] [OrderedAdd M]

variable {w a : Nat → M} {b A : Plan} {S : M}

theoremₛ split_sign_l (dec : Decreases_l w) (comparable : Comparable_l w)
    {D : Bits} (sign : Bits) (here : ∀ i, sign i → a i = w i)
    (there : ∀ i, ¬ sign i → a (i+1) = w (i+1))
    (allowed : Reserve_l b D) (large : Unlimited_l w D) : Available_l b a := by
  let P i := D i ∧ sign i
  let Q i := D i ∧ ¬ sign i
  have good : Positive_l a P := fun i e => (here i e.2).symm ▸ dec.nonneg_l i
  have next : Positive_l a (Right_l Q) := by
    intro i v
    have d := there (i-1) v.2.2
    rw [Nat.sub_add_cancel v.1] at d
    rw [d]
    exact dec.nonneg_l _
  by_cases h : Unlimited_l a P
  · exact ⟨P,allowed.sub_l (fun _ u => u.1),good,h⟩
  obtain ⟨t,bd⟩ := bound_of_not_l h
  refine ⟨_,(allowed.sub_l (E := Q) (fun _ u => u.1)).right_l,next,fun c => ?_⟩
  obtain ⟨n,l⟩ := large (t+(c+c))
  have upper : mass_l w D n ≤ mass_l a P n +
      (mass_l a (Right_l Q) (n+1)+mass_l a (Right_l Q) (n+1)) := by
    rw [right_sum_l]
    unfold mass_l
    rw [← total_add_l,← total_add_l]
    apply total_le_l
    intro i _
    by_cases d : D i
    · by_cases e : sign i
      · simp [P,Q,d,e,here i e]; grind
      · simp [P,Q,d,e,there i e]
        have v := comparable i
        grind
    · simp [P,Q,d]; grind
  have s := bd n
  exact ⟨n+1,by grind⟩

theoremₛ weight_of_available_l (e : Best_l b A) (front : Front_l b) (dec : Decreases_l w)
    (le : ∀ i, a i ≤ w i) (h : Available_l b a) :
    Unlimited_l w (Jumps_l A) := by
  obtain ⟨D,p,_,big⟩ := h
  intro c
  obtain ⟨n,u⟩ := big c
  have v : mass_l a D n ≤ mass_l w D n := by
    apply total_le_l
    intro i _
    split
    · exact le _
    exact Std.le_refl _
  exact ⟨n,Std.lt_of_lt_of_le u (Std.le_trans v (e.maximal_l front dec p _))⟩

theoremₛ weight_iff_l (e : Best_l b A) (front : Front_l b) (dec : Decreases_l w)
    (comp : Comparable_l w) :
    (Available_l b (alternating_l w) ↔ Unlimited_l w (Jumps_l A)) ∧
    (Available_l b (fun i => - alternating_l w i) ↔ Unlimited_l w (Jumps_l A)) := by
  constructor
  · constructor
    · exact weight_of_available_l e front dec (fun i => by
        have := dec.nonneg_l i
        unfold alternating_l
        split <;> grind)
    · exact split_sign_l dec comp (fun i => i%2=0)
        (fun _ x => ite_eq_left x)
        (fun i v => ite_eq_left (by omega : (i+1)%2 = 0)) (e.reserve_l front)
  · constructor
    · exact weight_of_available_l e front dec (fun i => by
        have := dec.nonneg_l i
        unfold alternating_l
        split <;> grind)
    · refine split_sign_l dec comp (fun i => i%2 ≠ 0) ?_ ?_ (e.reserve_l front)
      · intro i l
        rw [alternating_l,ite_eq_right l]
        grind
      · intro i l
        rw [alternating_l,ite_eq_right (by omega : (i+1)%2 ≠ 0)]
        grind

theoremₛ alternating_iff_l (e : Best_l b A) (front : Front_l b)
    (shrink : Shrink_l M) (arch : Arch_l M) (dec : Decreases_l w) (comp : Comparable_l w)
    (conv : Limit_l (total_l (alternating_l w)) S) (T : M) :
    Attains_l b (alternating_l w) T ↔ T = S ∨ Unlimited_l w (Jumps_l A) := by
  have h := weight_iff_l e front dec comp
  rw [classification_l front shrink arch conv,h.1,h.2]
  grind

end YesMetaZFC.SetTheory.Supertasks.Arrival
