import YesMetaZFC.Model.SetTheory.Supertasks.GammaQuota
import YesMetaZFC.Model.SetTheory.Supertasks.PlanComplexity

/-! # 同一最小势上严格分开的所有有限重数及可数重数

参照列用二进制位产生。它们彼此的相同位比例趋于 1/2。
每个被覆盖的目标至多妨碍一个参照方向，有限个目标只排除有限个方向。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma
open Urn Masks Energy Classical
universe u

theoremₛ distance_l (i j : Nat) (X : Bits) (n : Nat) :
    (n : Int) ≤ dot_l n (sign_l i) (sign_l j) +
      2*((agree_l X (positive_l i) n : Int) + (agree_l X (positive_l j) n : Int)) := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    unfold dot_l agree_l at *
    rw [sum_l,tally_l,tally_l]
    by_cases a : X n <;> rcases sign_value_l i n with b|b <;>
      rcases sign_value_l j n with c|c <;>
      simp [a,positive_l,b,c] at ih ⊢ <;> omega

theoremₛ separate_l {i j : Nat} (ne : i ≠ j) (X : Bits) :
    ¬ Together_l X (positive_l i) (positive_l j) := by
  intro h
  obtain ⟨n,l,v⟩ := h 4 (2*2^(i+j))
  have t := distance_l i j X n
  have a := (correlation_l (k := i+j) (by omega) (by omega) ne n).2
  omega

/-- 参照方向至多留下一个例外。 -/
theoremₛ Zero_l.almost_all_l {X Y : Bits} (h : Zero_l X Y) :
    ∃ i, ∀ j, j ≠ i → ∃ a, ∀ d, a ≤ d → Zero_l (enforce_l X (positive_l j) d) Y := by
  by_cases yes : ∃ i, Together_l X Y (positive_l i)
  · obtain ⟨i,a⟩ := yes
    exact ⟨i,fun _ ne => a.safe_l (separate_l (Ne.symm ne) _)⟩
  · exact ⟨0,fun j _ => h.twice_l.safe_l (fun b => yes ⟨j,b⟩)⟩

private theorem missing_l (f : Plan) (n : Nat) :
    ∃ j, j ≤ n ∧ ∀ i, i < n → j ≠ f i := by
  have le k : tally_l (Gone_l f k) (n+1) ≤ k := by
    induction k with
    | zero =>
      have e : Gone_l f 0 = fun _ => False := funext fun _ => propext
        ⟨fun ⟨_,v,_⟩ => Nat.not_lt_zero _ v,fun t => t.elim⟩
      rw [e,tally_empty_l]; exact Nat.le_refl _
    | succ k ih =>
      have u := tally_cover_l (P := Gone_l f (k+1)) (Q := Gone_l f k)
        (R := fun j => j = f k) (fun j => (gone_succ_l f k j).mp) (n+1)
      have v := sum_single_l (f k) (n+1)
      rw [sum_bit_l] at v
      omega
  have big := tally_compl_l (Gone_l f n) (n+1)
  have upper := le n
  obtain ⟨j,l,no,_⟩ := rank_l (fun i => ¬ Gone_l f n i) (n := n+1) (k := 0) (by omega)
  exact ⟨j,by omega,fun i s e => no ⟨i,s,e.symm⟩⟩

defₛ BatchSize_l {I : Type u} (F : I → Bits) (m : Nat) : Prop :=
  ∀ Y : Mask, ∃ i, ∀ j, j < m → Zero_l (F i) (Y j)

theoremₛ spare_l {X : Bits} {Y : Mask} (h : ∀ i, Zero_l X (Y i)) (m : Nat) :
    ∃ j d, j ≤ m ∧ ∀ i, i < m → Zero_l (enforce_l X (positive_l j) (d+1)) (Y i) := by
  obtain ⟨f,g⟩ := Classical.axiomOfChoice fun i => (h i).almost_all_l
  obtain ⟨j,l,v⟩ := missing_l f m
  have choice i : ∃ a, ∀ d, a ≤ d → i < m → Zero_l (enforce_l X (positive_l j) d) (Y i) := by
    by_cases e : i < m
    · obtain ⟨a,p⟩ := g i j (v i e)
      exact ⟨a,fun d r _ => p d r⟩
    · exact ⟨0,fun _ _ x => (e x).elim⟩
  obtain ⟨a,p⟩ := Classical.axiomOfChoice choice
  obtain ⟨d,s⟩ := finite_bound_l a m
  exact ⟨j,d,l,fun i u => p i (d+1) (Nat.le_succ_of_le (Nat.le_of_lt (s i u))) u⟩

variable {I : Type u} {F : I → Bits}

/-- 对任何 m，在相同无限基数上造出覆盖任意 m 个目标却漏掉指定
m+1 个目标的族。 -/
theoremₛ CoversLists_l.finite_gap_l (h : CoversLists_l F) (m : Nat) :
    ∃ B : I × Nat × Nat → Bits, BatchSize_l B m ∧ ¬ BatchSize_l B (m+1) := by
  let B (x : I × Nat × Nat) := enforce_l (F x.1) (positive_l (min x.2.1 m)) (x.2.2+1)
  refine ⟨B,fun Y => ?_,fun plus => ?_⟩
  · obtain ⟨i,v⟩ := h Y
    obtain ⟨j,d,l,g⟩ := spare_l v m
    exact ⟨(i,j,d),by simpa only [B,Nat.min_eq_left l] using g⟩
  · obtain ⟨⟨i,j,d⟩,v⟩ := plus positive_l
    exact enforced_l (F i) (positive_l (min j m)) (Nat.zero_lt_succ d)
      (v (min j m) (Nat.lt_succ_of_le (Nat.min_le_right _ _)))

/-- 单独一个族能通过任意有限清单，却不能通过一张可数清单。 -/
theoremₛ CoversLists_l.omega_gap_l (h : CoversLists_l F) :
    ∃ B : I × Nat × Nat → Bits, (∀ m, BatchSize_l B m) ∧ ¬ CoversLists_l B := by
  let B (x : I × Nat × Nat) := enforce_l (F x.1) (positive_l x.2.1) (x.2.2+1)
  refine ⟨B,fun m Y => ?_,fun full => ?_⟩
  · obtain ⟨i,v⟩ := h Y
    obtain ⟨j,d,_,g⟩ := spare_l v m
    exact ⟨(i,j,d),g⟩
  · obtain ⟨⟨i,j,d⟩,v⟩ := full positive_l
    exact enforced_l (F i) (positive_l j) (Nat.zero_lt_succ d) (v j)

end YesMetaZFC.SetTheory.Supertasks.Gamma
