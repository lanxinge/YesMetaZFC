import YesMetaZFC.Model.SetTheory.Supertasks.GammaPairs

/-! # 在指定参照列方向上补足一致位

对给定见证 X 和目标 Y，如果 X 同时在某个子列上逼近 Y 与 T 的补，
而它无法在同一子列上逼近 T 与参照列 R 的补，
那么把 X 与 R 的一致位提高到一个足够小的正比例仍能覆盖 Y。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma
open Urn Masks Classical

defₛ Together_l (X Y T : Bits) : Prop :=
  ∀ p : Nat, Often_l (fun n => p*(agree_l X Y n + agree_l X T n) ≤ n)

defₛ matches_l (X R : Bits) : Bits := fun i => X i ↔ R i

defₛ enforce_l (X R : Bits) (p : Nat) : Bits := matches_l (fill_l (matches_l X R) p) R

theoremₛ quota_l (X R : Bits) (p n : Nat) :
    agree_l (enforce_l X R p) R n = filled_l (matches_l X R) p n := by
  unfold agree_l
  have eq : (fun i => enforce_l X R p i ↔ R i) = fill_l (matches_l X R) p := by
    funext i
    unfold enforce_l
    change ((fill_l _ _ i ↔ R i) ↔ R i) = _
    by_cases r : R i <;> simp [r]
  rw [eq,filled_count_l]

theoremₛ enforced_l (X R : Bits) {p : Nat} (pos : 0 < p) :
    ¬ Zero_l (enforce_l X R p) R := by
  intro lo
  obtain ⟨n,l,d⟩ := lo (2*p) 1
  change 2*p*agree_l (enforce_l X R p) R n ≤ n at d
  rw [quota_l,Nat.mul_assoc] at d
  have h := filled_bound_l (matches_l X R) pos n
  omega

theoremₛ enforced_add_l (X Y R : Bits) (p n : Nat) :
    agree_l (enforce_l X R p) Y n ≤
      agree_l X Y n + filled_l (matches_l X R) p n := by
  rw [← quota_l]
  apply tally_cover_l
  intro i e
  by_cases x : X i <;> by_cases r : R i <;> by_cases y : Y i <;>
    simp [enforce_l,matches_l,fill_l,x,r,y] at e ⊢ <;> assumption

theoremₛ included_l (X R : Bits) (p n : Nat) :
    agree_l X R n ≤ filled_l (matches_l X R) p n := by
  rw [← filled_count_l]
  exact tally_mono_l (fun _ _ v => Or.inl v)

private theorem low_l {X T R : Bits} {n p d : Nat} (pp : 0 < p) (large : 2*p ≤ d)
    (h : n ≤ p*(agree_l X T n + agree_l X R n))
    (l : d*filled_l (matches_l X R) d n ≤ n) :
    filled_l (matches_l X R) d n ≤ agree_l X T n := by
  have le := Nat.le_trans (Nat.mul_le_mul_right _ large) (Nat.le_trans l h)
  rw [Nat.mul_comm 2 p,Nat.mul_assoc] at le
  have a := Nat.le_of_mul_le_mul_left le pp
  have v := included_l X R d n
  omega

private theorem unchanged_l {X R : Bits} {n d : Nat}
    (h : ¬ d*filled_l (matches_l X R) d n ≤ n) :
    enforce_l X R d n ↔ X n := by
  unfold enforce_l
  change ((matches_l X R n ∨ d*filled_l (matches_l X R) d n ≤ n) ↔ R n) ↔ X n
  rw [or_iff_left h]
  by_cases r : R n <;> simp [matches_l,r]

theoremₛ quota_cost_l {X T R : Bits} {b p d : Nat} (pp : 0 < p) (large : 2*p ≤ d)
    (bound : ∀ n, b ≤ n → n ≤ p*(agree_l X T n + agree_l X R n)) (Y : Bits) (n : Nat) :
    agree_l (enforce_l X R d) Y n ≤ agree_l X Y n + agree_l X T n + b+1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases early : n < b
    · have a := tally_compl_l (fun i => enforce_l X R d i ↔ Y i) (n+1)
      unfold agree_l
      omega
    by_cases u : d*filled_l (matches_l X R) d n ≤ n
    · have v := low_l pp large (bound n (by omega)) u
      have h := enforced_add_l X Y R d n
      unfold agree_l at *
      simp only [tally_l]
      split <;> split <;> split <;> omega
    · unfold agree_l at *
      simp only [tally_l,unchanged_l u]
      split <;> split <;> omega

theoremₛ Together_l.safe_l {X Y T R : Bits} (glue : Together_l X Y T)
    (sep : ¬ Together_l X T R) :
    ∃ a, ∀ d, a ≤ d → Zero_l (enforce_l X R d) Y := by
  have u : ∃ p : Nat, ¬ Often_l (fun n => p*(agree_l X T n + agree_l X R n) ≤ n) :=
    Classical.byContradiction fun no => sep fun p => Classical.byContradiction fun bad =>
      no ⟨p,bad⟩
  obtain ⟨p,h⟩ := u
  obtain ⟨b,late⟩ := not_often_l h
  have pos : 0 < p := Nat.zero_lt_of_ne_zero fun e => late b (Nat.le_refl _)
    (by rw [e,Nat.zero_mul]; exact Nat.zero_le _)
  refine ⟨2*p,fun d l m k => ?_⟩
  obtain ⟨n,q,v⟩ := glue (2*m) (k+2*(m*(b+1)))
  have c := quota_cost_l pos l (fun n (r : b ≤ n) => Nat.le_of_not_ge (late _ r)) Y n
  refine ⟨n,by omega,Nat.le_trans (Nat.mul_le_mul_left m c) ?_⟩
  rw [Nat.add_assoc (agree_l X Y n + agree_l X T n),Nat.mul_add]
  rw [Nat.mul_assoc] at v
  omega

theoremₛ Zero_l.twice_l {X Y : Bits} (h : Zero_l X Y) : Together_l X Y Y := by
  intro p b
  obtain ⟨n,l,v⟩ := h (2*p) b
  refine ⟨n,l,?_⟩
  change 2*p*agree_l X Y n ≤ n at v
  rw [Nat.mul_assoc] at v
  rw [Nat.mul_add]
  omega

end YesMetaZFC.SetTheory.Supertasks.Gamma
