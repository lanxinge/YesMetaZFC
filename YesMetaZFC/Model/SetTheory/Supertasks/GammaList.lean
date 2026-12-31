import YesMetaZFC.Model.SetTheory.Supertasks.GammaCube

/-! # 稀少关系的有限候选表

若对每个输入，至多 1/(2 M²) 的词和它相关，就能指定 M 个词，
使每个输入的相关下标数小于 L，其中 M^L > 2^(n+1)。
证明依次选词，控制以 M 为底、以候选数为指数的势函数。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma.Cube
open Urn Masks Classical

noncomputable def ind_l (P : Prop) : Nat := if P then 1 else 0

defₛ Rare_l (R : Bits → Bits → Prop) (n M : Nat) : Prop :=
  ∀ X, 2*M*M * cube_l n (fun Y => ind_l (R X Y)) ≤ 2^n

defₛ Local_l (R : Bits → Bits → Prop) (n : Nat) : Prop :=
  ∀ X X', (∀ i, i < n → (X i ↔ X' i)) → ∀ Y, (R X Y ↔ R X' Y)

variable {R : Bits → Bits → Prop} {n M k : Nat}

theoremₛ Rare_l.pick_l (h : Rare_l R n M) (W : Bits → Nat) :
    ∃ Y, 2*M*M * cube_l n (fun X => W X * ind_l (R X Y)) ≤ cube_l n W := by
  apply average_l (F := fun Y => 2*M*M * cube_l n (fun X => W X * ind_l (R X Y)))
  rw [scale_l,swap_l n n (fun Y X => W X * ind_l (R X Y)),← scale_l,← scale_l]
  refine mono_l (fun X => ?_) _
  rw [scale_l]
  exact Nat.le_trans (Nat.le_of_eq
    (show _ = W X * (2*M*M * cube_l n (fun Y => ind_l (R X Y))) by
      rw [← Nat.mul_assoc,Nat.mul_comm (2*M*M) (W X),Nat.mul_assoc]))
      (Nat.le_trans (Nat.mul_le_mul_left _ (h X)) (Nat.le_of_eq (Nat.mul_comm _ _)))

noncomputable def weight_l (R : Bits → Bits → Prop) (M k : Nat) (C : Mask) (X : Bits) :=
  M ^ tally_l (fun j => R X (C j)) k

def replace_l (C : Mask) (k : Nat) (Y : Bits) : Mask := fun j => if j = k then Y else C j

theoremₛ weight_next_l (R : Bits → Bits → Prop) (M k : Nat) (C : Mask) (X Y : Bits) :
    weight_l R M (k+1) (replace_l C k Y) X ≤
      weight_l R M k C X + M * (weight_l R M k C X * ind_l (R X Y)) := by
  have keep j (l : j < k) : replace_l C k Y j = C j :=
    ite_eq_right (Nat.ne_of_lt l)
  have eq : tally_l (fun j => R X (replace_l C k Y j)) k =
      tally_l (fun j => R X (C j)) k := Nat.le_antisymm
    (tally_mono_l (fun j l e => by rwa [keep j l] at e))
    (tally_mono_l (fun j l e => by rwa [keep j l]))
  unfold weight_l
  rw [tally_l,eq,show replace_l C k Y k = Y by simp [replace_l]]
  by_cases t : R X Y
  · simp only [ind_l,t,ite_true,Nat.pow_succ,Nat.mul_one]
    rw [Nat.mul_comm _ M]
    exact Nat.le_add_left _ _
  · simp [ind_l,t]

theoremₛ Rare_l.extend_l (h : Rare_l R n M) (k : Nat) (C : Mask) :
    ∃ D, (2*M-(k+1)) * cube_l n (weight_l R M (k+1) D) ≤
      (2*M-k) * cube_l n (weight_l R M k C) := by
  let W := weight_l R M k C
  obtain ⟨Y,yes⟩ := h.pick_l W
  let s := cube_l n W
  let v := cube_l n (fun X => W X * ind_l (R X Y))
  change 2*M*M * v ≤ s at yes
  refine ⟨replace_l C k Y,?_⟩
  have b := mono_l (fun X => weight_next_l R M k C X Y) n
  rw [add_l,scale_l] at b
  refine Nat.le_trans (Nat.mul_le_mul_left _ b) ?_
  change (2*M-(k+1)) * (s+M*v) ≤ (2*M-k)*s
  rw [Nat.mul_add]
  have e := Nat.mul_le_mul_right (M*v) (Nat.sub_le (2*M) (k+1))
  rw [← Nat.mul_assoc (2*M) M v] at e
  by_cases u : k < 2*M
  · rw [show 2*M-k = (2*M-(k+1))+1 by omega,Nat.succ_mul _ s]
    exact Nat.add_le_add_left (Nat.le_trans e yes) _
  · simp [Nat.sub_eq_zero_of_le (show 2*M ≤ k+1 by omega)]

theoremₛ Rare_l.table_l (h : Rare_l R n M) (loc : Local_l R n) (pos : 0 < M)
    {L : Nat} (large : 2*2^n < M^L) :
    ∃ C : Mask, ∀ X, tally_l (fun j => R X (C j)) M < L := by
  have make k : ∃ C, (2*M-k)*cube_l n (weight_l R M k C) ≤ 2*M*2^n := by
    induction k with
    | zero =>
      refine ⟨fun _ _ => False,?_⟩
      unfold weight_l
      simp [tally_l,const_l]
    | succ k ih =>
      obtain ⟨C,b⟩ := ih
      obtain ⟨D,d⟩ := h.extend_l k C
      exact ⟨D,Nat.le_trans d b⟩
  obtain ⟨C,v⟩ := make M
  rw [show 2*M-M=M by omega,Nat.mul_comm 2 M,Nat.mul_assoc] at v
  refine ⟨C,fun X => Nat.lt_of_not_ge fun wrong => ?_⟩
  have bound : weight_l R M M C X ≤ cube_l n (weight_l R M M C) := by
    apply term_l
    intro Y eq
    have matchAll : (fun j => R X (C j)) = (fun j => R Y (C j)) :=
      funext fun j => propext (loc X Y eq (C j))
    unfold weight_l
    rw [matchAll]
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right pos wrong)
    (Nat.le_trans bound (Nat.le_of_mul_le_mul_left v pos))) large

end YesMetaZFC.SetTheory.Supertasks.Gamma.Cube
