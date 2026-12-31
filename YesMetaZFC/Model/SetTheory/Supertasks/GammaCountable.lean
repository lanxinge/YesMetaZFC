import YesMetaZFC.Model.SetTheory.Supertasks.GammaBatch

/-! # 一个见证同时覆盖任意给定的可数族

族本身在目标表之前固定。选定其中一员后，有无穷多排 t，
各有无穷多列 j，使前 2^t 个目标全在各自格内逐位反相。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma
open Urn Masks Classical
universe u

def len_l (n : Nat) := 2^(n/2)
noncomputable def group_l (Y : Mask) (n : Nat) :=
  pack_l (2^(len_l n)) (fun i => word_l (Y i) (len_l n)) (len_l n)

theoremₛ group_lt_l (Y : Mask) (n : Nat) : group_l Y n < alphabet_l n := by
  apply Nat.lt_of_lt_of_le (pack_lt_l (m := 2^(len_l n))
    (f := fun i => word_l (Y i) (len_l n)) (fun _ => code_lt_l _ _ _) (len_l n))
  rw [← Nat.pow_mul,len_l,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))

theoremₛ group_eq_l {Y Z : Mask} {n i x} (e : group_l Y n = group_l Z n)
    (l : i < len_l n) (v : x < len_l n) : Y i x ↔ Z i x := by
  have h := packed_eq_l (m := 2^len_l n) (f := fun i => word_l (Y i) (len_l n))
    (g := fun i => word_l (Z i) (len_l n)) (fun _ => code_lt_l _ _ _)
    (fun _ => code_lt_l _ _ _) e i l
  exact unpack_l h x v

defₛ joint_l (f g : Plan) (x : Nat) : Prop :=
  ∃ t j m, ∃ Y : Mask, m < 2^t ∧ Inside_l (cell_l t j m) x ∧
    f (address_l 6 g t j) = group_l Y (address_l 6 g t j) ∧ ¬ Y m x

defₛ Batch_l (X : Bits) (Y : Mask) :=
  Often_l fun t => Often_l fun j => ∀ m, m < 2^t →
    ∀ x, Inside_l (cell_l t j m) x → ¬ (X x ↔ Y m x)

theoremₛ Copies_l.joint_l {f g : Plan} {Y : Mask} (v : Copies_l 6 (group_l Y) f g) :
    Batch_l (joint_l f g) Y := by
  intro b
  obtain ⟨t,l,h⟩ := v b
  refine ⟨t,l,fun a => ?_⟩
  obtain ⟨j,p,q⟩ := h (a+1)
  refine ⟨j,by omega,fun m u x near same => ?_⟩
  have fit := cell_fits_l (d := 2) (j := j) (by decide) g (by omega) u
  have small := Nat.lt_trans (cell_large_l t j m).2 (stop_large_l _)
  have neg : ¬ Y m x := by
    intro c
    obtain ⟨s,i,w,Z,sw,hz,e,no⟩ := same.mpr c
    obtain ⟨rfl,rfl,rfl⟩ := cell_unique_l u sw (near.unique_l hz)
    exact no ((group_eq_l (q.symm.trans e) (Nat.lt_of_lt_of_le small fit)
      (Nat.lt_of_lt_of_le near.2 fit)).mp c)
  exact neg (same.mp ⟨t,j,m,Y,u,near,q,neg⟩)

theoremₛ Batch_l.zero_l {X : Bits} {Y : Mask} (batch : Batch_l X Y) (m : Nat) :
    Zero_l X (Y m) := by
  intro p b
  obtain ⟨t,l,r⟩ := batch (p+m)
  obtain ⟨j,u,a⟩ := r b
  have v := Nat.lt_two_pow_self (n := t)
  have w := Nat.lt_two_pow_self (n := t+1)
  have z := a m (by omega)
  have high := Nat.lt_trans (cell_large_l t j m).1 (stop_large_l _)
  refine ⟨stop_l (cell_l t j m),by omega,Nat.le_trans
    (Nat.mul_le_mul (show p ≤ 2^(t+1) by omega)
      (short_l (P := fun x => X x ↔ Y m x) (fun x s g => z x ⟨s,g⟩))) ?_⟩
  exact Nat.le_of_eq (stop_ratio_l _ _).symm

defₛ CoversLists_l {I : Type u} (X : I → Bits) : Prop :=
  ∀ Y : Mask, ∃ i, ∀ m, Zero_l (X i) (Y m)

theoremₛ HitsAll_l.joint_l {I : Type u} {F : I → Plan}
    (h : HitsAll_l F alphabet_l) :
    ∀ Y : Mask, ∃ i j, Batch_l (joint_l (F i) (F j)) Y := by
  intro Y
  obtain ⟨i,j,u⟩ := h.copies_l 6 (group_l Y) (group_lt_l _)
  exact ⟨i,j,u.joint_l⟩

/-- 对偶端点即使要求每张可数清单共用一个见证，最小势也不变。 -/
theoremₛ list_endpoint_l {I : Type u} {a b : Nat} (below : 2*a < b)
    (q : I → I × I) (pair : Function.Surjective q)
    (r : I → I × Nat) (seq : Function.Surjective r) :
    (∃ X : I → Bits, CoversLists_l X) ↔ (∃ X : I → Bits, CoversLower_l a b X) := by
  constructor
  · rintro ⟨X,h⟩
    refine ⟨X,fun Y => ?_⟩
    obtain ⟨i,v⟩ := h (fun _ => Y)
    exact ⟨i,(v 0).lower_l _ _⟩
  · intro h
    obtain ⟨F,u⟩ := (cover_iff_hit_l below q pair r seq).mp h
    refine ⟨fun i => joint_l (F (q i).1) (F (q i).2),fun Y => ?_⟩
    obtain ⟨i,j,p⟩ := u.joint_l Y
    obtain ⟨k,e⟩ := pair (i,j)
    exact ⟨k,by simpa only [e] using p.zero_l⟩

end YesMetaZFC.SetTheory.Supertasks.Gamma
