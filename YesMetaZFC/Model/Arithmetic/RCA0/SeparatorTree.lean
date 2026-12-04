import YesMetaZFC.Model.Arithmetic.RCA0.ScottCoding

/-! # Scott 路径给出相对可枚举分离

一个长 n 的词只检查前 n 个坐标及前 n 个证书。两侧可枚举集不交，
所以逐位兑现已经出现的正证书就给出每个有限高度的节点。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic.Arithmetic.Recursive.Oracle Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive
open PA.Scott
set_option autoImplicit false

/-- 同一 oracle 可枚举的任意两个不交谓词，在实数族中有一个分离集。 -/
def Separates_d (F : (Nat → Bool) → Prop) : Prop :=
  ∀ X, F X → ∀ P Q : Nat → Prop, Ce_d X P → Ce_d X Q → (∀ n, P n → ¬Q n) →
    ∃ D, F D ∧ (∀ n, P n → D n = true) ∧ (∀ n, Q n → D n = false)

namespace SeparatorTree

private def good_d (p q : Nat → Nat) (z : Nat) : Prop :=
  ∀ i < fst_l z, ∀ t < fst_l z,
    (p (pair_l i t) = 1 → entry_l (snd_l z) i = 1) ∧
    (q (pair_l i t) = 1 → entry_l (snd_l z) i = 0)

private theorem good_test_m {X : Nat → Bool} {p q : Nat → Nat} (hp : Prim X p) (hq : Prim X q) :
    Test_d X (good_d p q) := by
  let a (z : Nat) := pair_l (snd_l (fst_l z)) (snd_l z)
  let bit (z : Nat) := entry_l (snd_l (fst_l (fst_l z))) (snd_l (fst_l z))
  have ha : primitive_l a := .pair (primitive_l.snd_m .left) .right
  have hb : primitive_l bit := primitive_l.entry_m (primitive_l.snd_m (primitive_l.fst_m .left)) (primitive_l.snd_m .left)
  have p₁ : Test_d X (fun z => p (a z) = 1) := ⟨_, hp.comp (.pure ha), fun _ => Iff.rfl⟩
  have q₁ : Test_d X (fun z => q (a z) = 1) := ⟨_, hq.comp (.pure ha), fun _ => Iff.rfl⟩
  have line := (p₁.imp_m (Test_d.eq_m hb (primitive_l.const_m 1))).and_m (q₁.imp_m (Test_d.eq_m hb .zero))
  apply ((line.all_m (primitive_l.fst_m .left)).all_m primitive_l.left).congr_m
  intro z
  simp only [good_d, a, bit, fst_pair_l, snd_pair_l]

private theorem good_path_m (p q : Nat → Nat) (f : Nat → Bool) (n : Nat) :
    good_d p q (bits_code_l (path_l f n)) ↔ ∀ i < n, ∀ t < n,
      (p (pair_l i t) = 1 → f i = true) ∧ (q (pair_l i t) = 1 → f i = false) := by
  simp only [good_d, bits_code_l, fst_pair_l, snd_pair_l, path_length]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have hl : i < (path_l f n).length := by simpa using hi
  rw [entry_pack_l _ hi, List.getElem?_eq_getElem hl, Option.getD_some, path_bit]
  cases f i <;> simp

theorem separates_m {F : (Nat → Bool) → Prop} (hS : Scott_d F) : Separates_d F := by
  intro X hx P Q hP hQ disj
  obtain ⟨p, hp, ep⟩ := hP
  obtain ⟨q, hq, eq⟩ := hQ
  obtain ⟨T, ht, eT⟩ := (good_test_m hp hq).real_m hS.toIdeal_d hx
  have word (f : Nat → Bool) (n : Nat) := (eT (bits_code_l (path_l f n))).symm.trans (good_path_m p q f n)
  obtain ⟨D, hD, path⟩ := hS.path_m T ht (by
    intro l h k
    by_cases hk : k ≤ l.length
    · obtain ⟨f, ef⟩ := ScottCoding.list_path_m l
      have full := (word f l.length).mp (ef ▸ h)
      rw [congrArg (List.take k) ef, path_take f hk]
      exact (word _ _).mpr (fun i hi t ht => full i (Nat.lt_of_lt_of_le hi hk) t (Nat.lt_of_lt_of_le ht hk))
    · rwa [List.take_of_length_le (by omega)]) (by
    intro n
    let f (i : Nat) := (List.range n).any (fun t => decide (p (pair_l i t) = 1))
    have seen (i : Nat) : f i = true ↔ ∃ t < n, p (pair_l i t) = 1 := by simp [f]
    refine ⟨path_l f n, path_length _ _, (word _ _).mpr (fun i _ t ht => ⟨fun h => (seen i).mpr ⟨t, ht, h⟩, ?_⟩)⟩
    intro h
    cases e : f i with
    | false => rfl
    | true =>
      obtain ⟨s, _, hs⟩ := (seen i).mp e
      exact (disj i ((ep i).mpr ⟨s, hs⟩) ((eq i).mpr ⟨t, h⟩)).elim)
  have all (i t : Nat) := (word D (max (i+1) (t+1))).mp (path _) i (Nat.le_max_left _ _) t (Nat.le_max_right _ _)
  refine ⟨D, hD, fun i h => ?_, fun i h => ?_⟩
  · obtain ⟨t, ht⟩ := (ep i).mp h; exact (all i t).1 ht
  · obtain ⟨t, ht⟩ := (eq i).mp h; exact (all i t).2 ht

end SeparatorTree
end YesMetaZFC.Model.Arithmetic.RCA0
