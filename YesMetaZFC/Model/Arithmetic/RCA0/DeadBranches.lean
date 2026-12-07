import YesMetaZFC.Model.Arithmetic.RCA0.ScottCoding
import YesMetaZFC.Tactic.ObtainDep

section _merged_0_SeparatorTree
/-! # Scott 路径给出相对可枚举分离

一个长 n 的词只检查前 n 个坐标及前 n 个证书。两侧可枚举集不交，
所以逐位兑现已经出现的正证书就给出每个有限高度的节点。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic.Arithmetic.Recursive.Oracle Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive
open PA.Scott
set_option autoImplicit false

/-- 同一 oracle 可枚举的任意两个不交谓词，在实数族中有一个分离集。 -/
noncomputable def Separates_d (F : (Nat → Bool) → Prop) : Prop :=
  ∀ X, F X → ∀ P Q : Nat → Prop, Ce_d X P → Ce_d X Q → (∀ n, P n → ¬Q n) →
    ∃ D, F D ∧ (∀ n, P n → D n = true) ∧ (∀ n, Q n → D n = false)

namespace SeparatorTree

private noncomputable def good_d (p q : Nat → Nat) (z : Nat) : Prop :=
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
  obtain_dep ⟨p, hp, ep⟩ := hP
  obtain_dep ⟨q, hq, eq⟩ := hQ
  obtain_dep ⟨T, ht, eT⟩ := (good_test_m hp hq).real_m hS.toIdeal_d hx
  have word (f : Nat → Bool) (n : Nat) := (eT (bits_code_l (path_l f n))).symm.trans (good_path_m p q f n)
  obtain_dep ⟨D, hD, path⟩ := hS.path_m T ht (by
    intro l h k
    by_cases hk : k ≤ l.length
    · obtain_dep ⟨f, ef⟩ := ScottCoding.list_path_m l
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
      obtain_dep ⟨s, _, hs⟩ := (seen i).mp e
      exact (disj i ((ep i).mpr ⟨s, hs⟩) ((eq i).mpr ⟨t, h⟩)).elim)
  have all (i t : Nat) := (word D (max (i+1) (t+1))).mp (path _) i (Nat.le_max_left _ _) t (Nat.le_max_right _ _)
  refine ⟨D, hD, fun i h => ?_, fun i h => ?_⟩
  · obtain_dep ⟨t, ht⟩ := (ep i).mp h; exact (all i t).1 ht
  · obtain_dep ⟨t, ht⟩ := (eq i).mp h; exact (all i t).2 ht

end SeparatorTree
end YesMetaZFC.Model.Arithmetic.RCA0
end _merged_0_SeparatorTree

section _merged_1_DeadBranches
/-! # 有限子树高度的可枚举比较

以 a 为根、深度 k 的堆码恰为 a·2ᵏ+t，其中 t<2ᵏ。若一侧先出现空层，
另一侧在该层仍有节点，就要求选另一侧；两侧同时空时不要求选择。
前缀封闭保证相反的两种要求不能在不同时刻同时发生。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.DeadBranches
open Logic.Arithmetic.Recursive.Oracle Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive
open Logic.Arithmetic.BinaryWord
set_option autoImplicit false

noncomputable def level_d (T : Nat → Bool) (a k : Nat) : Prop := ∃ t < 2^k, T (a*2^k+t) = true

noncomputable def child_l (a : Nat) (b : Bool) : Nat := a+a+b.toNat

noncomputable def parent_d (T : Nat → Bool) : Prop := ∀ y, 1 < y → T y = true → T (y/2) = true

theorem level_step_m (T : Nat → Bool) (a k : Nat) : level_d T a (k+1) ↔
    level_d T (child_l a false) k ∨ level_d T (child_l a true) k := by
  let b := 2^k
  let l := (a+a)*b
  have start : a*2^(k+1) = l := by simp [l, b, Nat.pow_succ, Nat.mul_two, Nat.add_mul, Nat.mul_add]
  have right : (a+a+1)*b = l+b := by simp [l, Nat.add_mul]
  simp only [level_d, child_l, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
  rw [start, Nat.pow_succ]
  change (∃ t < b*2, T (l+t) = true) ↔ (∃ t < b, T (l+t) = true) ∨ ∃ t < b, T ((a+a+1)*b+t) = true
  rw [right]
  constructor
  · rintro ⟨t, ht, h⟩
    by_cases e : t < b
    · exact .inl ⟨t, e, h⟩
    · exact .inr ⟨t-b, by omega, by rwa [show l+b+(t-b)=l+t by omega]⟩
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact ⟨t, by omega, h⟩
    · exact ⟨b+t, by omega, by rwa [←Nat.add_assoc]⟩

private theorem level_pred_m {T : Nat → Bool} (tree : parent_d T) {a k : Nat} (ha : 0 < a)
    (h : level_d T a (k+1)) : level_d T a k := by
  obtain_dep ⟨t, ht, hy⟩ := h
  let b := 2^k
  have hb : 0 < b := Nat.two_pow_pos k
  have hm : 0 < a*b := Nat.mul_pos ha hb
  have e : a*2^(k+1) = a*b+a*b := by simp [b, Nat.pow_succ, Nat.mul_two, Nat.mul_add]
  rw [e] at hy
  have u := tree _ (by omega) hy
  rw [show (a*b+a*b+t)/2 = a*b+t/2 by omega] at u
  refine ⟨t/2, ?_, u⟩
  change t < b*2 at ht
  omega

theorem level_down_m {T : Nat → Bool} (tree : parent_d T) {a k n : Nat} (ha : 0<a) (le : k≤n) :
    level_d T a n → level_d T a k := by
  induction le with
  | refl => exact id
  | step _ ih => exact fun h => ih (level_pred_m tree ha h)

private theorem level_test_m (T : Nat → Bool) : Test_d T (fun z => level_d T (fst_l z) (snd_l z)) := by
  let adr (w : Nat) := fst_l (fst_l w) * 2^(snd_l (fst_l w)) + snd_l w
  have hadr : primitive_l adr := ((primitive_l.fst_m .left).mul_m (primitive_l.pow_two_m (primitive_l.snd_m .left))).add_m .right
  have read : Test_d T (fun w => T (adr w) = true) :=
    ⟨_, (Prim.bit (X := T)).comp (.pure hadr), fun w => by cases e : T (adr w) <;> simp [bit_l, e]⟩
  apply (read.ex_m (primitive_l.pow_two_m .right)).congr_m
  intro z
  simp only [level_d, adr, fst_pair_l, snd_pair_l]

noncomputable def prefer_d (T : Nat → Bool) (b : Bool) (a : Nat) : Prop :=
  ∃ k, 0<a ∧ ¬level_d T (child_l a (!b)) k ∧ level_d T (child_l a b) k

theorem prefer_ce_m (T : Nat → Bool) (b : Bool) : Ce_d T (prefer_d T b) := by
  have child (d : Bool) : Test_d T (fun z => level_d T (child_l (fst_l z) d) (snd_l z)) := by
    have f : primitive_l (fun z => child_l (fst_l z) d) :=
      (primitive_l.add_m .left .left).add_m (primitive_l.const_m d.toNat)
    apply ((level_test_m T).pre_m (.pure (.pair f .right))).congr_m
    intro z; simp only [fst_pair_l, snd_pair_l]
  have pos : Test_d T (fun z => 0 < fst_l z) := Test_d.lt_m .zero .left
  apply (pos.and_m ((child (!b)).not_m.and_m (child b))).ce_m.ex_m.congr_m
  intro a; simp only [prefer_d, fst_pair_l, snd_pair_l]

theorem prefer_disjoint_m {T : Nat → Bool} (tree : parent_d T) (a : Nat) :
    prefer_d T true a → ¬prefer_d T false a := by
  rintro ⟨m, ha, noL, yesR⟩ ⟨n, _, noR, yesL⟩
  have hl : 0 < child_l a false := by simp [child_l]; omega
  have hr : 0 < child_l a true := by simp [child_l]
  rcases Nat.le_total m n with h | h
  · exact noL (level_down_m tree hl h yesL)
  · exact noR (level_down_m tree hr h yesR)

end YesMetaZFC.Model.Arithmetic.RCA0.DeadBranches
end _merged_1_DeadBranches
