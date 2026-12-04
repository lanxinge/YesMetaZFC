import YesMetaZFC.Logic.Arithmetic.Recursive.Diagonal
import YesMetaZFC.Logic.Arithmetic.BinaryWord

/-! # 一棵没有递归路径的无限递归二叉树

长度 d 的词按堆顺序编码。只执行前 d 个对角阶段，已经确定的方向对所有
后继层继续有效。每个有限高度都用该阶段已经得到的判决显式补成一条路径。
-/
namespace YesMetaZFC.Logic.Arithmetic.Recursive.KleeneTree
open NatPairing PrimitiveRecursive Diagonal BinaryWord
set_option autoImplicit false

private def gate_l (z : Nat) : Nat :=
  let a := fst_l z
  let i := snd_l z
  let v := verdict_l i a.log2
  let b := (a.testBit (a.log2-(i+1))).toNat
  if v=1 then (if b=0 then 1 else 0) else if v=2 then (if b=1 then 1 else 0) else 1

private theorem gate_rec_m : Rec_d gate_l := by
  have a : Rec_d fst_l := .prim_m .left
  have i : Rec_d snd_l := .prim_m .right
  have d := Rec_d.log2_m.comp_m a
  have k := d.sub_m (i.add_m (.const_m 1))
  have b := (Rec_d.prim_m (primitive_l.bit_m .left .right)).comp_m (a.pair_m k)
  simp only [fst_pair_l, snd_pair_l] at b
  have v := verdict_rec_m i d
  exact v.if_eq_m (.const_m 1) (b.eq_m (.const_m 0))
    (v.if_eq_m (.const_m 2) (b.eq_m (.const_m 1)) (.const_m 1))

def tree_d (a : Nat) : Prop := a ≠ 0 ∧ all_l gate_l a a.log2 = 1

theorem tree_rec_m : RecSet_d tree_d :=
  (RecSet_d.eq_m primitive_l.id_m (primitive_l.const_m 0)).not_m.and_m
    (RecSet_d.of_rec_m (gate_rec_m.all_m Rec_d.id_m Rec_d.log2_m))

private theorem gate_iff_m (a i : Nat) : gate_l (pair_l a i) = 1 ↔
    (verdict_l i a.log2 = 1 → a.testBit (a.log2-(i+1)) = false) ∧
    (verdict_l i a.log2 = 2 → a.testBit (a.log2-(i+1)) = true) := by
  by_cases h : verdict_l i a.log2 = 1 <;> by_cases k : verdict_l i a.log2 = 2 <;>
    cases b : a.testBit (a.log2-(i+1)) <;> simp_all [gate_l]

theorem word_mem_m (f : Nat → Bool) (n : Nat) : tree_d (word_l f n) ↔
    ∀ i < n, (verdict_l i n = 1 → f i = false) ∧ (verdict_l i n = 2 → f i = true) := by
  rw [tree_d, and_iff_right (word_ne_zero_m f n), word_height_m, all_iff_l]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [gate_iff_m, word_height_m, word_bit_m f hi]

theorem prefix_m {f : Nat → Bool} {k n : Nat} (hk : k ≤ n) (h : tree_d (word_l f n)) :
    tree_d (word_l f k) := by
  apply (word_mem_m f k).mpr
  intro i hi
  have ok := (word_mem_m f n).mp h i (Nat.lt_of_lt_of_le hi hk)
  exact ⟨fun v => ok.1 ((persist_m (by omega) hk).trans v),
    fun v => ok.2 ((persist_m (by omega) hk).trans v)⟩

theorem levels_m (n : Nat) : ∃ f : Nat → Bool, ∀ k ≤ n, tree_d (word_l f k) := by
  refine ⟨fun i => decide (verdict_l i n = 2), fun k hk => (word_mem_m _ k).mpr ?_⟩
  intro i _
  constructor <;> intro h
  all_goals simp [persist_m (i := k) (e := i) (by omega) hk, h]

/-- 无限路径恰好分离两个可枚举方向集。 -/
theorem path_iff_separator_m (f : Nat → Bool) :
    (∀ n, tree_d (word_l f n)) ↔
    (∀ i, side_d true i → f i = true) ∧ (∀ i, side_d false i → f i = false) := by
  constructor
  · intro path
    have force (i d : Nat) :
        (verdict_l i d = 1 → f i = false) ∧ (verdict_l i d = 2 → f i = true) := by
      let n := max d (i+1)
      have b := (word_mem_m f n).mp (path n) i (Nat.le_max_right _ _)
      have hd : d ≤ n := Nat.le_max_left _ _
      exact ⟨fun h => b.1 ((persist_m (by omega) hd).trans h),
        fun h => b.2 ((persist_m (by omega) hd).trans h)⟩
    exact ⟨fun i ⟨d, h⟩ => (force i d).2 h, fun i ⟨d, h⟩ => (force i d).1 h⟩
  · rintro ⟨yes, no⟩ n
    exact (word_mem_m f n).mpr (fun i _ => ⟨fun h => no i ⟨n, h⟩, fun h => yes i ⟨n, h⟩⟩)

theorem no_rec_path_m {P : Nat → Prop} (hp : RecSet_d P) {f : Nat → Bool}
    (hf : ∀ i, P i ↔ f i = true) (path : ∀ n, tree_d (word_l f n)) : False := by
  obtain ⟨yes, no⟩ := (path_iff_separator_m f).mp path
  exact no_separator_m hp (fun i h => (hf i).mpr (yes i h)) (fun i h p => by
    have eq := (hf i).mp p
    rw [no i h] at eq
    cases eq)

end YesMetaZFC.Logic.Arithmetic.Recursive.KleeneTree
