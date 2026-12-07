import YesMetaZFC.Model.Arithmetic.PA.Scott.Tree
import YesMetaZFC.Logic.Arithmetic.BinaryWord
import YesMetaZFC.Logic.Arithmetic.Recursive.OraclePredicates

/-! # Scott 树码与正整数堆码的有效转换

从堆码读取方向并按 Scott 约定打包。反向转换逐个读取 Scott 码中的方向位，
同时检查每个祖先，使传给 Scott 路径公理的树自动前缀封闭。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.ScottCoding
open Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive
open Logic.Arithmetic.Recursive Logic.Arithmetic.BinaryWord PA.Scott
set_option autoImplicit false

noncomputable def packed_l (a : Nat) : Nat :=
  pair_l a.log2 (pack_l (fun i => (a.testBit (a.log2-(i+1))).toNat) a.log2)

theorem packed_rec_m : Rec_d packed_l := by
  have a : Rec_d fst_l := .prim_m .left
  have i : Rec_d snd_l := .prim_m .right
  have k := (Rec_d.log2_m.comp_m a).sub_m (i.add_m (.const_m 1))
  have b := (Rec_d.prim_m (primitive_l.bit_m .left .right)).comp_m (a.pair_m k)
  simp only [fst_pair_l, snd_pair_l] at b
  have p := b.pack_m Rec_d.id_m Rec_d.log2_m
  simp only [fst_pair_l, snd_pair_l, id_eq] at p
  exact Rec_d.log2_m.pair_m p

theorem packed_word_m (f : Nat → Bool) (n : Nat) : packed_l (word_l f n) = bits_code_l (path_l f n) := by
  simp only [packed_l, word_height_m, bits_code_l, path_length]
  apply congrArg (pair_l n)
  apply pack_congr_m
  intro i hi
  have e : i < (path_l f n).length := by simpa using hi
  rw [word_bit_m f hi, List.getElem?_eq_getElem e, Option.getD_some, path_bit]
  cases f i <;> rfl

noncomputable def read_heap_l (z k : Nat) : Nat :=
  word_l (fun i => decide (entry_l (snd_l z) i = 1)) k

theorem read_heap_prim_m : primitive_l (fun z => read_heap_l (fst_l z) (snd_l z)) := by
  let g (z : Nat) := let a := snd_l (snd_l z)
                     a+a + (if entry_l (snd_l (fst_l z)) (fst_l (snd_l z)) = 1 then 1 else 0)
  have a := primitive_l.snd_m primitive_l.right
  have b := primitive_l.eq_test_m
    (primitive_l.entry_m (primitive_l.snd_m .left) (primitive_l.fst_m .right)) (primitive_l.const_m 1)
  have hg : primitive_l g := (a.add_m a).add_m b
  have eq (z k : Nat) : run_l (fun _ => 1) g z k = read_heap_l z k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [run_l, g, fst_pair_l, snd_pair_l, ih, read_heap_l, word_l]
      by_cases h : entry_l (snd_l z) k = 1 <;> simp [h]
  simpa only [eq] using primitive_l.fold_m (primitive_l.const_m 1) hg primitive_l.left primitive_l.right

theorem read_heap_word_m (f : Nat → Bool) {k n : Nat} (h : k ≤ n) :
    read_heap_l (bits_code_l (path_l f n)) k = word_l f k := by
  apply word_congr_m
  intro i hi
  have hl : i < (path_l f n).length := by simpa using Nat.lt_of_lt_of_le hi h
  simp only [bits_code_l, snd_pair_l, entry_pack_l _ hl, List.getElem?_eq_getElem hl, Option.getD_some, path_bit]
  cases f i <;> rfl

/-- 对所有前缀查询原树。输入在非规范码上的取值不参与 Scott 树公理。 -/
noncomputable def checked_l (X : Nat → Bool) (z : Nat) : Bool :=
  decide (all_l (fun t => Oracle.bit_l X (read_heap_l (fst_l t) (snd_l t))) z (fst_l z+1) = 1)

theorem checked_rec_m (X : Nat → Bool) : Oracle.Rec_d X (Oracle.bit_l (checked_l X)) := by
  have check := (Oracle.Prim.bit (X := X)).comp (.pure read_heap_prim_m)
  have h := (check.all_m (.pure primitive_l.id_m) (.pure (primitive_l.next_m .left))).eq_m
    (.pure (primitive_l.const_m 1))
  have eq : (fun z => if all_l (fun t => Oracle.bit_l X (read_heap_l (fst_l t) (snd_l t)))
      z (fst_l z+1) = 1 then 1 else 0) = Oracle.bit_l (checked_l X) := by
    funext z
    let v := all_l (fun t => Oracle.bit_l X (read_heap_l (fst_l t) (snd_l t))) z (fst_l z+1)
    change (if v=1 then 1 else 0) = (if decide (v=1) then 1 else 0)
    by_cases h : v=1 <;> simp [h]
  exact ((congrArg (Oracle.Prim X) eq).mp h).rec_m

theorem checked_path_m (X f : Nat → Bool) (n : Nat) :
    checked_l X (bits_code_l (path_l f n)) = true ↔ ∀ k ≤ n, X (word_l f k) = true := by
  have len : fst_l (bits_code_l (path_l f n)) = n := by simp [bits_code_l]
  simp only [checked_l, decide_eq_true_eq, len, all_iff_l, fst_pair_l, snd_pair_l, Nat.lt_succ_iff]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  rw [read_heap_word_m f hk]
  simp [Oracle.bit_l]

theorem list_path_m (l : List Bool) : ∃ f : Nat → Bool, l = path_l f l.length := by
  refine ⟨fun i => l[i]?.getD false, ?_⟩
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [path_bit, List.getElem?_eq_getElem hi, Option.getD_some]

theorem checked_prefix_m (X : Nat → Bool) (l : List Bool)
    (h : checked_l X (bits_code_l l) = true) (k : Nat) :
    checked_l X (bits_code_l (l.take k)) = true := by
  obtain ⟨f, ef⟩ := list_path_m l
  by_cases hk : k ≤ l.length
  · have hn := (checked_path_m X f l.length).mp (ef ▸ h)
    rw [congrArg (List.take k) ef, path_take f hk]
    exact (checked_path_m X f k).mpr (fun j hj => hn _ (Nat.le_trans hj hk))
  · rwa [List.take_of_length_le (by omega)]

end YesMetaZFC.Model.Arithmetic.RCA0.ScottCoding
