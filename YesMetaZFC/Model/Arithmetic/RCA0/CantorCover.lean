import YesMetaZFC.Model.Arithmetic.RCA0.OmegaClassification

/-! # Cantor 空间的基本柱覆盖

一个记录 j 的右分量是有限词，左分量可作枚举阶段。有限子覆盖限制的是记录 j
本身，因此重复或同阶段出现多个词都允许。逃避树在长度 d 只检查前 d 份记录。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Cantor
open Logic.Arithmetic.Recursive.Oracle Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive
open Logic.Arithmetic.BinaryWord PA.Scott ScottCoding
set_option autoImplicit false

def Hit_d (C f : Nat → Bool) (j : Nat) : Prop := C j=true ∧ ∃ k, snd_l j = word_l f k

def Compact_d (F : (Nat → Bool) → Prop) : Prop :=
  ∀ C, F C → (∀ f, F f → ∃ j, Hit_d C f j) → ∃ n, ∀ f, F f → ∃ j < n, Hit_d C f j

private def safe_d (C : Nat → Bool) (z : Nat) : Prop :=
  ∀ j < fst_l z, ∀ k < fst_l z+1, C j=true → snd_l j ≠ read_heap_l z k

private theorem safe_test_m (C : Nat → Bool) : Test_d C (safe_d C) := by
  let j (a : Nat) := snd_l (fst_l a)
  let node (a : Nat) := read_heap_l (fst_l (fst_l a)) (snd_l a)
  have hj : primitive_l j := primitive_l.snd_m .left
  have hn : primitive_l node := by
    simpa only [fst_pair_l, snd_pair_l] using read_heap_prim_m.comp (.pair (primitive_l.fst_m .left) .right)
  have read : Test_d C (fun a => C (j a)=true) :=
    ⟨_, Prim.bit.comp (.pure hj), fun a => by cases e : C (j a) <;> simp [bit_l, e]⟩
  have line := read.imp_m (Test_d.eq_m hj.snd_m hn).not_m
  apply ((line.all_m (primitive_l.next_m (primitive_l.fst_m .left))).all_m primitive_l.left).congr_m
  intro z; simp only [safe_d, j, node, fst_pair_l, snd_pair_l]

private theorem safe_word_m (C f : Nat → Bool) (n : Nat) :
    safe_d C (bits_code_l (path_l f n)) ↔ ∀ j < n, ∀ k ≤ n, C j=true → snd_l j ≠ word_l f k := by
  have len : fst_l (bits_code_l (path_l f n)) = n := by simp [bits_code_l]
  simp only [safe_d, len, Nat.lt_succ_iff]
  apply forall_congr'; intro j; apply forall_congr'; intro _
  apply forall_congr'; intro k; apply forall_congr'; intro hk
  rw [read_heap_word_m f hk]

theorem compact_of_scott_m {F : (Nat → Bool) → Prop} (hS : Scott_d F) : Compact_d F := by
  intro C hc cover
  apply Classical.byContradiction
  intro none
  obtain ⟨T, ht, eT⟩ := (safe_test_m C).real_m hS.toIdeal_d hc
  have word (f : Nat → Bool) (n : Nat) := (eT (bits_code_l (path_l f n))).symm.trans (safe_word_m C f n)
  obtain ⟨r, hr, path⟩ := hS.path_m T ht (by
    intro l h k
    by_cases hk : k ≤ l.length
    · obtain ⟨f, ef⟩ := list_path_m l
      have ok := (word f l.length).mp (ef ▸ h)
      rw [congrArg (List.take k) ef, path_take f hk]
      exact (word _ _).mpr (fun j hj m hm => ok j (Nat.lt_of_lt_of_le hj hk) m (Nat.le_trans hm hk))
    · rwa [List.take_of_length_le (by omega)]) (by
    intro n
    have miss : ¬∀ f, F f → ∃ j < n, Hit_d C f j := fun h => none ⟨n, h⟩
    obtain ⟨f, fail⟩ := Classical.not_forall.mp miss
    refine ⟨path_l f n, path_length _ _, (word f n).mpr ?_⟩
    intro j hj k _ cj eq
    exact fail (fun _ => ⟨j, hj, cj, k, eq⟩))
  obtain ⟨j, cj, k, eq⟩ := cover r hr
  let d := max (j+1) k
  exact (word r d).mp (path d) j (Nat.le_max_left _ _) k (Nat.le_max_right _ _) cj eq

/-- 每个有限词都有一个属于任意图灵理想的实数延拓。 -/
private theorem extend_word_m {F : (Nat → Bool) → Prop} (hI : Ideal_d F) (l : List Bool) :
    ∃ f, F f ∧ path_l f l.length = l := by
  let c := bits_code_l l
  obtain ⟨X, hx⟩ := hI.inhabited_m
  have test : Test_d X (fun i => entry_l (snd_l c) i = 1) :=
    Test_d.eq_m (primitive_l.entry_m (primitive_l.const_m _) primitive_l.id_m) (primitive_l.const_m 1)
  obtain ⟨f, hf, e⟩ := test.real_m hI hx
  have eq : f = (fun i => decide (entry_l (snd_l c) i=1)) :=
    funext (fun i => Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using (e i).symm))
  have len : fst_l c = l.length := by simp [c, bits_code_l]
  refine ⟨f, hf, ?_⟩
  rw [eq, ←len]
  exact bits_roundtrip_m l

theorem scott_of_compact_m {F : (Nat → Bool) → Prop} (hI : Ideal_d F) (compact : Compact_d F) : Scott_d F := by
  refine ⟨hI, ?_⟩
  intro T ht pref levels
  apply Classical.byContradiction
  intro no
  let G (j : Nat) := T (packed_l (snd_l j))
  have gF : F G := hI.down_m T _ ht (query_m T (packed_rec_m.comp_m (.prim_m .right)))
  have read : Test_d G (fun j => G j=true) := ⟨_, Prim.bit, fun i => by simp [bit_l]⟩
  obtain ⟨C, hc, eC⟩ := read.not_m.real_m hI gF
  obtain ⟨n, sub⟩ := compact C hc (by
    intro f hf
    have miss : ¬∀ k, T (bits_code_l (path_l f k))=true := fun h => no ⟨f, hf, h⟩
    obtain ⟨k, bad⟩ := Classical.not_forall.mp miss
    let j := pair_l 0 (word_l f k)
    exact ⟨j, (eC j).mp (by simpa only [j, G, snd_pair_l, packed_word_m] using bad), k, snd_pair_l _ _⟩)
  obtain ⟨l, hl, tree⟩ := levels n
  obtain ⟨f, hf, ef⟩ := extend_word_m hI l
  obtain ⟨j, hj, cj, k, eq⟩ := sub f hf
  have s : snd_l j ≤ j := by
    simpa only [pair_unpair_l] using (pair_le (fst_l j) (snd_l j)).2
  have wk : word_l f k < n := Nat.lt_of_le_of_lt (eq ▸ s) hj
  have kn : k ≤ l.length := by
    have lt := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (word_bounds_m f k).1
    omega
  have good := pref l tree k
  rw [←ef, path_take f kn] at good
  apply (eC j).mpr cj
  simpa only [G, eq, packed_word_m] using good

end YesMetaZFC.Model.Arithmetic.RCA0.Cantor
