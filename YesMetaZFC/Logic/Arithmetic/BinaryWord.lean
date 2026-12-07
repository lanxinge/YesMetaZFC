import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega
import YesMetaZFC.Tactic.ObtainDep

/-! # 有限二叉词的堆编码

最高位 1 标记词首，其余位从左到右存储各次选择。取前 n 位所得编码
恰好位于半开区间 [2ⁿ,2ⁿ⁺¹)，每个位置都可按二进制位读取。
-/
namespace YesMetaZFC.Logic.Arithmetic.BinaryWord
set_option autoImplicit false

noncomputable def word_l (f : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n+1 => let a := word_l f n; a+a+(f n).toNat

theorem word_congr_m {f g : Nat → Bool} (n : Nat) (h : ∀ i < n, f i = g i) : word_l f n = word_l g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word_l, word_l, ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self _))), h n (Nat.lt_succ_self _)]

theorem word_bounds_m (f : Nat → Bool) (n : Nat) : 2^n ≤ word_l f n ∧ word_l f n < 2^(n+1) := by
  induction n with
  | zero => simp [word_l]
  | succ n ih =>
    have b : (f n).toNat ≤ 1 := by cases f n <;> decide
    simp only [word_l, Nat.pow_succ] at ih ⊢
    constructor <;> omega

theorem word_ne_zero_m (f : Nat → Bool) (n : Nat) : word_l f n ≠ 0 :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos n) (word_bounds_m f n).1)

theorem word_height_m (f : Nat → Bool) (n : Nat) : (word_l f n).log2 = n :=
  (Nat.log2_eq_iff (word_ne_zero_m f n)).mpr (word_bounds_m f n)

theorem word_bit_m (f : Nat → Bool) {i n : Nat} (hi : i < n) :
    (word_l f n).testBit (n-(i+1)) = f i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst i
      simp only [word_l, Nat.sub_self, Nat.testBit_zero]
      cases f n <;> simp [Bool.toNat] <;> omega
    · have hk : i < n := by omega
      rw [word_l, show n+1-(i+1) = n-(i+1)+1 by omega, Nat.testBit_succ]
      have b : (f n).toNat ≤ 1 := by cases f n <;> decide
      rw [show (word_l f n + word_l f n + (f n).toNat)/2 = word_l f n by omega]
      exact ih hk

/-- 去掉最低位得到父节点，反复进行即可把每个正堆码还原成一个有限词。 -/
theorem exists_word_m (a : Nat) (ha : 0 < a) : ∃ (f : Nat → Bool) (n : Nat), word_l f n = a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases e : a = 1
    · exact ⟨fun _ => false, 0, e.symm⟩
    obtain_dep ⟨f, k, hk⟩ := ih (a/2) (by omega) (by omega)
    let g (i : Nat) := if i=k then decide (a%2=1) else f i
    have same : word_l g k = word_l f k := word_congr_m k (fun i hi => ite_eq_right (Nat.ne_of_lt hi))
    refine ⟨g, k+1, ?_⟩
    rw [word_l, same, hk]
    by_cases b : a%2=1 <;> simp [g, b] <;> omega

end YesMetaZFC.Logic.Arithmetic.BinaryWord
