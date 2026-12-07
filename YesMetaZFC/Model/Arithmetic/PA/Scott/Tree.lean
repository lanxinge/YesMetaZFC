import YesMetaZFC.Logic.Arithmetic.Recursive.Ideal

/-! # Scott 集的二叉词编码与路径公理 -/
namespace YesMetaZFC.Model.Arithmetic.PA.Scott
open Logic.Arithmetic.NatPairing (pair_l)
open Logic.Arithmetic.PrimitiveRecursive (fst_l snd_l fst_pair_l snd_pair_l pack_l entry_l entry_pack_l)
set_option autoImplicit false

noncomputable def path_l (r : Nat → Bool) (n : Nat) : List Bool := List.ofFn (fun i : Fin n => r i)

@[simp] theorem path_length (r : Nat → Bool) (n : Nat) : (path_l r n).length = n := by simp [path_l]

@[simp] theorem path_bit (r : Nat → Bool) {n i : Nat} (hi : i < (path_l r n).length) :
    (path_l r n)[i] = r i := by simp [path_l]

theorem path_take (r : Nat → Bool) {k n : Nat} (h : k ≤ n) : (path_l r n).take k = path_l r k := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i _ _; simp [List.getElem_take]

/-- 首字段记录长度，后字段记录从左到右的位序列。 -/
noncomputable def bits_code_l (l : List Bool) : Nat :=
  pair_l l.length (pack_l (fun i => if l[i]?.getD false then 1 else 0) l.length)

noncomputable def bits_read_l (n : Nat) : List Bool :=
  path_l (fun i => decide (entry_l (snd_l n) i = 1)) (fst_l n)

@[simp] theorem bits_roundtrip_m (l : List Bool) : bits_read_l (bits_code_l l) = l := by
  simp only [bits_read_l,bits_code_l,fst_pair_l,snd_pair_l]
  apply List.ext_getElem
  · exact path_length _ _
  · intro i h₁ h₂
    rw [path_bit _ h₁,entry_pack_l _ h₂]
    cases e : l[i] <;> simp [List.getElem?_eq_getElem h₂,e]

/-- Scott 集的图灵理想与二叉树路径条件。树节点统一使用上面的自然数码。 -/
structure Scott_d (S : (Nat → Bool) → Prop) : Prop extends Logic.Arithmetic.Recursive.Oracle.Ideal_d S where
  path_m : ∀ T, S T → (∀ l, T (bits_code_l l) = true → ∀ k, T (bits_code_l (l.take k)) = true) →
    (∀ n, ∃ l : List Bool, l.length = n ∧ T (bits_code_l l) = true) →
    ∃ r, S r ∧ ∀ n, T (bits_code_l (path_l r n)) = true

end YesMetaZFC.Model.Arithmetic.PA.Scott
