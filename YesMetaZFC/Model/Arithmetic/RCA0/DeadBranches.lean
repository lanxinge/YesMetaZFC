import YesMetaZFC.Model.Arithmetic.RCA0.SeparatorTree

/-! # 有限子树高度的可枚举比较

以 a 为根、深度 k 的堆码恰为 a·2ᵏ+t，其中 t<2ᵏ。若一侧先出现空层，
另一侧在该层仍有节点，就要求选另一侧；两侧同时空时不要求选择。
前缀封闭保证相反的两种要求不能在不同时刻同时发生。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.DeadBranches
open Logic.Arithmetic.Recursive.Oracle Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive
open Logic.Arithmetic.BinaryWord
set_option autoImplicit false

def level_d (T : Nat → Bool) (a k : Nat) : Prop := ∃ t < 2^k, T (a*2^k+t) = true

def child_l (a : Nat) (b : Bool) : Nat := a+a+b.toNat

def parent_d (T : Nat → Bool) : Prop := ∀ y, 1 < y → T y = true → T (y/2) = true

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
  obtain ⟨t, ht, hy⟩ := h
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

def prefer_d (T : Nat → Bool) (b : Bool) (a : Nat) : Prop :=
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
