import YesMetaZFC.Model.SetTheory.CountableSyntax
import YesMetaZFC.Logic.Arithmetic.PrimitiveRecursive.Finite
import YesMetaZFC.Logic.Arithmetic.Recursive.Sets

/-! # 纯隶属语法数码的有效读取

原语法数码用二进制配对，原始递归程序以平方配对取两个输入。以下有界逆
只在输入数及其平方界内搜索，两个投影在每个原配对上精确恢复原分量。
-/

namespace YesMetaZFC.SetTheory.Multiverse.GhSyntax
open Logic FirstOrder Automation.SyntaxNatCoding
open Arithmetic.PrimitiveRecursive Arithmetic.Recursive
local_alias "bp" => FirstOrder.NatPairing.pair
local_alias "sp" => Arithmetic.NatPairing.pair_l

theorem pr_if_l {f g a b : Nat → Nat} (hf : primitive_l f) (hg : primitive_l g)
    (ha : primitive_l a) (hb : primitive_l b) :
    primitive_l (fun x => if f x = g x then a x else b x) := by
  have e := primitive_l.eq_test_m hf hg
  have h := primitive_l.add_m (primitive_l.mul_m e ha) (primitive_l.mul_m (primitive_l.zero_test_m e) hb)
  have eq : (fun x => (if f x = g x then 1 else 0) * a x +
      (if (if f x = g x then 1 else 0) = 0 then 1 else 0) * b x) =
      (fun x => if f x = g x then a x else b x) := by
    funext x
    by_cases h : f x = g x <;> simp [h]
  exact eq ▸ h

theorem pr_pair_l {f g : Nat → Nat} (hf : primitive_l f) (hg : primitive_l g) :
    primitive_l (fun x => bp (f x) (g x)) :=
  primitive_l.mul_m (primitive_l.pow_two_m hf)
    (primitive_l.next_m (primitive_l.mul_m (primitive_l.const_m 2) hg))

theorem pair_grows_l (a b : Nat) : b < bp a b :=
  Nat.lt_of_lt_of_le (by omega : b < 2*b+1) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a))

theorem pair_left_grows_l (a b : Nat) : a < bp a b := by
  have pow (a : Nat) : a < 2^a := by
    induction a with
    | zero => decide
    | succ a h => rw [Nat.pow_succ]; omega
  exact Nat.lt_of_lt_of_le (pow a) (Nat.le_mul_of_pos_right _ (by omega))

theorem rec_pair_l {f g : Nat → Nat} (hf : Rec_d f) (hg : Rec_d g) :
    Rec_d (fun x => bp (f x) (g x)) := by
  simpa only [fst_pair_l, snd_pair_l] using
    (Rec_d.prim_m (pr_pair_l primitive_l.left primitive_l.right)).comp_m (hf.pair_m hg)

/-- 公式族的码不小于索引时，递归生成器的值域可有界判定。 -/
theorem rec_range_l {f : Nat → Nat} (pr : Rec_d f) (growth : ∀ i, i ≤ f i) :
    RecSet_d (fun n => ∃ i, f i = n) := by
  let test (j : Nat) := if f (snd_l j) = fst_l j then 0 else 1
  let miss (n : Nat) := all_l test n (n+1)
  have tr : Rec_d test := Rec_d.if_eq_m (pr.comp_m (.prim_m .right)) (.prim_m .left) (.const_m 0) (.const_m 1)
  have mr : Rec_d miss := Rec_d.all_m tr .id_m (.prim_m .succ)
  have miss_iff n : miss n = 1 ↔ ¬ ∃ i, f i = n := by
    rw [show miss n = all_l test n (n+1) from rfl, all_iff_l]
    constructor
    · intro all
      rintro ⟨i, hi⟩
      have le : i < n+1 := by have := growth i; omega
      have h := all i le
      simp [test, hi] at h
    · intro h i _
      have ne : f i ≠ n := fun e => h ⟨i, e⟩
      simp [test, ne]
  exact (RecSet_d.of_rec_m mr).not_m.congr_m
    (fun n => (not_congr (miss_iff n)).trans Classical.not_not)

private noncomputable def search_step (z : Nat) :=
  let i := fst_l (snd_l z)
  if bp (fst_l i) (snd_l i) = fst_l z then i else snd_l (snd_l z)

private noncomputable def unpack (n : Nat) := run_l (fun _ => 0) search_step n (n*n+n+n+1)

private theorem unpack_pr : primitive_l unpack := by
  have i := primitive_l.fst_m (primitive_l.right)
  have step : primitive_l search_step := pr_if_l (pr_pair_l (primitive_l.fst_m i) (primitive_l.snd_m i))
    .left i (primitive_l.snd_m .right)
  have id := primitive_l.id_m
  exact primitive_l.fold_m .zero step id (primitive_l.next_m (primitive_l.add_m (primitive_l.add_m
    (primitive_l.mul_m id id) id) id))

private theorem unpack_pair (a b : Nat) : unpack (bp a b) = sp a b := by
  let n := bp a b
  let d := sp a b
  have unique {i} (h : bp (fst_l i) (snd_l i) = n) : i = d := by
    obtain_dep ⟨l, r⟩ := FirstOrder.NatPairing.pair_eq_pair_iff.mp h
    have eq : sp (fst_l i) (snd_l i) = sp a b := by rw [l, r]
    exact (Arithmetic.NatPairing.pair_unpair_l i).symm.trans eq
  have seek (k) (hk : d < k) : run_l (fun _ => 0) search_step n k = d := by
    induction k with
    | zero => omega
    | succ k ih =>
      simp only [run_l, search_step, fst_pair_l, snd_pair_l]
      split
      next h => exact unique h
      next h =>
        apply ih
        refine Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) (fun e => h ?_)
        rw [← e]
        simp only [d, fst_pair_l, snd_pair_l, n]
  have pow (x : Nat) : x ≤ 2^x := by
    induction x with
    | zero => decide
    | succ x ih => rw [Nat.pow_succ]; have := Nat.two_pow_pos x; omega
  have ha : a ≤ n := Nat.le_trans (pow a) (Nat.le_mul_of_pos_right _ (by omega))
  have hb : b ≤ n := FirstOrder.NatPairing.le_pair_right a b
  apply seek
  change d < n*n+n+n+1
  dsimp only [d, Arithmetic.NatPairing.pair_l]
  split
  · have := Nat.mul_le_mul hb hb; omega
  · have := Nat.mul_le_mul ha ha; omega

noncomputable def tag (n : Nat) := fst_l (unpack n)
noncomputable def rest (n : Nat) := snd_l (unpack n)
@[simp] theorem tag_pair (a b : Nat) : tag (bp a b) = a := by simp only [tag, unpack_pair, fst_pair_l]
@[simp] theorem rest_pair (a b : Nat) : rest (bp a b) = b := by simp only [rest, unpack_pair, snd_pair_l]
theorem tag_pr : primitive_l tag := primitive_l.fst_m unpack_pr
theorem rest_pr : primitive_l rest := primitive_l.snd_m unpack_pr

attribute [local irreducible] tag rest

/-- 原子返回去掉排序的变量描述，联结词与量词返回子公式数码。 -/
noncomputable def left (n : Nat) : Nat :=
  let t := rest n
  if tag n = 2 then rest (tag (rest t - 1))
  else if tag n = 3 then rest (tag t)
  else if tag n = 4 then t
  else if tag n = 9 then rest t
  else if tag n = 10 then rest t else tag t

noncomputable def right (n : Nat) : Nat :=
  let t := rest n
  if tag n = 2 then rest (tag (rest (rest t - 1) - 1))
  else if tag n = 3 then rest (rest t)
  else if tag n = 4 then t else rest t

theorem left_pr : primitive_l left := by
  let r := rest_pr
  let t := tag_pr
  exact pr_if_l t (.const_m 2) (.comp r (.comp t (primitive_l.pred_m (.comp r r))))
    (pr_if_l t (.const_m 3) (.comp r (.comp t r))
    (pr_if_l t (.const_m 4) r (pr_if_l t (.const_m 9) (.comp r r)
    (pr_if_l t (.const_m 10) (.comp r r) (.comp t r)))))

theorem right_pr : primitive_l right := by
  let r := rest_pr
  let t := tag_pr
  exact pr_if_l t (.const_m 2) (.comp r (.comp t (primitive_l.pred_m (.comp r (primitive_l.pred_m (.comp r r))))))
    (pr_if_l t (.const_m 3) (.comp r (.comp r r)) (pr_if_l t (.const_m 4) r (.comp r r)))

end YesMetaZFC.SetTheory.Multiverse.GhSyntax
