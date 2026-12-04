import YesMetaZFC.Model.Arithmetic.PA.StdBit
import YesMetaZFC.Model.Arithmetic.PA.StdRecursive

/-! # Tennenbaum 定理的加法形式 -/
namespace YesMetaZFC.Model.Arithmetic.PA
open Logic FirstOrder Logic.Arithmetic
open Logic.Arithmetic.NatPairing
open Logic.Arithmetic.PrimitiveRecursive (fst_l snd_l fst_pair_l snd_pair_l primitive_l run_l)
open Logic.Arithmetic.Recursive (Ce_d Rec_d Search_d)
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}
local notation "N" => Numeral.value_l (ℳ := A)

/-- 外部编号和模型点互逆。可计算性在编号后的算术运算上表述。 -/
structure presentation_m (A : Structure.{0,0,0,u} signature_m) where
  val_l : Nat → num_l A
  idx_l : num_l A → Nat
  val_idx_l : ∀ a, val_l (idx_l a) = a
  idx_val_l : ∀ n, idx_l (val_l n) = n

namespace presentation_m

def add_l (e : presentation_m A) (x : Nat) : Nat :=
  e.idx_l (Arithmetic.add_l (e.val_l (fst_l x)) (e.val_l (snd_l x)))

private theorem add_val_m (e : presentation_m A) (i j : Nat) :
    e.val_l (e.add_l (pair_l i j)) = Arithmetic.add_l (e.val_l i) (e.val_l j) := by
  simp only [add_l, fst_pair_l, snd_pair_l, e.val_idx_l]

private def sum_l (e : presentation_m A) (q k : Nat) : Nat :=
  run_l (fun _ => e.idx_l (zero_l A)) (fun z => e.add_l (pair_l (snd_l (snd_l z)) (fst_l z))) q k

private theorem sum_rec_m (e : presentation_m A) (add : Rec_d e.add_l)
    {q k : Nat → Nat} (hq : Rec_d q) (hk : Rec_d k) : Rec_d (fun x => sum_l e (q x) (k x)) :=
  Rec_d.run_m (.prim_m (.const_m _))
    (add.comp_m (.prim_m (.pair (primitive_l.snd_m .right) .left))) hq hk

private theorem sum_val_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (e : presentation_m A)
    (q k : Nat) : e.val_l (sum_l e q k) = mul_l (e.val_l q) (N k) := by
  induction k with
  | zero =>
    change e.val_l (e.idx_l (zero_l A)) = mul_l (e.val_l q) (zero_l A)
    rw [e.val_idx_l, Q.mul_zero_m (q_models_m h)]
  | succ k ih =>
    simp only [sum_l, run_l, fst_pair_l, snd_pair_l, add_val_m] at ih ⊢
    rw [ih]
    exact (Q.mul_succ_m (q_models_m h) (e.val_l q) (N k)).symm

private def num_code_l (e : presentation_m A) (r : Nat) : Nat := sum_l e (e.idx_l (N 1)) r

private theorem num_val_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (e : presentation_m A) (r : Nat) :
    e.val_l (num_code_l e r) = N r := by
  rw [num_code_l, sum_val_m h, e.val_idx_l, Numeral.mul_m (PA.q_models_m h), Nat.one_mul]

private theorem rem_eq_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (e : presentation_m A)
    (i q r : Nat) :
    e.add_l (pair_l (sum_l e q (2^(i+1))) (num_code_l e r)) = i ↔
      Arithmetic.add_l (mul_l (e.val_l q) (N (2^(i+1)))) (N r) = e.val_l i := by
  have s := add_val_m e (sum_l e q (2^(i+1))) (num_code_l e r)
  rw [sum_val_m h, num_val_m h] at s
  exact ⟨fun eq => s.symm.trans (congrArg e.val_l eq), fun eq => by
    simpa only [e.idx_val_l] using congrArg e.idx_l (s.trans eq)⟩

/-- 枚举商的编号和标准余数。乘以标准模数通过重复加法实现。 -/
private theorem side_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (e : presentation_m A)
    (add : Rec_d e.add_l) (b : Bool) : Ce_d (fun i => ∃ r, StdBit.rem_d (e.val_l i) i r ∧
      (if b then 2^i ≤ r else r < 2^i)) := by
  let i (z : Nat) := fst_l (fst_l z)
  let q (z : Nat) := snd_l (fst_l z)
  let r := snd_l
  let d (z : Nat) := 2^(i z+1)
  let read (z : Nat) := e.add_l (pair_l (sum_l e (q z) (d z)) (num_code_l e (r z)))
  have ip : primitive_l i := primitive_l.fst_m .left
  have qp : primitive_l q := primitive_l.snd_m .left
  have dp : primitive_l d := primitive_l.pow_two_m ip.next_m
  have c : Rec_d read := add.comp_m ((sum_rec_m e add (.prim_m qp) (.prim_m dp)).pair_m
    (sum_rec_m e add (.prim_m (.const_m _)) (.prim_m .right)))
  have eq : Ce_d (fun z => read z = i z) := c.graph_m primitive_l.id_m ip
  have lt : Ce_d (fun z => r z < d z) :=
    Ce_d.prim_m (primitive_l.lt_test_m .right dp) (by intro z; simp [r])
  have p : primitive_l (fun z => 2^i z) := primitive_l.pow_two_m ip
  have side : Ce_d (fun z => if b then 2^i z ≤ r z else r z < 2^i z) := by
    cases b
    · exact Ce_d.prim_m (primitive_l.lt_test_m .right p) (by intro z; simp [r])
    · exact Ce_d.prim_m (primitive_l.lt_test_m p (primitive_l.next_m .right))
        (by intro z; simp [r, Nat.lt_succ_iff])
  refine (((eq.and_m lt).and_m side).ex_m.ex_m).congr_m (fun n => ?_)
  simp only [read, i, d, q, r, fst_pair_l, snd_pair_l]
  constructor
  · rintro ⟨q,r,⟨eq,hr⟩,s⟩
    exact ⟨r,⟨e.val_l q,(rem_eq_m h e n q r).mp eq,(Numeral.lt_m h _ _).mpr hr⟩,s⟩
  · rintro ⟨r,⟨q,eq,hr⟩,s⟩
    refine ⟨e.idx_l q,r,⟨(rem_eq_m h e n _ r).mpr ?_,(Numeral.lt_m h _ _).mp hr⟩,s⟩
    rwa [e.val_idx_l]

end presentation_m

/-- 任意可数非标准 PA 模型的加法，在任何自然数编号下都不可计算。 -/
theorem tennenbaum_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (non : ∃ a : num_l A, ¬ Numeral.Std_d a) (e : presentation_m A) : ¬ Rec_d e.add_l := by
  intro add
  -- 对角谓词取第 n 个模型数的第 n 位的补。
  let P (n : Nat) := ¬ StdBit.bit_d (e.val_l n) n
  have pos : Ce_d P := (presentation_m.side_m h e add false).congr_m (fun n => (StdBit.not_bit_m h (e.val_l n) n).symm)
  have neg : Ce_d (fun n => ¬ P n) := (presentation_m.side_m h e add true).congr_m (fun n =>
    ⟨fun b nb => nb b, Classical.byContradiction⟩)
  obtain ⟨b,φ,hφ⟩ := StdRecursive.std_rep_m h non pos neg
  obtain ⟨a,ha⟩ := StdBit.std_trace_m h non φ (Env.empty.pushFree b)
  -- 第 k 个点就是编码整个对角谓词的那个数。
  let k := e.idx_l a
  have opp : StdBit.bit_d a k ↔ ¬ StdBit.bit_d a k := by
    have eq := (ha k).trans (hφ k)
    change StdBit.bit_d a k ↔ ¬ StdBit.bit_d (e.val_l (e.idx_l a)) k at eq
    simpa only [e.val_idx_l] using eq
  have no : ¬ StdBit.bit_d a k := fun b => opp.mp b b
  exact no (opp.mpr no)

/-- 同一定理的无界搜索表述，程序输出由第一个接受证书解码。 -/
theorem tennenbaum_search_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (non : ∃ a : num_l A, ¬ Numeral.Std_d a) (e : presentation_m A) : ¬ Search_d e.add_l :=
  fun add => tennenbaum_m h non e (Rec_d.search_iff_m.mpr add)

end YesMetaZFC.Model.Arithmetic.PA
