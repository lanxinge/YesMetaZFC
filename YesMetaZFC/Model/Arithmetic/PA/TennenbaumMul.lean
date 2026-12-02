import YesMetaZFC.Model.Arithmetic.PA.StdRoot
import YesMetaZFC.Model.Arithmetic.PA.Tennenbaum

/-! # Tennenbaum 定理的乘法形式 -/
namespace YesMetaZFC.Model.Arithmetic.PA
open Logic FirstOrder Logic.Arithmetic
open Logic.Arithmetic.NatPairing (pair_l)
open Logic.Arithmetic.PrimitiveRecursive (fst_l snd_l fst_pair_l snd_pair_l primitive_l run_l)
open Logic.Arithmetic.Recursive (Ce_d Rec_d)
open Logic.Arithmetic.RootCoding (degree_l degree_prim_m)
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}
local notation "N" => Numeral.value_l (ℳ := A)

namespace presentation_m

def mul_l (e : presentation_m A) (x : Nat) : Nat :=
  e.idx_l (Arithmetic.mul_l (e.val_l (fst_l x)) (e.val_l (snd_l x)))

private theorem mul_val_m (e : presentation_m A) (i j : Nat) :
    e.val_l (e.mul_l (pair_l i j)) = Arithmetic.mul_l (e.val_l i) (e.val_l j) := by
  simp only [mul_l, fst_pair_l, snd_pair_l, e.val_idx_l]

private def pow_code_l (e : presentation_m A) (q k : Nat) : Nat :=
  run_l (fun _ => e.idx_l (N 1)) (fun z => e.mul_l (pair_l (snd_l (snd_l z)) (fst_l z))) q k

private theorem pow_rec_m (e : presentation_m A) (m : Rec_d e.mul_l)
    {q k : Nat → Nat} (hq : Rec_d q) (hk : Rec_d k) : Rec_d (fun z => pow_code_l e (q z) (k z)) :=
  Rec_d.run_m (.prim_m (.const_m _))
    (m.comp_m (.prim_m (.pair (primitive_l.snd_m .right) .left))) hq hk

private theorem pow_val_m (e : presentation_m A) (q k : Nat) :
    e.val_l (pow_code_l e q k) = StdRoot.power_l (e.val_l q) k := by
  induction k with
  | zero => exact e.val_idx_l _
  | succ k ih =>
    simp only [pow_code_l, run_l, fst_pair_l, snd_pair_l, mul_val_m, StdRoot.power_l] at ih ⊢
    rw [ih]

/-- 枚举候选根的编号。次数在宿主计算，模型侧只用乘法和单位元的编号。 -/
private theorem root_ce_m (e : presentation_m A) (m : Rec_d e.mul_l)
    {f : Nat → Nat} (hf : primitive_l f) : Ce_d (fun i => StdRoot.root_d (e.val_l (f i)) i) := by
  have p : Rec_d (fun z => pow_code_l e (snd_l z) (degree_l (fst_l z))) :=
    pow_rec_m e m (.prim_m .right) (.prim_m (degree_prim_m .left))
  refine (p.graph_m primitive_l.id_m (.comp hf .left)).ex_m.congr_m (fun i => ?_)
  simp only [fst_pair_l, snd_pair_l]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨e.val_l q, (pow_val_m e q _).symm.trans (congrArg e.val_l hq)⟩
  · rintro ⟨q,hq⟩
    refine ⟨e.idx_l q,?_⟩
    have t : e.val_l (pow_code_l e (e.idx_l q) (degree_l i)) = e.val_l (f i) := by
      rw [pow_val_m, e.val_idx_l, hq]
    simpa only [e.idx_val_l] using congrArg e.idx_l t

end presentation_m

/-- 任意可数非标准 PA 模型的乘法，在任何自然数编号下都不可计算。 -/
theorem tennenbaum_mul_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (non : ∃ a : num_l A, ¬ Numeral.Std_d a) (e : presentation_m A) : ¬ Rec_d e.mul_l := by
  classical
  intro m
  let P (i : Nat) := StdRoot.root_d (e.val_l (fst_l i)) i
  let Q (i : Nat) := StdRoot.root_d (e.val_l (snd_l i)) i
  have p : Ce_d P := presentation_m.root_ce_m e m .left
  have q : Ce_d Q := presentation_m.root_ce_m e m .right
  -- 公式表示第二个编码先有根证书。把公式与其否定分别编码，再取这两个编码的配对编号。
  obtain ⟨φ,hφ⟩ := StdRecursive.std_compare_m h q p
  obtain ⟨a,ha⟩ := StdRoot.std_trace_m h non φ Env.empty
  obtain ⟨b,hb⟩ := StdRoot.std_trace_m h non (.neg φ) Env.empty
  let k := pair_l (e.idx_l a) (e.idx_l b)
  let T := φ.satisfies (Env.empty.pushFree (N k))
  have l : P k ↔ T := by simpa only [P, k, T, fst_pair_l, e.val_idx_l] using ha k
  have r : Q k ↔ ¬ T := by simpa only [Q, k, T, snd_pair_l, e.val_idx_l, Formula.satisfies] using hb k
  by_cases t : T
  · exact (hφ k).2 (l.mpr t) (fun s => r.mp s t) t
  · exact t ((hφ k).1 (r.mpr t) (fun s => t (l.mp s)))

/-- 加法与乘法的两个结论分别对同一任意自然数呈现成立。 -/
theorem tennenbaum_ops_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (non : ∃ a : num_l A, ¬ Numeral.Std_d a) (e : presentation_m A) : ¬ Rec_d e.add_l ∧ ¬ Rec_d e.mul_l :=
  ⟨tennenbaum_m h non e, tennenbaum_mul_m h non e⟩

end YesMetaZFC.Model.Arithmetic.PA
