import YesMetaZFC.Logic.Arithmetic.Recursive.Certificate
import YesMetaZFC.Model.Arithmetic.PrimitiveRecursive.Numeral
import YesMetaZFC.Model.Arithmetic.PA.Overspill
import YesMetaZFC.Model.Arithmetic.PA.StdBit

section _merged_0_StdRecursive
/-! # 可判定宿主谓词在标准数码上的算术表示 -/
namespace YesMetaZFC.Model.Arithmetic.PA.StdRecursive
open Logic FirstOrder Logic.Arithmetic
open Logic.Arithmetic.PrimitiveRecursive (code_m eval_l complete_m)
open Logic.Arithmetic.Recursive (Ce_d)
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}
local_alias "N" => Numeral.value_l (ℳ := A)

private noncomputable def check_d (c : code_m) (x t : num_l A) : Prop :=
  ∃ p, Pairing.graph_l x t p ∧ PrimitiveRecursive.relation_l c p (N 1)

private noncomputable def check_m (c : code_m) {Γ Δ : SortContext signature_m}
    (x t : Term signature_m Γ Δ .num) : Formula signature_m Γ Δ :=
  .existsE .num (.conj
    (Logic.Arithmetic.Pairing.graph_m (x.weakenBound sort_m.num) (t.weakenBound sort_m.num) (.bvar .here))
    (Logic.Arithmetic.PrimitiveRecursive.graph_m c (.bvar .here) (succ_m zero_m)))

private theorem check_sat_m (c : code_m) {Γ Δ : SortContext signature_m} (ρ : Env A Γ Δ)
    (x t : Term signature_m Γ Δ .num) : (check_m c x t).satisfies ρ ↔ check_d c (x.eval ρ) (t.eval ρ) := by
  simp only [check_m, Formula.satisfies, Pairing.graph_sat_m, PrimitiveRecursive.graph_sat_m,
    Term.eval_weakenBound]
  rfl

private theorem check_num_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (c : code_m) (i j : Nat) :
    check_d c (N i) (N j) ↔ eval_l c (NatPairing.pair_l i j) = 1 := by
  let k := NatPairing.pair_l i j
  have hp : Pairing.graph_l (N i) (N j) (N k) := Numeral.pair_m h i j
  constructor
  · rintro ⟨p, hq, hc⟩
    have e := Pairing.unique_m hq hp
    exact Numeral.injective_m (PA.q_models_m h) ((PrimitiveRecursive.numeral_iff_m h c k (N 1)).mp (e ▸ hc))
  · intro e
    exact ⟨N k, hp, (PrimitiveRecursive.numeral_iff_m h c k (N 1)).mpr (congrArg N e)⟩

private theorem std_check_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) {P : Nat → Prop} (p : Ce_d P) :
    ∃ c, ∀ i, P i ↔ ∃ j, check_d (A := A) c (N i) (N j) := by
  obtain_dep ⟨f,hf,hp⟩ := p
  obtain_dep ⟨c,e⟩ := complete_m hf
  exact ⟨c, fun i => by simpa only [check_num_m h, e] using hp i⟩

private noncomputable def apart_m (c d : code_m) : OpenFormula signature_m [.num] :=
  let Δ : SortContext signature_m := [.num,.num,.num,.num]
  let x : Term signature_m [] Δ .num := .fvar (.there (.there .here))
  let y : Term signature_m [] Δ .num := .fvar (.there .here)
  let z : Term signature_m [] Δ .num := .fvar .here
  let b : Term signature_m [] Δ .num := .fvar (.there (.there (.there .here)))
  let φ := Formula.imp (lt_m x b) (.imp (lt_m y b) (.imp (lt_m z b) (.neg (.conj (check_m c x y) (check_m d x z)))))
  ((φ.forallFreeTop sort_m.num).forallFreeTop sort_m.num).forallFreeTop sort_m.num

private theorem apart_sat_m (c d : code_m) (b : num_l A) :
    (apart_m c d).satisfies (Env.empty.pushFree b) ↔
      ∀ x y z : num_l A, lt_l x b → lt_l y b → lt_l z b → ¬ (check_d c x y ∧ check_d d x z) := by
  simp only [apart_m, Formula.satisfies_forallFreeTop, Formula.satisfies, lt_sat_m, check_sat_m, Term.eval]
  rfl

private noncomputable def accepts_m (c : code_m) : OpenFormula signature_m [.num,.num] :=
  (Formula.conj (lt_m (.fvar .here) (.fvar (.there (.there .here))))
    (check_m c (.fvar (.there .here)) (.fvar .here))).existsFreeTop sort_m.num

private theorem accepts_sat_m (c : code_m) (b x : num_l A) :
    (accepts_m c).satisfies ((Env.empty.pushFree b).pushFree x) ↔
      ∃ t : num_l A, lt_l t b ∧ check_d c x t := by
  simp only [accepts_m, Formula.satisfies_existsFreeTop, Formula.satisfies, lt_sat_m, check_sat_m, Term.eval]
  rfl

/-- 正反证书在每个标准有限区间内互斥。溢流给出同一个界，同时保留所有标准证书。 -/
theorem std_rep_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (non : ∃ b : num_l A, ¬ Numeral.Std_d b) {P : Nat → Prop}
    (pos : Ce_d P) (neg : Ce_d (fun i => ¬ P i)) :
    ∃ (b : num_l A) (φ : OpenFormula signature_m [.num,.num]),
      ∀ i, φ.satisfies ((Env.empty.pushFree b).pushFree (N i)) ↔ P i := by
  classical
  obtain_dep ⟨c,left⟩ := std_check_m h pos
  obtain_dep ⟨d,right⟩ := std_check_m h neg
  -- 界为标准数码时，输入和两份证书也只能是标准数码。
  have finite (k : Nat) : (apart_m c d).satisfies (Env.empty.pushFree (N k)) := by
    apply (apart_sat_m c d (N k)).mpr
    intro x y z hx hy hz ⟨hc,hd⟩
    obtain_dep ⟨i,ex⟩ := (Numeral.lt_value_m h k).mp hx
    obtain_dep ⟨j,ey⟩ := (Numeral.lt_value_m h k).mp hy
    obtain_dep ⟨l,ez⟩ := (Numeral.lt_value_m h k).mp hz
    exact (right i.val).mpr ⟨l.val, ez ▸ (ex ▸ hd)⟩ ((left i.val).mpr ⟨j.val, ey ▸ (ex ▸ hc)⟩)
  obtain_dep ⟨b,nb,hb⟩ := overspill_m h (non.imp (fun _ nh i e => nh ⟨i,e⟩)) (apart_m c d) Env.empty finite
  -- 非标准界以下保留了所有标准证书。若其下出现另一种证书，便违反互斥性。
  have below (i : Nat) : lt_l (N i) b := Numeral.lt_nonstd_m h (fun ⟨j,e⟩ => nb j e) i
  refine ⟨b, accepts_m c, fun i => (accepts_sat_m c b (N i)).trans ⟨?_, ?_⟩⟩
  · rintro ⟨t,ht,hc⟩
    apply Classical.byContradiction
    intro np
    obtain_dep ⟨j,hd⟩ := (right i).mp np
    exact (apart_sat_m c d b).mp hb (N i) t (N j) (below i) ht (below j) ⟨hc,hd⟩
  · intro hi
    obtain_dep ⟨j,hc⟩ := (left i).mp hi
    exact ⟨N j,below j,hc⟩

/-- 存在一份左侧证书，并且编号不大于它的证书都不被右侧接受。 -/
private noncomputable def compare_m (c d : code_m) : OpenFormula signature_m [.num] :=
  let earlier : OpenFormula signature_m [.num,.num,.num] :=
    .imp (le_m (.fvar .here) (.fvar (.there .here)))
      (.neg (check_m d (.fvar (.there (.there .here))) (.fvar .here)))
  (Formula.conj (check_m c (.fvar (.there .here)) (.fvar .here))
    (earlier.forallFreeTop sort_m.num)).existsFreeTop sort_m.num

private theorem compare_sat_m (c d : code_m) (x : num_l A) :
    (compare_m c d).satisfies (Env.empty.pushFree x) ↔
      ∃ t : num_l A, check_d c x t ∧ ∀ s, le_l s t → ¬ check_d d x s := by
  simp only [compare_m, Formula.satisfies_existsFreeTop, Formula.satisfies_forallFreeTop,
    Formula.satisfies, check_sat_m, le_sat_m, Term.eval]
  rfl

/-- 比较两边的证书。恰有一边在宿主接受时，标准输入上的模型判断也选择那一边。 -/
theorem std_compare_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    {P Q : Nat → Prop} (p : Ce_d P) (q : Ce_d Q) :
    ∃ (φ : OpenFormula signature_m [.num]), ∀ i,
      (P i → ¬ Q i → φ.satisfies (Env.empty.pushFree (N i))) ∧
      (Q i → ¬ P i → ¬ φ.satisfies (Env.empty.pushFree (N i))) := by
  obtain_dep ⟨c,hc⟩ := std_check_m h p
  obtain_dep ⟨d,hd⟩ := std_check_m h q
  refine ⟨compare_m c d, fun i => ⟨?_, ?_⟩⟩
  · intro pi nq
    obtain_dep ⟨t,ht⟩ := (hc i).mp pi
    refine (compare_sat_m c d (N i)).mpr ⟨N t, ht, fun s hs hds => ?_⟩
    obtain_dep ⟨j,e⟩ := (Numeral.le_value_m h t).mp hs
    exact nq ((hd i).mpr ⟨j.val, e ▸ hds⟩)
  · intro qi np v
    obtain_dep ⟨s,hs⟩ := (hd i).mp qi
    obtain_dep ⟨t,ht,stop⟩ := (compare_sat_m c d (N i)).mp v
    rcases le_total_m (PA.delta_models_m h) t (N s) with e | e
    · obtain_dep ⟨j,e⟩ := (Numeral.le_value_m h s).mp e
      exact np ((hc i).mpr ⟨j.val,e ▸ ht⟩)
    · exact stop (N s) e hs

end YesMetaZFC.Model.Arithmetic.PA.StdRecursive
end _merged_0_StdRecursive

section _merged_1_Tennenbaum
/-! # Tennenbaum 定理的加法形式 -/
namespace YesMetaZFC.Model.Arithmetic.PA
open Logic FirstOrder Logic.Arithmetic
open Logic.Arithmetic.NatPairing
open Logic.Arithmetic.PrimitiveRecursive (fst_l snd_l fst_pair_l snd_pair_l primitive_l run_l)
open Logic.Arithmetic.Recursive (Ce_d Rec_d Search_d)
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}
local_alias "N" => Numeral.value_l (ℳ := A)

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 外部编号和模型点互逆。可计算性在编号后的算术运算上表述。 -/
structure presentation_m (A : Structure.{0,0,0,u} signature_m) where
  val_l : Nat → num_l A
  idx_l : num_l A → Nat
  val_idx_l : ∀ a, val_l (idx_l a) = a
  idx_val_l : ∀ n, idx_l (val_l n) = n

namespace presentation_m

noncomputable def add_l (e : presentation_m A) (x : Nat) : Nat :=
  e.idx_l (Arithmetic.add_l (e.val_l (fst_l x)) (e.val_l (snd_l x)))

private theorem add_val_m (e : presentation_m A) (i j : Nat) :
    e.val_l (e.add_l (pair_l i j)) = Arithmetic.add_l (e.val_l i) (e.val_l j) := by
  simp only [add_l, fst_pair_l, snd_pair_l, e.val_idx_l]

private noncomputable def sum_l (e : presentation_m A) (q k : Nat) : Nat :=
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

private noncomputable def num_code_l (e : presentation_m A) (r : Nat) : Nat := sum_l e (e.idx_l (N 1)) r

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
  obtain_dep ⟨b,φ,hφ⟩ := StdRecursive.std_rep_m h non pos neg
  obtain_dep ⟨a,ha⟩ := StdBit.std_trace_m h non φ (Env.empty.pushFree b)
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
end _merged_1_Tennenbaum
