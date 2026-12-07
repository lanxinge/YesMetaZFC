import Init.Data.Nat.Bitwise.Lemmas
import YesMetaZFC.Logic.Arithmetic.PrimitiveRecursive.Finite
import YesMetaZFC.Model.Arithmetic.PrimitiveRecursive.Numeral
import YesMetaZFC.Model.Arithmetic.PA.StdTrace

/-! # 模型数的标准位与可定义谓词的标准迹 -/
namespace YesMetaZFC.Model.Arithmetic.PA.StdBit
open Logic FirstOrder Logic.Arithmetic
open Logic.Arithmetic.PrimitiveRecursive (code_m eval_l complete_m primitive_l)
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}
local_alias "N" => Numeral.value_l (ℳ := A)

/-- 取固定标准模数的余数，商仍可在整个模型数域内。 -/
noncomputable def rem_d (a : num_l A) (i r : Nat) : Prop :=
  ∃ q, Division.graph_l a (N (2^(i+1))) q (N r)

/-- 余数位于标准模数的上半区时，第 i 位为 1。 -/
noncomputable def bit_d (a : num_l A) (i : Nat) : Prop := ∃ r, rem_d a i r ∧ 2^i ≤ r

variable (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
include h

theorem rem_exists_m (a : num_l A) (i : Nat) : ∃ r, rem_d a i r := by
  have hd : N (2^(i+1)) ≠ zero_l A := fun e =>
    Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2)) (Numeral.injective_m (PA.q_models_m h) (n := 0) e)
  obtain_dep ⟨q,r,hr⟩ := Division.exists_m h a (N (2^(i+1))) hd
  obtain_dep ⟨j,e⟩ := (Numeral.lt_value_m h _).mp hr.2
  exact ⟨j.val,q,e ▸ hr⟩

theorem rem_unique_m {a : num_l A} {i r s : Nat} (hr : rem_d a i r) (hs : rem_d a i s) : r = s := by
  obtain_dep ⟨_, hr⟩ := hr
  obtain_dep ⟨_, hs⟩ := hs
  exact Numeral.injective_m (PA.q_models_m h) (Division.unique_m h hr hs).2

theorem not_bit_m (a : num_l A) (i : Nat) : ¬ bit_d a i ↔ ∃ r, rem_d a i r ∧ r < 2^i := by
  constructor
  · intro n
    obtain_dep ⟨r,hr⟩ := rem_exists_m h a i
    exact ⟨r,hr,Nat.lt_of_not_ge (fun e => n ⟨r,hr,e⟩)⟩
  · rintro ⟨r,hr,lo⟩ ⟨s,hs,hi⟩
    exact Nat.not_le_of_gt lo ((rem_unique_m h hs hr) ▸ hi)

private theorem num_rem_m (a i : Nat) : rem_d (N a) i (a % 2^(i+1)) := by
  let d := 2^(i+1)
  refine ⟨N (a/d), ?_, (Numeral.lt_m h _ _).mpr (Nat.mod_lt _ (Nat.pow_pos (by decide)))⟩
  rw [Numeral.mul_m (PA.q_models_m h), Numeral.add_m (PA.q_models_m h), Nat.div_add_mod']

theorem numeral_bit_m (a i : Nat) : bit_d (N a) i ↔ a.testBit i = true := by
  have ht : (a % 2^(i+1)).testBit i = a.testBit i := by simp
  rw [← ht]
  constructor
  · rintro ⟨r,hr,lo⟩
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
      ((rem_unique_m h hr (num_rem_m h a i)) ▸ lo) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  · intro b
    exact ⟨_,num_rem_m h a i,Nat.ge_two_pow_of_testBit b⟩

noncomputable def bit_m (c : code_m) {Γ Δ : SortContext signature_m}
    (i a : Term signature_m Γ Δ .num) : Formula signature_m Γ Δ :=
  .existsE .num (.conj
    (Logic.Arithmetic.PrimitiveRecursive.graph_m c (i.weakenBound sort_m.num) (.bvar .here))
    (.existsE .num (.existsE .num (
      let p : Term signature_m (.num :: .num :: .num :: Γ) Δ .num := .bvar (.there (.there .here))
      .conj (Logic.Arithmetic.Division.graph_m
        (((a.weakenBound sort_m.num).weakenBound sort_m.num).weakenBound sort_m.num)
        (add_m p p) (.bvar (.there .here)) (.bvar .here)) (le_m p (.bvar .here))))))

noncomputable def read_l (c : code_m) (x a : num_l A) : Prop :=
  StdTrace.read_d (bit_m c (.fvar .here) (.fvar (.there .here))) x a

omit h in
theorem read_sat_m (c : code_m) {Γ Δ : SortContext signature_m} (ρ : Env A Γ Δ)
    (x a : Term signature_m Γ Δ .num) : (bit_m c x a).satisfies ρ ↔ read_l c (x.eval ρ) (a.eval ρ) := by
  simp only [bit_m,read_l,StdTrace.read_d,Formula.satisfies,PrimitiveRecursive.graph_sat_m,
    Division.graph_sat_m,le_sat_m,Term.eval_weakenBound]
  rfl

theorem bit_sat_m (c : code_m) (hc : ∀ i, eval_l c i = 2^i)
    {Γ Δ : SortContext signature_m} (ρ : Env A Γ Δ) (x a : Term signature_m Γ Δ .num)
    (i : Nat) (e : x.eval ρ = N i) : (bit_m c x a).satisfies ρ ↔ bit_d (a.eval ρ) i := by
  have s : (bit_m c x a).satisfies ρ ↔ ∃ p, PrimitiveRecursive.relation_l c (x.eval ρ) p ∧
      ∃ q r, Division.graph_l (a.eval ρ) (add_l p p) q r ∧ le_l p r := by
    simp only [bit_m, Formula.satisfies, PrimitiveRecursive.graph_sat_m, Division.graph_sat_m,
      le_sat_m, Term.eval_weakenBound, add_m, Term.eval, Arguments.eval]
    rfl
  have d : add_l (N (2^i)) (N (2^i)) = N (2^(i+1)) := by
    rw [Numeral.add_m (PA.q_models_m h), Nat.pow_succ, Nat.mul_two]
  have le (r : Nat) : le_l (N (2^i)) (N r) ↔ 2^i ≤ r := by
    refine ⟨fun h₀ => Nat.le_of_not_gt (fun t =>
      not_lt_of_le_m (PA.qf_models_m h) h₀ ((Numeral.lt_m h r (2^i)).mpr t)), Numeral.le_of_le_m h⟩
  rw [s, e]
  simp only [PrimitiveRecursive.numeral_iff_m h, hc]
  constructor
  · rintro ⟨p,rfl,q,r,hr,hl⟩
    rw [d] at hr
    obtain_dep ⟨j,e⟩ := (Numeral.lt_value_m h _).mp hr.2
    exact ⟨j.val,⟨q,e ▸ hr⟩,(le j.val).mp (e ▸ hl)⟩
  · rintro ⟨r,⟨q,hr⟩,hl⟩
    exact_pack ⟨_,rfl,q,N r,d.symm ▸ hr,(le r).mpr hl⟩

theorem read_numeral_m (c : code_m) (hc : ∀ i, eval_l c i = 2^i) (a : num_l A) (i : Nat) :
    read_l c (N i) a ↔ bit_d a i :=
  bit_sat_m h c hc ((Env.empty.pushFree a).pushFree (N i)) (.fvar .here) (.fvar (.there .here)) i rfl

omit h in
/-- 宿主自然数实现每个有限位串。归纳时只改变最高位。 -/
theorem pack_bits_m (P : Nat → Prop) (n : Nat) :
    ∃ a, a < 2^n ∧ ∀ i < n, a.testBit i = true ↔ P i := by
  classical
  induction n with
  | zero => exact ⟨0, by decide, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain_dep ⟨a,ha,hs⟩ := ih
    have f : a.testBit n = false := Nat.testBit_lt_two_pow ha
    by_cases pn : P n
    · refine ⟨2^n+a, by rw [Nat.pow_succ, Nat.mul_two]; omega, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · rw [Nat.testBit_two_pow_add_gt lt]; exact hs i lt
      · simp [Nat.testBit_two_pow_add_eq, f, pn]
    · have e : 2^n < 2^(n+1) := by
        rw [Nat.pow_succ, Nat.mul_two]
        exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
      refine ⟨a, Nat.lt_trans ha e, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact hs i lt
      · simp [f, pn]

/-- 任意带参数算术公式的所有标准真值，由同一个模型数的标准位记录。 -/
theorem std_trace_m (non : ∃ b : num_l A, ¬ Numeral.Std_d b)
    {Δ : SortContext signature_m} (φ : OpenFormula signature_m (.num :: Δ)) (ρ : Env A [] Δ) :
    ∃ a : num_l A, ∀ i : Nat, bit_d a i ↔ φ.satisfies (ρ.pushFree (N i)) := by
  obtain_dep ⟨c, hc⟩ := complete_m (primitive_l.pow_two_m primitive_l.id_m)
  let β : OpenFormula signature_m [.num,.num] := bit_m c (.fvar .here) (.fvar (.there .here))
  have read (a : num_l A) (i : Nat) : StdTrace.read_d β (N i) a ↔ bit_d a i :=
    bit_sat_m h c (congrFun hc) _ _ _ i rfl
  have finite (P : Nat → Prop) (n : Nat) : ∃ a, ∀ i < n, StdTrace.read_d β (N i) a ↔ P i := by
    obtain_dep ⟨a,_,ha⟩ := pack_bits_m P n
    exact ⟨N a, fun i hi => (read _ i).trans ((numeral_bit_m h a i).trans (ha i hi))⟩
  obtain_dep ⟨a,ha⟩ := StdTrace.code_m h non β finite φ ρ
  exact ⟨a, fun i => (read a i).symm.trans (ha i)⟩

end YesMetaZFC.Model.Arithmetic.PA.StdBit
