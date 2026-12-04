import YesMetaZFC.Logic.Arithmetic.RootCoding
import YesMetaZFC.Model.Arithmetic.PrimitiveRecursive.Numeral
import YesMetaZFC.Model.Arithmetic.PA.StdTrace

/-! # 模型数的标准幂根编码

幂的算术公式用内部乘法历史构造。把正标准数的幂根读回标准闭初段，就能使用宿主的有限编码。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.StdRoot
open Logic FirstOrder Logic.Arithmetic
open Logic.Arithmetic.RootCoding (degree_l degree_gt_l degree_prim_m finite_roots_m)
open Logic.Arithmetic.PrimitiveRecursive (code_m eval_l complete_m primitive_l)
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}
local notation "N" => Numeral.value_l (ℳ := A)

/-- 指数是宿主自然数；底数可以是模型中的任意点。 -/
def power_l (x : num_l A) : Nat → num_l A
  | 0 => N 1
  | k+1 => mul_l (power_l x k) x

def root_d (a : num_l A) (i : Nat) : Prop := ∃ x : num_l A, power_l x (degree_l i) = a

private def init_m : Logic.Arithmetic.History.binary_m := fun _ y => .equal (succ_m zero_m) y
private def step_m : Logic.Arithmetic.History.quaternary_m := fun x _ y z => .equal (mul_m y x) z

private abbrev hist_d (x k y : num_l A) : Prop :=
  History.graph_l (fun _ a => N 1 = a) (fun x _ a d => mul_l a x = d) x k y

private def root_m (c : code_m) {Γ Δ : SortContext signature_m}
    (i a : Term signature_m Γ Δ .num) : Formula signature_m Γ Δ :=
  .existsE .num (.conj
    (Logic.Arithmetic.PrimitiveRecursive.graph_m c (i.weakenBound sort_m.num) (.bvar .here))
    (.existsE .num (Logic.Arithmetic.History.graph_m init_m step_m (.bvar .here) (.bvar (.there .here))
      ((a.weakenBound sort_m.num).weakenBound sort_m.num))))

private theorem hist_sat_m {Γ Δ : SortContext signature_m} (ρ : Env A Γ Δ)
    (x k y : Term signature_m Γ Δ .num) :
    (Logic.Arithmetic.History.graph_m init_m step_m x k y).satisfies ρ ↔ hist_d (x.eval ρ) (k.eval ρ) (y.eval ρ) :=
  History.graph_sat_m init_m step_m _ _ (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ => Iff.rfl) ρ x k y

variable (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
include h

private theorem hist_std_m (x y : num_l A) (k : Nat) : hist_d x (N k) y ↔ power_l x k = y := by
  have ex (j : Nat) : hist_d x (N j) (power_l x j) := by
    induction j with
    | zero => exact History.zero_m _ _ h rfl
    | succ j ih => exact History.step_m _ _ h ih rfl
  refine ⟨fun w => History.unique_m h (fun _ _ _ a b => a.symm.trans b)
    (fun _ _ _ _ _ a b => a.symm.trans b) (ex k) w, ?_⟩
  intro e
  exact e ▸ ex k

private theorem root_sat_m (c : code_m) (hc : ∀ n, eval_l c n = degree_l n)
    {Γ Δ : SortContext signature_m} (ρ : Env A Γ Δ) (i a : Term signature_m Γ Δ .num)
    (n : Nat) (e : i.eval ρ = N n) : (root_m c i a).satisfies ρ ↔ root_d (a.eval ρ) n := by
  have s : (root_m c i a).satisfies ρ ↔ ∃ k : num_l A, PrimitiveRecursive.relation_l c (i.eval ρ) k ∧
      ∃ x : num_l A, hist_d x k (a.eval ρ) := by
    simp only [root_m, Formula.satisfies, PrimitiveRecursive.graph_sat_m, hist_sat_m, Term.eval_weakenBound, Term.eval]
    rfl
  rw [s, e]
  simp only [PrimitiveRecursive.numeral_iff_m h, hc]
  constructor
  · rintro ⟨k,rfl,x,hx⟩
    exact ⟨x,(hist_std_m h x _ _).mp hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨_,rfl,x,(hist_std_m h x _ _).mpr hx⟩

private theorem power_num_m (x k : Nat) : power_l (N x) k = N (x^k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [power_l, ih, Numeral.mul_m (PA.q_models_m h), Nat.pow_succ]

private theorem le_power_m (x : num_l A) {k : Nat} (p : 0 < k) (nz : power_l x k ≠ zero_l A) :
    le_l x (power_l x k) := by
  cases k with
  | zero => exact (Nat.lt_irrefl _ p).elim
  | succ k =>
    have n : power_l x k ≠ zero_l A := fun e => nz (by rw [power_l,e,zero_mul_m (PA.qf_models_m h)])
    have t := mul_le_mul_right_m (PA.qf_models_m h) x (zero_lt_m (PA.qf_models_m h) n)
    rw [one_mul_m (PA.qf_models_m h)] at t
    exact t

/-- 正的标准数的任一正次数幂根都在标准闭初段内。 -/
private theorem numeral_root_m (a i : Nat) (ha : 0 < a) : root_d (N a) i ↔ ∃ x : Nat, x^(degree_l i) = a := by
  constructor
  · rintro ⟨x,hx⟩
    have p := Nat.lt_trans Nat.zero_lt_one (degree_gt_l i)
    have nz : power_l x (degree_l i) ≠ zero_l A := fun e =>
      Nat.ne_of_gt ha (Numeral.injective_m (PA.q_models_m h) (n := 0) (hx.symm.trans e))
    obtain ⟨j,e⟩ := (Numeral.le_value_m h a).mp (hx ▸ le_power_m h x p nz)
    exact ⟨j.val, Numeral.injective_m (PA.q_models_m h) ((power_num_m h j.val _).symm.trans (e ▸ hx))⟩
  · rintro ⟨x,e⟩
    exact ⟨N x,(power_num_m h x _).trans (congrArg N e)⟩

/-- 一个模型数的标准幂根关系可以记录任意带参数公式的标准迹。 -/
theorem std_trace_m (non : ∃ b : num_l A, ¬ Numeral.Std_d b)
    {Δ : SortContext signature_m} (φ : OpenFormula signature_m (.num :: Δ)) (ρ : Env A [] Δ) :
    ∃ a : num_l A, ∀ i : Nat, root_d a i ↔ φ.satisfies (ρ.pushFree (N i)) := by
  obtain ⟨c,hc⟩ := complete_m (degree_prim_m primitive_l.id_m)
  let β : OpenFormula signature_m [.num,.num] := root_m c (.fvar .here) (.fvar (.there .here))
  have read (a : num_l A) (i : Nat) : StdTrace.read_d β (N i) a ↔ root_d a i :=
    root_sat_m h c (congrFun hc) _ _ _ i rfl
  have finite (P : Nat → Prop) (n : Nat) : ∃ a, ∀ i < n, StdTrace.read_d β (N i) a ↔ P i := by
    obtain ⟨a,pa,ha⟩ := finite_roots_m P n
    exact ⟨N a, fun i hi => (read _ i).trans ((numeral_root_m h a i pa).trans (ha i hi))⟩
  obtain ⟨a,ha⟩ := StdTrace.code_m h non β finite φ ρ
  exact ⟨a, fun i => (read a i).symm.trans (ha i)⟩

end YesMetaZFC.Model.Arithmetic.PA.StdRoot
