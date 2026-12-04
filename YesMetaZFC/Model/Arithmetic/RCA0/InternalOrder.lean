import YesMetaZFC.Model.Arithmetic.ISigma1.Reduct
import YesMetaZFC.Model.Arithmetic.PA.LinearOrder
import YesMetaZFC.Model.Arithmetic.Z2.Comprehension
import YesMetaZFC.Model.Arithmetic.Z2.Order

/-! # 含非标准数的有界量词与内部有限初段 -/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Internal
open Logic FirstOrder Logic.Arithmetic.RCA0
set_option autoImplicit false
universe u
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
variable {L : Structure.{0,0,0,u} τ} {Γ Δ : SortContext τ}
local notation "M" => Z2.reduct_m L
local notation "D" => Z2.num_l L

theorem all_m (η : Env L Γ Δ) (t : Term τ Γ Δ N) (φ : Formula τ (N :: Γ) Δ) :
    (all_lt_m t φ).satisfies η ↔ ∀ i : D, Z2.lt_l i (t.eval η) → φ.satisfies (η.pushBound i) := by
  simp only [all_lt_m, Formula.satisfies, Z2.lt_sat_m, Term.eval_weakenBound]
  rfl

theorem ex_m (η : Env L Γ Δ) (t : Term τ Γ Δ N) (φ : Formula τ (N :: Γ) Δ) :
    (ex_lt_m t φ).satisfies η ↔ ∃ i : D, Z2.lt_l i (t.eval η) ∧ φ.satisfies (η.pushBound i) := by
  simp only [ex_lt_m, Formula.satisfies, Z2.lt_sat_m, Term.eval_weakenBound]
  rfl

theorem induct_m {F : ParamInd.Class_m} (h : Theory.Models L (ParamInd.fragment_m F)) (φ : OpenFormula τ (N :: Δ)) (hφ : F φ)
    (η : Env L [] Δ) (P : D → Prop) (eq : ∀ n, φ.satisfies (η.pushFree n) ↔ P n)
    (zero : P (Z2.zero_l L)) (step : ∀ n, P n → P (Z2.succ_l n)) : ∀ n, P n := by
  have rule := (Automation.ModelClosure.forall_close_iff _).mp (h _ (.induction φ hφ)) η
  have all := (Z2.induction_sat_m φ η).mp rule ⟨(eq _).mpr zero, fun n hp => (eq _).mpr (step n ((eq n).mp hp))⟩
  exact fun n => (eq n).mp (all n)

theorem qf_m (h : Theory.Models L ParamInd.theory_m) : Theory.Models M Logic.Arithmetic.Fragment.qf_m :=
  ISigma1.qf_m (ISigma1.delta_m (ISigma1.reduct_m h))

theorem no_lt_zero_m (hO : Theory.Models M Logic.Arithmetic.Fragment.qf_m) (i : D) : ¬ Z2.lt_l i (Z2.zero_l L) := by
  rintro ⟨d, hd⟩
  exact Q.nonzero_m (Fragment.robinson_m hO) i (PA.add_eq_zero_left_m hO hd)

theorem succ_cases_m (hO : Theory.Models M Logic.Arithmetic.Fragment.qf_m) {i n : D} (hi : Z2.lt_l i (Z2.succ_l n)) :
    i=n ∨ Z2.lt_l i n := PA.le_cases_m hO ((PA.lt_succ_m hO).mp hi)

theorem common_m (hO : Theory.Models M Logic.Arithmetic.Fragment.qf_m) (a b : D) :
    ∃ c : D, Z2.le_l a c ∧ Z2.le_l b c :=
  ⟨add_l (ℳ := M) a b, ⟨b, rfl⟩, ⟨a, PA.add_comm_m hO _ _⟩⟩

/-- b+(y+1) 同时不小于旧界 b 且严格超过新见证 y。 -/
theorem bound_m (hO : Theory.Models M Logic.Arithmetic.Fragment.qf_m) (b y : D) :
    ∃ c : D, Z2.le_l b c ∧ Z2.lt_l y c :=
  ⟨add_l (ℳ := M) b (succ_l y), ⟨succ_l y, rfl⟩, ⟨b, PA.add_comm_m hO _ _⟩⟩

end YesMetaZFC.Model.Arithmetic.RCA0.Internal
