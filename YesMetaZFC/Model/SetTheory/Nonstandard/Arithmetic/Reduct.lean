import YesMetaZFC.Model.SetTheory.Nonstandard.Arithmetic.Language
import YesMetaZFC.Model.ZFC.Pure.PureSourceArithmeticRecurrence
import YesMetaZFC.Model.Arithmetic.Structure

/-! # 内部 ω 的算术约化与逐公式真值 -/
namespace YesMetaZFC.Model.SetTheory.OmegaArithmetic
open Logic FirstOrder Logic.Arithmetic
open FirstOrder.FormalSystem.ProofT.ZFC (intrinsic_zfc_theory)
open FirstOrder.FormalSystem.ProofT.ZFC.PureFinalArithmetic (mem w z suc sum product)
open FirstOrder.FormalSystem.ProofT.ZFC.PureSourceInfinity (omega_closed)
open FirstOrder.FormalSystem.ProofT.ZFC.PureSourceArithmetic (specification)
open Automation.ModelClosure (valuesOfAssignment)
open Automation.RelationalTranslation (valuesAssignment)
set_option autoImplicit false
universe u
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "τ" => Nonlogical.BasicSetTheory.signature
variable {N : Structure.{0,0,0,u} τ}

noncomputable abbrev omega_l (N : Structure.{0,0,0,u} τ) := {x : N.Carrier .set // mem N x (w N)}

/-- 直接限制原结构给出的运算，闭性由实际内部递推保证。 -/
noncomputable def reduct_m (h : Theory.Models N intrinsic_zfc_theory) : Structure.{0,0,0,u} σ where
  Carrier _ := omega_l N
  nonempty _ := ⟨⟨z N, (omega_closed h).1⟩⟩
  funcInterp
    | .zero, _ => ⟨z N, (omega_closed h).1⟩
    | .succ, .cons a .nil => ⟨suc N a.val, (omega_closed h).2 a.val a.property⟩
    | .add, .cons a (.cons b .nil) =>
      ⟨sum N a.val b.val, (specification h .addition a.property b.property).1⟩
    | .mul, .cons a (.cons b .nil) =>
      ⟨product N a.val b.val, (specification h .multiplication a.property b.property).1⟩
  relInterp r := nomatch r

noncomputable def vals_m {Γ : SortContext σ} : Values (fun _ => omega_l N) Γ → Values N.Carrier (ctx_m Γ)
  | .nil => .nil
  | .cons a v => .cons a.val (vals_m v)

noncomputable def env_m {h : Theory.Models N intrinsic_zfc_theory} {Γ Δ : SortContext σ}
    (ρ : Env (reduct_m h) Γ Δ) : Env N (ctx_m Γ) (ctx_m Δ) where
  boundVal := valuesAssignment (vals_m (valuesOfAssignment ρ.boundVal))
  freeVal := valuesAssignment (vals_m (valuesOfAssignment ρ.freeVal))

private theorem val_m {h : Theory.Models N intrinsic_zfc_theory} {Γ : SortContext σ}
    (a : Assignment (reduct_m h) Γ) {s : sort_m} (v : Variable Γ s) :
    valuesAssignment (vals_m (valuesOfAssignment a)) (var_m v) = (a v).val := by
  induction v with
  | here => rfl
  | there v ih => exact ih _

private theorem env_bound_m {h : Theory.Models N intrinsic_zfc_theory} {Γ Δ : SortContext σ}
    (ρ : Env (reduct_m h) Γ Δ) (s : sort_m) (x : omega_l N) :
    env_m (ρ.pushBound (sort := s) x) = (env_m ρ).pushBound x.val := by
  apply Env.ext
  · intro t v; cases v <;> rfl
  · intro t v; rfl

mutual
theorem term_eval_m {h : Theory.Models N intrinsic_zfc_theory} {Γ Δ : SortContext σ}
    (ρ : Env (reduct_m h) Γ Δ) {s : sort_m} (t : Term σ Γ Δ s) :
    (term_m t).eval (env_m ρ) = (t.eval ρ).val := by
  match t with
  | .bvar v => exact val_m ρ.boundVal v
  | .fvar v => exact val_m ρ.freeVal v
  | .app f a =>
    have e := args_eval_m ρ a
    cases f <;> simp only [term_m, app_m, Term.eval] <;> rw [e]
    · cases a.eval ρ; rfl
    · cases a.eval ρ with | cons x v => cases v; rfl
    · cases a.eval ρ with | cons x v => cases v with | cons y v => cases v; rfl
    · cases a.eval ρ with | cons x v => cases v with | cons y v => cases v; rfl

theorem args_eval_m {h : Theory.Models N intrinsic_zfc_theory} {Γ Δ Θ : SortContext σ}
    (ρ : Env (reduct_m h) Γ Δ) (a : Arguments σ Γ Δ Θ) :
    (args_m a).eval (env_m ρ) = vals_m (a.eval ρ) := by
  match a with
  | .nil => rfl
  | .cons t a =>
    exact congr (congrArg (Values.cons (Carrier := N.Carrier) (sort := .set)) (term_eval_m ρ t))
      (args_eval_m ρ a)
end

/-- 保持带参数的全部公式，包括对非标准内部输入的量化。 -/
theorem form_sat_m {h : Theory.Models N intrinsic_zfc_theory} {Γ Δ : SortContext σ}
    (ρ : Env (reduct_m h) Γ Δ) (φ : Formula σ Γ Δ) :
    (form_m φ).satisfies (env_m ρ) ↔ φ.satisfies ρ := by
  match φ with
  | .falsum | .truth => exact Iff.rfl
  | .rel r _ => exact nomatch r
  | .equal a b =>
    simp only [form_m, Formula.satisfies, term_eval_m]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  | .neg a => exact not_congr (form_sat_m ρ a)
  | .conj a b => exact and_congr (form_sat_m ρ a) (form_sat_m ρ b)
  | .disj a b => exact or_congr (form_sat_m ρ a) (form_sat_m ρ b)
  | .imp a b => exact imp_congr (form_sat_m ρ a) (form_sat_m ρ b)
  | .iff a b => exact iff_congr (form_sat_m ρ a) (form_sat_m ρ b)
  | .forallE s a =>
    change (∀ x, ∀ hx : mem N x (w N), (form_m a).satisfies ((env_m ρ).pushBound x)) ↔
      ∀ x : omega_l N, a.satisfies (ρ.pushBound (sort := s) x)
    have e (x : omega_l N) := form_sat_m (ρ.pushBound (sort := s) x) a
    simp only [env_bound_m] at e
    exact ⟨fun t x => (e x).mp (t x.val x.property), fun t x p => (e ⟨x, p⟩).mpr (t ⟨x, p⟩)⟩
  | .existsE s a =>
    change (∃ x, mem N x (w N) ∧ (form_m a).satisfies ((env_m ρ).pushBound x)) ↔
      ∃ x : omega_l N, a.satisfies (ρ.pushBound (sort := s) x)
    have e (x : omega_l N) := form_sat_m (ρ.pushBound (sort := s) x) a
    simp only [env_bound_m] at e
    exact ⟨fun ⟨x, p, t⟩ => ⟨⟨x, p⟩, (e ⟨x, p⟩).mp t⟩,
      fun ⟨x, t⟩ => ⟨x.val, x.property, (e x).mpr t⟩⟩

end YesMetaZFC.Model.SetTheory.OmegaArithmetic
