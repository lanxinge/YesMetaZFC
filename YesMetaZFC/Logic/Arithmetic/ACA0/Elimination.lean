import YesMetaZFC.Logic.Arithmetic.ACA0.Axioms
import YesMetaZFC.Logic.Arithmetic.Syntax

/-! # 算术公式的集参数消去

在同一有限数参数上下文中，以项表示数，以一个多出首个数变量的公式表示集。
每个数量词引入一格，其余表达式一起移位。因而整个量词范围共享原有参数。
-/
namespace YesMetaZFC.Logic.Arithmetic.ACA0
open FirstOrder
set_option autoImplicit false
local_alias "σ" => Arithmetic.signature_m
local_alias "τ" => Z2.signature_m
local_alias "N" => Arithmetic.sort_m.num

noncomputable abbrev Expr_m (P : SortContext σ) : Z2.sort_m → Type
  | .num => OpenTerm σ P N
  | .set => OpenFormula σ (N :: P)

noncomputable abbrev Params_m (Γ : SortContext τ) (P : SortContext σ) :=
  {s : Z2.sort_m} → Variable Γ s → Expr_m P s

namespace Params_m
variable {Γ : SortContext τ} {P Q : SortContext σ}

noncomputable def rename_m (r : VariableRenaming P Q) : {s : Z2.sort_m} → Expr_m P s → Expr_m Q s
  | .num, t => t.rename (.map VariableRenaming.id r)
  | .set, φ => φ.renameFree (VariableRenaming.lift r)

noncomputable def wk_m (b : Params_m Γ P) : Params_m Γ (N :: P) :=
  fun v => rename_m (VariableRenaming.weaken N) (b v)

noncomputable def cons_m {s : Z2.sort_m} (e : Expr_m P s) (b : Params_m Γ P) : Params_m (s :: Γ) P
  | _, .here => e
  | _, .there v => b v

noncomputable def lift_m (b : Params_m Γ P) : Params_m (.num :: Γ) (N :: P) :=
  cons_m (s := .num) (Term.fvar .here) (wk_m b)

end Params_m

open Params_m
variable {Γ Δ : SortContext τ} {P : SortContext σ}

noncomputable def term_m (b : Params_m Γ P) (f : Params_m Δ P) :
    {s : Z2.sort_m} → Term τ Γ Δ s → Expr_m P s
  | _, .bvar v => b v
  | _, .fvar v => f v
  | _, .app func_m.zero .nil => zero_m
  | _, .app func_m.succ (.cons t .nil) => succ_m (term_m b f t)
  | _, .app func_m.add (.cons t (.cons u .nil)) => add_m (term_m b f t) (term_m b f u)
  | _, .app func_m.mul (.cons t (.cons u .nil)) => mul_m (term_m b f t) (term_m b f u)

/-- 集相等在数域上逐点比较两个定义公式。 -/
noncomputable def eq_m : {s : Z2.sort_m} → Expr_m P s → Expr_m P s → OpenFormula σ P
  | .num, t, u => .equal t u
  | .set, φ, ψ => (Formula.iff φ ψ).forallFreeTop N

noncomputable def formula_m {Γ Δ : SortContext τ} {P : SortContext σ}
    (b : Params_m Γ P) (f : Params_m Δ P) (φ : Formula τ Γ Δ)
    (h : arith_m φ) : OpenFormula σ P :=
  match φ, h with
  | .falsum, _ => .falsum
  | .truth, _ => .truth
  | .rel .mem (.cons t (.cons X .nil)), _ => (term_m b f X).instantiateFreeTop (term_m b f t)
  | .equal t u, _ => eq_m (term_m b f t) (term_m b f u)
  | .neg φ, h => .neg (formula_m b f φ h)
  | .conj φ ψ, h => .conj (formula_m b f φ (Bool.and_eq_true_iff.mp h).1)
      (formula_m b f ψ (Bool.and_eq_true_iff.mp h).2)
  | .disj φ ψ, h => .disj (formula_m b f φ (Bool.and_eq_true_iff.mp h).1)
      (formula_m b f ψ (Bool.and_eq_true_iff.mp h).2)
  | .imp φ ψ, h => .imp (formula_m b f φ (Bool.and_eq_true_iff.mp h).1)
      (formula_m b f ψ (Bool.and_eq_true_iff.mp h).2)
  | .iff φ ψ, h => .iff (formula_m b f φ (Bool.and_eq_true_iff.mp h).1)
      (formula_m b f ψ (Bool.and_eq_true_iff.mp h).2)
  | .forallE .num φ, h => (formula_m (lift_m b) (wk_m f) φ h).forallFreeTop N
  | .existsE .num φ, h => (formula_m (lift_m b) (wk_m f) φ h).existsFreeTop N
  | .forallE .set _, h | .existsE .set _, h => nomatch h

end YesMetaZFC.Logic.Arithmetic.ACA0
