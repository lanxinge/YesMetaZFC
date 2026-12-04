import YesMetaZFC.Model.Arithmetic.ACA0.Parameters

/-! # 集参数消去的真值引理

固定集参数的一阶定义后，同一公式对所有数量词赋值同时保持真值。
这个结论仅使用算术签名，在应用集合归纳之前不需要 PA 公理。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0
open Logic FirstOrder Logic.Arithmetic.ACA0 Logic.Arithmetic.ACA0.Params_m
set_option autoImplicit false
universe u
local notation "σ" => Logic.Arithmetic.signature_m
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.sort_m.num
local notation "N₂" => Logic.Arithmetic.Z2.sort_m.num
variable {ℳ : Structure.{0,0,0,u} σ} {Γ Δ : SortContext τ} {P : SortContext σ}

theorem term_eval_m (η : Env ℳ [] P) (b : Params_m Γ P) (f : Params_m Δ P) :
    ∀ {s} (t : Term τ Γ Δ s), eval_m η (term_m b f t) = t.eval (env_m η b f)
  | _, .bvar _ | _, .fvar _ | _, .app Logic.Arithmetic.func_m.zero .nil => rfl
  | _, .app Logic.Arithmetic.func_m.succ (.cons t .nil) =>
    congrArg (succ_l (ℳ := ℳ)) (term_eval_m η b f t)
  | _, .app Logic.Arithmetic.func_m.add (.cons t (.cons v .nil)) =>
    congr (congrArg (add_l (ℳ := ℳ)) (term_eval_m η b f t)) (term_eval_m η b f v)
  | _, .app Logic.Arithmetic.func_m.mul (.cons t (.cons v .nil)) =>
    congr (congrArg (mul_l (ℳ := ℳ)) (term_eval_m η b f t)) (term_eval_m η b f v)

private theorem eq_sat_m (η : Env ℳ [] P) : ∀ {s} (a b : Expr_m P s),
    (eq_m a b).satisfies η ↔ eval_m η a = eval_m η b
  | .num, _, _ => Iff.rfl
  | .set, φ, ψ => by
    rw [eq_m, Formula.satisfies_forallFreeTop]
    constructor
    · intro h
      exact Subtype.ext (funext (fun n => propext (h n)))
    · intro h n
      exact Iff.of_eq (congrArg (fun X : {X // Def_d ℳ X} => X.val n) h)

private theorem env_bound_m (η : Env ℳ [] P) (b : Params_m Γ P) (f : Params_m Δ P)
    (n : num_l ℳ) : env_m (η.pushFree n) (lift_m b) (wk_m f) =
      (env_m η b f).pushBound (show (expansion_l ℳ).Carrier N₂ from n) := by
  apply Env.ext
  · intro s v
    cases v with
    | here => rfl
    | there v => exact eval_wk_m η n b v
  · intro s v; exact eval_wk_m η n f v

theorem formula_sat_m {Γ Δ : SortContext τ} {P : SortContext σ}
    (η : Env ℳ [] P) (b : Params_m Γ P) (f : Params_m Δ P)
    (φ : Formula τ Γ Δ) (h : arith_m φ) :
    (formula_m b f φ h).satisfies η ↔ φ.satisfies (env_m η b f) := by
  match φ, h with
  | .falsum, _ | .truth, _ => exact Iff.rfl
  | .rel .mem (.cons t (.cons X .nil)), _ =>
    rw [formula_m, Formula.satisfies_instantiateFreeTop]
    change (eval_m η (term_m b f X)).val (eval_m η (term_m b f t)) ↔
      (X.eval (env_m η b f)).val (t.eval (env_m η b f))
    rw [term_eval_m, term_eval_m]
  | .equal t v, _ =>
    rw [formula_m, eq_sat_m, term_eval_m, term_eval_m]
    rfl
  | .neg φ, h => exact not_congr (formula_sat_m η b f φ h)
  | .conj φ ψ, h =>
    exact and_congr (formula_sat_m η b f φ (Bool.and_eq_true_iff.mp h).1)
      (formula_sat_m η b f ψ (Bool.and_eq_true_iff.mp h).2)
  | .disj φ ψ, h =>
    exact or_congr (formula_sat_m η b f φ (Bool.and_eq_true_iff.mp h).1)
      (formula_sat_m η b f ψ (Bool.and_eq_true_iff.mp h).2)
  | .imp φ ψ, h =>
    exact imp_congr (formula_sat_m η b f φ (Bool.and_eq_true_iff.mp h).1)
      (formula_sat_m η b f ψ (Bool.and_eq_true_iff.mp h).2)
  | .iff φ ψ, h =>
    exact iff_congr (formula_sat_m η b f φ (Bool.and_eq_true_iff.mp h).1)
      (formula_sat_m η b f ψ (Bool.and_eq_true_iff.mp h).2)
  | .forallE .num φ, h =>
    rw [formula_m, Formula.satisfies_forallFreeTop]
    apply forall_congr'
    intro n
    exact (formula_sat_m (η.pushFree n) (lift_m b) (wk_m f) φ h).trans
      (Iff.of_eq (congrArg (fun a => φ.satisfies a) (env_bound_m η b f n)))
  | .existsE .num φ, h =>
    rw [formula_m, Formula.satisfies_existsFreeTop]
    apply exists_congr
    intro n
    exact (formula_sat_m (η.pushFree n) (lift_m b) (wk_m f) φ h).trans
      (Iff.of_eq (congrArg (fun a => φ.satisfies a) (env_bound_m η b f n)))
  | .forallE .set _, h | .existsE .set _, h => exact nomatch h

/-- 每个带混合参数的算术截面，仍是原数域中带有限参数的一阶可定义集合。 -/
theorem section_def_m (φ : OpenFormula τ (.num :: Δ)) (h : arith_m φ)
    (ν : Env (expansion_l ℳ) [] Δ) :
    Def_d ℳ (fun n : (expansion_l ℳ).Carrier N₂ => φ.satisfies (ν.pushFree n)) := by
  obtain ⟨P, η, f, hf⟩ := params_exist_m ν.freeVal
  let b : Params_m [] (N :: P) := fun v => nomatch v
  refine ⟨P, formula_m b (lift_m f) φ h, η, ?_⟩
  intro n
  rw [formula_sat_m]
  apply Iff.of_eq
  apply congrArg (fun a => φ.satisfies a)
  apply Env.ext
  · intro s v; cases v
  · intro s v
    cases v with
    | here => rfl
    | there v => exact ((eval_wk_m η n f v).trans (hf v)).symm

end YesMetaZFC.Model.Arithmetic.ACA0
