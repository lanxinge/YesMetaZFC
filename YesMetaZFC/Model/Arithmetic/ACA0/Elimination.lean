import YesMetaZFC.Logic.Arithmetic.ACA0.Elimination
import YesMetaZFC.Model.Arithmetic.PA.Induction
import YesMetaZFC.Model.Arithmetic.Z2.SetDomain
import YesMetaZFC.Model.FirstOrder.Parameters

section _merged_0_Parameters
/-! # 算术结构的可定义子集和有限参数

一个子集的定义见证保存在命题中。外延相同的两种定义表示同一集合，
而合并有限个参数时只须在存在性证明中打开各自的见证。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0
open Logic FirstOrder Logic.Arithmetic.ACA0 Logic.Arithmetic.ACA0.Params_m
set_option autoImplicit false
universe u
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.sort_m.num
variable {ℳ : Structure.{0,0,0,u} σ}

noncomputable def Def_d (ℳ : Structure.{0,0,0,u} σ) (X : num_l ℳ → Prop) : Prop :=
  ∃ (P : SortContext σ) (φ : OpenFormula σ (N :: P)) (η : Env ℳ [] P),
    ∀ n, X n ↔ φ.satisfies (η.pushFree n)

/-- 数域沿用原结构，集域取全部带有限数参数的一阶可定义子集。 -/
noncomputable def expansion_l (ℳ : Structure.{0,0,0,u} σ) : Structure.{0,0,0,u} τ :=
  Z2.set_structure_l ℳ (Def_d ℳ) ⟨⟨fun _ => False, List.nil, .falsum, Env.empty, fun _ => Iff.rfl⟩⟩

variable {P Q : SortContext σ} {Γ Δ : SortContext τ}

noncomputable def eval_m (η : Env ℳ [] P) : {s : Logic.Arithmetic.Z2.sort_m} →
    Expr_m P s → (expansion_l ℳ).Carrier s
  | .num, t => t.eval η
  | .set, φ => ⟨fun n => φ.satisfies (η.pushFree n), P, φ, η, fun _ => Iff.rfl⟩

noncomputable def env_m (η : Env ℳ [] P) (b : Params_m Γ P) (f : Params_m Δ P) :
    Env (expansion_l ℳ) Γ Δ where
  boundVal v := eval_m η (b v)
  freeVal v := eval_m η (f v)

theorem eval_rename_m (r : VariableRenaming P Q) (η : Env ℳ [] P) (ν : Env ℳ [] Q)
    (h : ∀ {s} (v : Variable P s), ν.freeVal (r v) = η.freeVal v) :
    ∀ {s} (e : Expr_m P s), eval_m ν (rename_m r e) = eval_m η e
  | .num, t => Env.term_rename_m r η ν h t
  | .set, φ => Subtype.ext (funext (fun n => propext (Env.predicate_rename_m r η ν h φ n)))

theorem eval_wk_m (η : Env ℳ [] P) (n : num_l ℳ) (b : Params_m Γ P)
    {s} (v : Variable Γ s) : eval_m (η.pushFree n) (wk_m b v) = eval_m η (b v) :=
  eval_rename_m (VariableRenaming.weaken N) η (η.pushFree n) (fun _ => rfl) (b v)

/-- 整个混合赋值共用一组数参数，进入数量词以后仍可使用同一组定义。 -/
theorem params_exist_m {Δ : SortContext τ} (v : Assignment (expansion_l ℳ) Δ) :
    ∃ (P : SortContext σ) (η : Env ℳ [] P) (f : Params_m Δ P),
      ∀ {s} (i : Variable Δ s), eval_m η (f i) = v i := by
  induction Δ with
  | nil => exact ⟨List.nil, Env.empty, (fun i => nomatch i), fun i => nomatch i⟩
  | cons s Δ ih =>
    obtain_dep ⟨P, η, f, hf⟩ := ih (fun i => v (.there i))
    cases s with
    | num =>
      refine ⟨N :: P, η.pushFree (v .here), lift_m f, ?_⟩
      intro t i
      cases i with
      | here => rfl
      | there i => exact (eval_wk_m η _ f i).trans (hf i)
    | set =>
      obtain_dep ⟨Q, φ, ν, hφ⟩ := (v .here).property
      obtain_dep ⟨R, a, i, j, hi, hj⟩ := Env.merge_m η ν
      refine ⟨R, a, cons_m (s := .set) (rename_m (s := .set) j φ)
        (fun v => rename_m i (f v)), ?_⟩
      intro t k
      cases k with
      | here =>
        apply (eval_rename_m (s := .set) j ν a hj φ).trans
        exact Subtype.ext (funext (fun n => propext (hφ n).symm))
      | there k => exact (eval_rename_m i η a hi (f k)).trans (hf k)

end YesMetaZFC.Model.Arithmetic.ACA0
end _merged_0_Parameters

section _merged_1_Elimination
/-! # 集参数消去的真值引理

固定集参数的一阶定义后，同一公式对所有数量词赋值同时保持真值。
这个结论仅使用算术签名，在应用集合归纳之前不需要 PA 公理。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0
open Logic FirstOrder Logic.Arithmetic.ACA0 Logic.Arithmetic.ACA0.Params_m
set_option autoImplicit false
universe u
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.sort_m.num
local_alias "N₂" => Logic.Arithmetic.Z2.sort_m.num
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
  obtain_dep ⟨P, η, f, hf⟩ := params_exist_m ν.freeVal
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
end _merged_1_Elimination
