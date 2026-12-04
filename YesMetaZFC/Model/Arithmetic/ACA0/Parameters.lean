import YesMetaZFC.Logic.Arithmetic.ACA0.Elimination
import YesMetaZFC.Model.Arithmetic.PA.Induction
import YesMetaZFC.Model.Arithmetic.Z2.SetDomain
import YesMetaZFC.Model.FirstOrder.Parameters

/-! # 算术结构的可定义子集和有限参数

一个子集的定义见证保存在命题中。外延相同的两种定义表示同一集合，
而合并有限个参数时只须在存在性证明中打开各自的见证。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0
open Logic FirstOrder Logic.Arithmetic.ACA0 Logic.Arithmetic.ACA0.Params_m
set_option autoImplicit false
universe u
local notation "σ" => Logic.Arithmetic.signature_m
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.sort_m.num
variable {ℳ : Structure.{0,0,0,u} σ}

def Def_d (ℳ : Structure.{0,0,0,u} σ) (X : num_l ℳ → Prop) : Prop :=
  ∃ (P : SortContext σ) (φ : OpenFormula σ (N :: P)) (η : Env ℳ [] P),
    ∀ n, X n ↔ φ.satisfies (η.pushFree n)

/-- 数域沿用原结构，集域取全部带有限数参数的一阶可定义子集。 -/
def expansion_l (ℳ : Structure.{0,0,0,u} σ) : Structure.{0,0,0,u} τ :=
  Z2.set_structure_l ℳ (Def_d ℳ) ⟨⟨fun _ => False, List.nil, .falsum, Env.empty, fun _ => Iff.rfl⟩⟩

variable {P Q : SortContext σ} {Γ Δ : SortContext τ}

def eval_m (η : Env ℳ [] P) : {s : Logic.Arithmetic.Z2.sort_m} →
    Expr_m P s → (expansion_l ℳ).Carrier s
  | .num, t => t.eval η
  | .set, φ => ⟨fun n => φ.satisfies (η.pushFree n), P, φ, η, fun _ => Iff.rfl⟩

def env_m (η : Env ℳ [] P) (b : Params_m Γ P) (f : Params_m Δ P) :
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
    obtain ⟨P, η, f, hf⟩ := ih (fun i => v (.there i))
    cases s with
    | num =>
      refine ⟨N :: P, η.pushFree (v .here), lift_m f, ?_⟩
      intro t i
      cases i with
      | here => rfl
      | there i => exact (eval_wk_m η _ f i).trans (hf i)
    | set =>
      obtain ⟨Q, φ, ν, hφ⟩ := (v .here).property
      obtain ⟨R, a, i, j, hi, hj⟩ := Env.merge_m η ν
      refine ⟨R, a, cons_m (s := .set) (rename_m (s := .set) j φ)
        (fun v => rename_m i (f v)), ?_⟩
      intro t k
      cases k with
      | here =>
        apply (eval_rename_m (s := .set) j ν a hj φ).trans
        exact Subtype.ext (funext (fun n => propext (hφ n).symm))
      | there k => exact (eval_rename_m i η a hi (f k)).trans (hf k)

end YesMetaZFC.Model.Arithmetic.ACA0
