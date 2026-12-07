import YesMetaZFC.Model.Boolean.Algebra
import YesMetaZFC.Model.Semantics.Substitution

/-! # 任意签名上的布尔值语义

等号与关系都由结构给出布尔值。顶值原子结构复用原项和环境算法；
布尔联结词与量词由公共 `Sem_algebra.fm` 解释，可靠性另由规则证书证明。
-/

namespace YesMetaZFC.Model.Boolean
open Logic Logic.FirstOrder
universe u v w x y

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
structure BV_str (σ : Signature.{u, v, w}) (B : Type y) where
  Carrier : σ.SortSymbol → Type (max u x)
  nonempty : ∀ s, Nonempty (Carrier s)
  funcInterp : (a : σ.FuncSymbol) → Values Carrier (σ.funcDomain a) → Carrier (σ.funcCodomain a)
  eqv : ∀ {s}, Carrier s → Carrier s → B
  relv : (r : σ.RelSymbol) → Values Carrier (σ.relDomain r) → B

namespace BV_str
variable {σ : Signature.{u, v, w}} {B : Type y}

/-- 顶值原子解释；这里不宣称它保持布尔复合公式或模型性。 -/
noncomputable abbrev top_structure (𝔹 : BA_alg B) (ℳ : BV_str.{u, v, w, x, y} σ B) :
    Structure.{u, v, w, x} σ where
  Carrier := ℳ.Carrier
  nonempty := ℳ.nonempty
  funcInterp := ℳ.funcInterp
  relInterp r xs := 𝔹.le 𝔹.top (ℳ.relv r xs)

noncomputable abbrev Env (𝔹 : BA_alg B) (ℳ : BV_str.{u, v, w, x, y} σ B) :=
  FirstOrder.Env (top_structure 𝔹 ℳ)

variable (𝔹 : CB_alg B) (ℳ : BV_str.{u, v, w, x, y} σ B)

noncomputable abbrev bool_ops : Pointwise.Pr_ops (σ := σ) ℳ.Carrier B where
  rel := ℳ.relv
  eqv := ℳ.eqv
  bot := 𝔹.bot
  top := 𝔹.top
  neg := 𝔹.neg
  conj := 𝔹.meet
  disj := 𝔹.join
  imp := 𝔹.imp
  iff := 𝔹.iff
  all _ := 𝔹.iInf
  ex _ := 𝔹.iSup

noncomputable abbrev algebra := Pointwise.point_alg (top_structure 𝔹.toBA_alg ℳ) (bool_ops 𝔹 ℳ)

theorem args_eq {b f ss} (ts : Arguments σ b f ss) (ρ : Env 𝔹.toBA_alg ℳ b f) :
    ((algebra 𝔹 ℳ).args ts).map (fun _ t => t ρ) = ts.eval ρ := by
  cases ts with
  | nil => rfl
  | cons t ts =>
      change Values.cons ((algebra 𝔹 ℳ).tm t ρ) (((algebra 𝔹 ℳ).args ts).map (fun _ t => t ρ)) =
        Values.cons (t.eval ρ) (ts.eval ρ)
      rw [Pointwise.tm_eq, args_eq ts ρ]

noncomputable abbrev value {b f} (φ : Formula σ b f) (ρ : Env 𝔹.toBA_alg ℳ b f) : B := (algebra 𝔹 ℳ).fm φ ρ

section
variable {b f} (φ ψ : Formula σ b f) (ρ : Env 𝔹.toBA_alg ℳ b f)
theorem value_bot : value 𝔹 ℳ (.falsum : Formula σ b f) ρ = 𝔹.bot := rfl
theorem value_top : value 𝔹 ℳ (.truth : Formula σ b f) ρ = 𝔹.top := rfl
theorem value_neg : value 𝔹 ℳ (.neg φ) ρ = 𝔹.neg (value 𝔹 ℳ φ ρ) := rfl
theorem value_conj : value 𝔹 ℳ (.conj φ ψ) ρ = 𝔹.meet (value 𝔹 ℳ φ ρ) (value 𝔹 ℳ ψ ρ) := rfl
theorem value_disj : value 𝔹 ℳ (.disj φ ψ) ρ = 𝔹.join (value 𝔹 ℳ φ ρ) (value 𝔹 ℳ ψ ρ) := rfl
theorem value_imp : value 𝔹 ℳ (.imp φ ψ) ρ = 𝔹.imp (value 𝔹 ℳ φ ρ) (value 𝔹 ℳ ψ ρ) := rfl
theorem value_iff : value 𝔹 ℳ (.iff φ ψ) ρ = 𝔹.iff (value 𝔹 ℳ φ ρ) (value 𝔹 ℳ ψ ρ) := rfl
theorem value_all {s} (φ : Formula σ (s :: b) f) :
    value 𝔹 ℳ (.forallE s φ) ρ = 𝔹.iInf (fun a => value 𝔹 ℳ φ (ρ.pushBound a)) := rfl
theorem value_ex {s} (φ : Formula σ (s :: b) f) :
    value 𝔹 ℳ (.existsE s φ) ρ = 𝔹.iSup (fun a => value 𝔹 ℳ φ (ρ.pushBound a)) := rfl
end

theorem value_equal {b f s} (t t' : Term σ b f s) (ρ : Env 𝔹.toBA_alg ℳ b f) :
    value 𝔹 ℳ (.equal t t') ρ = ℳ.eqv (t.eval ρ) (t'.eval ρ) := by
  change ℳ.eqv ((algebra 𝔹 ℳ).tm t ρ) ((algebra 𝔹 ℳ).tm t' ρ) = _
  rw [Pointwise.tm_eq, Pointwise.tm_eq]

theorem value_rel {b f} (r : σ.RelSymbol) (ts : Arguments σ b f (σ.relDomain r))
    (ρ : Env 𝔹.toBA_alg ℳ b f) : value 𝔹 ℳ (.rel r ts) ρ = ℳ.relv r (ts.eval ρ) := by
  change ℳ.relv r (((algebra 𝔹 ℳ).args ts).map (fun _ t => t ρ)) = _
  rw [args_eq]

theorem value_substitute {b f b' f'} (θ : Substitution σ b f b' f') (φ : Formula σ b f)
    (ρ : Env 𝔹.toBA_alg ℳ b' f') : value 𝔹 ℳ (φ.substitute θ) ρ = value 𝔹 ℳ φ (ρ.pullback θ) :=
  congrArg (fun p => p ρ) ((Pointwise.pull (top_structure 𝔹.toBA_alg ℳ) (bool_ops 𝔹 ℳ)).fm_eval θ φ)

end BV_str

/-- 原生结构在命题布尔代数中的实际解释。 -/
noncomputable def native_str {σ : Signature.{u, v, w}} (ℳ : Structure.{u, v, w, x} σ) : BV_str σ Prop where
  Carrier := ℳ.Carrier
  nonempty := ℳ.nonempty
  funcInterp := ℳ.funcInterp
  eqv a b := a = b
  relv := ℳ.relInterp

end YesMetaZFC.Model.Boolean
