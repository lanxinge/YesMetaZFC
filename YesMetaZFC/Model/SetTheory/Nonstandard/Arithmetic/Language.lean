import YesMetaZFC.Logic.Arithmetic.Syntax
import YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory.Language

/-! # 算术公式在内部 ω 上的相对化 -/
namespace YesMetaZFC.Model.SetTheory.OmegaArithmetic
open Logic FirstOrder
set_option autoImplicit false

local_alias "σ₀" => Logic.Arithmetic.signature_m
local_alias "τ" => Nonlogical.BasicSetTheory.signature

noncomputable abbrev ctx_m (Γ : SortContext σ₀) : SortContext τ := Γ.map (fun _ => .set)

noncomputable def var_m {Γ : SortContext σ₀} {s : Logic.Arithmetic.sort_m} :
    Variable Γ s → Variable (ctx_m Γ) .set
  | .here => .here
  | .there v => .there (var_m v)

noncomputable def app_m {Γ Δ : SortContext σ₀} (f : Logic.Arithmetic.func_m) :
    Arguments τ (ctx_m Γ) (ctx_m Δ) (ctx_m ((σ₀).funcDomain f)) →
      Term τ (ctx_m Γ) (ctx_m Δ) .set :=
  match f with
  | .zero => Term.app (σ := τ) .emptySet
  | .succ => Term.app (σ := τ) .successor
  | .add => Term.app (σ := τ) .naturalAddition
  | .mul => Term.app (σ := τ) .naturalMultiplication

mutual
noncomputable def term_m {Γ Δ : SortContext σ₀} : {s : Logic.Arithmetic.sort_m} →
    Term σ₀ Γ Δ s → Term τ (ctx_m Γ) (ctx_m Δ) .set
  | _, .bvar v => .bvar (var_m v)
  | _, .fvar v => .fvar (var_m v)
  | _, .app f a => app_m f (args_m a)

noncomputable def args_m {Γ Δ : SortContext σ₀} : {Θ : SortContext σ₀} →
    Arguments σ₀ Γ Δ Θ → Arguments τ (ctx_m Γ) (ctx_m Δ) (ctx_m Θ)
  | _, .nil => .nil
  | _, .cons t a => .cons (term_m t) (args_m a)
end

noncomputable def omega_guard_m {Γ Δ : SortContext τ} (t : Term τ Γ Δ .set) : Formula τ Γ Δ :=
  .rel .membership (.cons t (.cons (Term.app (σ := τ) .omega .nil) .nil))

/-- 数量词只遍历模型的内部 ω，公式的其余逻辑结构逐层保留。 -/
noncomputable def form_m {Γ Δ : SortContext σ₀} : Formula σ₀ Γ Δ → Formula τ (ctx_m Γ) (ctx_m Δ)
  | .falsum => .falsum
  | .truth => .truth
  | .rel r _ => nomatch r
  | .equal s t => .equal (term_m s) (term_m t)
  | .neg φ => .neg (form_m φ)
  | .conj φ ψ => .conj (form_m φ) (form_m ψ)
  | .disj φ ψ => .disj (form_m φ) (form_m ψ)
  | .imp φ ψ => .imp (form_m φ) (form_m ψ)
  | .iff φ ψ => .iff (form_m φ) (form_m ψ)
  | .forallE _ φ => .forallE .set (.imp (omega_guard_m (.bvar .here)) (form_m φ))
  | .existsE _ φ => .existsE .set (.conj (omega_guard_m (.bvar .here)) (form_m φ))

end YesMetaZFC.Model.SetTheory.OmegaArithmetic
