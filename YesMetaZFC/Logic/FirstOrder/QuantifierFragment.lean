import YesMetaZFC.Logic.Syntax.Core

/-! # 由允许量化的排序指定公式片段 -/
namespace YesMetaZFC.Logic.FirstOrder.Formula
universe u v w
variable {σ : Signature.{u,v,w}}

noncomputable def quantifier_sorts_m (allow : σ.SortSymbol → Bool) {Γ Δ : SortContext σ} : Formula σ Γ Δ → Bool
  | .falsum | .truth | .rel _ _ | .equal _ _ => true
  | .neg φ => quantifier_sorts_m allow φ
  | .conj φ ψ | .disj φ ψ | .imp φ ψ | .iff φ ψ => quantifier_sorts_m allow φ && quantifier_sorts_m allow ψ
  | .forallE s φ | .existsE s φ => allow s && quantifier_sorts_m allow φ

theorem all_sorts_m {Γ Δ : SortContext σ} (φ : Formula σ Γ Δ) : quantifier_sorts_m (fun _ => true) φ := by
  induction φ <;> simp_all [quantifier_sorts_m]

end YesMetaZFC.Logic.FirstOrder.Formula
