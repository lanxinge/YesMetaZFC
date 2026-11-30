import YesMetaZFC.SetTheory.Definitional.Project
import YesMetaZFC.Model.SetTheory.FormulaLocality

/-! # 自由闭合原公式只依赖绑定赋值 -/

namespace YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

theorem Formula.closed_env_l {n} (φ : Formula 1 n) (hφ : φ.FreeClosed) {ρ η : Env M n}
    (he : ρ.bound = η.bound) : Formula.satisfies ρ φ ↔ Formula.satisfies η φ :=
  Interpretation.closed_of_atoms Semantics.interpretation (fun _ _ _ _ _ => Iff.rfl) φ hφ ρ η he

/-- 闭公式的两次代入只需逐项参数相同，不要求外围赋值的维数相同。 -/
theorem Formula.bind_congr_l {n a b} (φ : Formula 1 n) (hφ : φ.FreeClosed)
    (ρ : Env M a) (η : Env M b) (s : Fin n → Term a) (t : Fin n → Term b)
    (same : ∀ i, (s i).eval ρ = (t i).eval η) :
    Formula.satisfies ρ (φ.bind s) ↔ Formula.satisfies η (φ.bind t) :=
  (Formula.satisfies_bind ρ s φ).trans
    ((Formula.closed_env_l φ hφ (funext same)).trans (Formula.satisfies_bind η t φ).symm)

/-- 已闭公式代入实际坐标后，自由赋值可取任一指定模型元素。 -/
theorem Formula.satisfies_bind_closed_l {n d} (φ : {body : Formula 1 n // body.FreeClosed})
    (ρ : Env M d) (x : Term d) (v : Fin n → Term d) :
    Formula.satisfies ρ (φ.val.bind v) ↔
      Formula.satisfies ⟨fun i => (v i).eval ρ, fun _ => x.eval ρ⟩ φ.val :=
  (Formula.satisfies_bind ρ v φ.val).trans (Formula.closed_env_l φ.val φ.property rfl)


/-- 闭句可在任意绑定深度下使用，其真值与外围赋值无关。 -/
theorem Formula.satisfies_sentence_l {d} (φ : {body : Formula 1 0 // body.FreeClosed}) (ρ : Env M d) :
    Formula.satisfies ρ (φ.val.rename Fin.elim0) ↔ ∀ η : Env M 0, Formula.satisfies η φ.val := by
  rw [Formula.satisfies_rename]
  exact ⟨fun h η => (Formula.closed_env_l φ.val φ.property (funext (fun i => i.elim0))).mp h, fun h => h _⟩

end YesMetaZFC.SetTheory.Definitional.Project
