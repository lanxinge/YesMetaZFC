import YesMetaZFC.Model.Forcing.Closed.Basic
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 内部可数闭性的原公式

下降链与下界都由模型内部集合编码，闭性可直接置于名称力迫及内部归纳中。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate existing Chain_d / chain_m (B R z ω f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f, ω, B) ∧
    (∀ i p, Formula.satisfies_orderedPairMem_iff(i, p, f) → ¬ Formula.satisfies_extensionalEq_iff_eq(p, z)) ∧
    ∀ i j p q, Formula.satisfies_isSuccessor_iff(j, i) →
      Formula.satisfies_orderedPairMem_iff(i, p, f) → Formula.satisfies_orderedPairMem_iff(j, q, f) →
      Formula.satisfies_orderedPairMem_iff(q, p, R)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Chain_bound_d / chain_bound_m (B R z f q) in M using I :=
  ⟪q ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(q, z) ∧
    (∀ i p, Formula.satisfies_orderedPairMem_iff(i, p, f) → Formula.satisfies_orderedPairMem_iff(q, p, R))⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Closed_formula_d / closed_m (B R z ω) in M using I satisfies closed_formula_l :=
  ⟪∀ x, chain_sat_l(B, R, z, ω, x) → (∃ y, chain_bound_sat_l(B, R, z, x, y))⟫

theoremₛ closed_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M) {n}
    (ρ : Env M n) (B R z ω : Term n) : Formula.satisfies ρ (closed_m B R z ω) ↔
      Closed_d I (B.eval ρ) (R.eval ρ) (z.eval ρ) (ω.eval ρ) := by
  simp only [closed_m, Closed_d, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_exists_iff, chain_sat_l I hE, chain_bound_sat_l I hE, Chain_bound_d, Definitional.Term.eval_weaken]
  rfl

end YesMetaZFC.Model.Forcing.Internal
