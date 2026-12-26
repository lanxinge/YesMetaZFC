import YesMetaZFC.SetTheory.Shallow.Operations
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 给定载体上的二元关系、预序与偏序
这里只约束图中的点和序公理，不假定外部良基性，也不要求调用者提供可判定关系。
-/

namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Rel_d / rel_m[𝒞] (R A B) in M using I :=
  ⟪Formula.satisfies_isRelation_iff(R) ∧
    ∀ x y, Formula.satisfies_orderedPairMem_iff(x, y, R) → x ∈ A ∧ y ∈ B⟫

set_predicate Pre_d / pre_m[𝒞] (R A) in M using I :=
  ⟪Rel_d(R, A, A) ∧ (∀ x ∈ A, Formula.satisfies_orderedPairMem_iff(x, x, R)) ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, Formula.satisfies_orderedPairMem_iff(x, y, R) →
      Formula.satisfies_orderedPairMem_iff(y, z, R) → Formula.satisfies_orderedPairMem_iff(x, z, R)⟫

set_predicate Part_d / part_m[𝒞] (R A) in M using I :=
  ⟪Pre_d(R, A) ∧ ∀ x ∈ A, ∀ y ∈ A, Formula.satisfies_orderedPairMem_iff(x, y, R) →
    Formula.satisfies_orderedPairMem_iff(y, x, R) → Formula.satisfies_extensionalEq_iff_eq(x, y)⟫

set_predicate Preserves_d / preserves_m[𝒞] (F R S) in M using I :=
  ⟪∀ x y u v, Formula.satisfies_orderedPairMem_iff(x, u, F) →
    Formula.satisfies_orderedPairMem_iff(y, v, F) →
    Formula.satisfies_orderedPairMem_iff(x, y, R) → Formula.satisfies_orderedPairMem_iff(u, v, S)⟫

set_predicate Reflects_d / reflects_m[𝒞] (F R S) in M using I :=
  ⟪∀ x y u v, Formula.satisfies_orderedPairMem_iff(x, u, F) →
    Formula.satisfies_orderedPairMem_iff(y, v, F) →
    (Formula.satisfies_orderedPairMem_iff(u, v, S) ↔ Formula.satisfies_orderedPairMem_iff(x, y, R))⟫

end YesMetaZFC.SetTheory.Shallow
