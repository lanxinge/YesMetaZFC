import YesMetaZFC.Model.Forcing.CCC.Basic
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 内部主条件的原公式

N 是地模型中的实际集合。主条件要求 N 中每个稠密集与 N 的交在该条件以下
预稠密；它不要求 N 的全部元素本身成为滤子。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

set_predicate Dense_set_d / dense_set_m (B R z D) in M :=
  ⟪(∀ p ∈ D, p ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p, z)) ∧
    (∀ p ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(p, z) → (∃ q, below_sat_l(B, R, z, q, p) ∧ q ∈ D))⟫

set_predicate Mstr_d / mstr_m (B R z N q) in M :=
  ⟪q ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(q, z) ∧ (∀ D ∈ N, dense_set_sat_l(B, R, z, D) →
    (∀ r, below_sat_l(B, R, z, r, q) → (∃ s, s ∈ D ∧ s ∈ N ∧ cmp_sat_l(B, R, z, r, s))))⟫



end YesMetaZFC.Model.Forcing.Internal
