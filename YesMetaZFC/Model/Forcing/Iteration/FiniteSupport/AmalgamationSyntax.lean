import YesMetaZFC.Model.Forcing.Iteration.FiniteSupport.DirectUnion
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 有限支撑尾部合并的原公式

两个条件在指定前缀之外没有共同坐标时，前缀相容性应提升为整条条件相容性。
这里把该断言写成原公式，下一模块在模型内部对阶段序数归纳。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

set_predicate Row_disjoint_d / row_disjoint_m (α p q) in M :=
  ⟪∀ i s t, entry_sat_l(i, s, p) → entry_sat_l(i, t, q) → i ∈ α⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_cmp_d / row_cmp_m (α B R p q) in M using I :=
  ⟪∃ a b, Formula.satisfies_isRestriction_iff(a, p, α) ∧ Formula.satisfies_isRestriction_iff(b, q, α) ∧
    cmp_sat_l(B, R, B, a, b)⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_amalgam_d / row_amalgam_m (α B R F H β) in M using I :=
  ⟪∀ D V p q, entry_sat_l(β, D, F) → entry_sat_l(β, V, H) → p ∈ D → q ∈ D → α ⊆ β →
    row_disjoint_sat_l(α, p, q) → row_cmp_sat_l(α, B, R, p, q) → cmp_sat_l(D, V, D, p, q)⟫


end YesMetaZFC.Model.Forcing.Internal
