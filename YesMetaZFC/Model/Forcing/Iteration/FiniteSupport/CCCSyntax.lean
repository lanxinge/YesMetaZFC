import YesMetaZFC.Model.Forcing.Iteration.FiniteSupport.Tail
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 有限尾支撑反链计数的内部归纳公式 -/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_bounded_ccc_d / row_bounded_ccc_m (δ F H P V ω k) in M using I :=
  ⟪∀ α B R A, α ∈ δ → entry_sat_l(α, B, F) → entry_sat_l(α, R, H) → antichain_sat_l(P, V, P, A) →
    (∀ p ∈ A, row_tail_bound_sat_l(α, p, k)) → Formula.satisfies_cardinalLessOrEqual_iff(A, ω)⟫


end YesMetaZFC.Model.Forcing.Internal
