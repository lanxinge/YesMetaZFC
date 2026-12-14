import YesMetaZFC.SetTheory.Stationary.FullSyntax
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 内部可数子集上的有限元平稳性 -/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule st_card_le := Formula.satisfies_cardinalLessOrEqual_iff

/-- 对同一有限元函数作闭包检验，并要求每个点在模型内部可数。 -/
set_predicate Cs_stationary_d / cs_stationary_m (ω X S A) in M using I :=
  ⟪Fs_stationary_d(ω, X, S, A) ∧ ∀ a ∈ A, st_card_le(a, ω)⟫

end YesMetaZFC.SetTheory.Stationary
