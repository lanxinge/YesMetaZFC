import YesMetaZFC.Model.Forcing.Proper.Master.Syntax
import YesMetaZFC.SetTheory.CountableClub
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # properness 的内部 club 主条件刻画

在每个含条件域的集合 X 上，要求一个可数子集的 club；其每个成员 N 中的正条件
都可加强成 N 的主条件。该集合论刻画只量化模型内集合，直接给出原力迫公式。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Proper_d / proper_m (ω B R z) in M using I :=
  ⟪∀ X, B ⊆ X → (∃ C, cc_club_sat_l(ω, X, C) ∧ (∀ N ∈ C, ∀ p ∈ N, p ∈ B →
    ¬ Formula.satisfies_extensionalEq_iff_eq(p, z) → (∃ q, below_sat_l(B, R, z, q, p) ∧
    mstr_sat_l(B, R, z, N, q))))⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Proper_exists_d / proper_exists_m (B R) in M using I :=
  ⟪∃ ω, Formula.satisfies_isOmega_iff(ω) ∧ proper_sat_l(ω, B, R, B)⟫


end YesMetaZFC.Model.Forcing.Internal
