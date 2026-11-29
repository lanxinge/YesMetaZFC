import YesMetaZFC.Model.Forcing.Iteration.Proper.Prefix.Comparison
import YesMetaZFC.Model.Forcing.Iteration.Proper.Lemma
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 变动主前缀与商名称的内部递归状态

状态只编码当前条件和当前商名称。一步保留精确前缀，选择指定稠密集中的名称，
并记录在下一阶段的实际比较；全部不变量均有原公式，可用于模型内部的归纳与选择。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_pr_state_d / row_pr_state_m (α B R b D N x) in M using I :=
  ⟪∃ p τ K, kpair_sat_l(x, p, τ) ∧ mstr_sat_l(B, R, B, N, p) ∧ name_sat_l(B, τ) ∧
    row_quot_sat_l(α, B, b, D, N, K) ∧ mem_force_sat_l(B, R, B, p, τ, K)⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_pr_move_d / row_pr_move_m (α B R b D V N β T E x y) in M using I :=
  ⟪∃ p τ q σ K ν η, kpair_sat_l(x, p, τ) ∧ kpair_sat_l(y, q, σ) ∧ Formula.satisfies_isRestriction_iff(p, q, α) ∧
    name_sat_l(B, σ) ∧ row_quot_sat_l(α, B, b, D, N, K) ∧ check_sat_l(b, V, ν) ∧ check_sat_l(b, E, η) ∧
    mem_force_sat_l(B, R, B, p, σ, K) ∧ mem_force_sat_l(B, R, B, p, σ, η) ∧
    rel_force_sat_l(B, R, B, ν, p, σ, τ) ∧ row_cut_lower_sat_l(α, B, R, b, D, N, σ, p, β, T, q)⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_pr_thread_d / row_pr_thread_m (F G b D N A i x) in M using I :=
  ⟪∃ α B R, entry_sat_l(i, α, A) ∧ entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, G) ∧
    row_pr_state_sat_l(α, B, R, b, D, N, x)⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_pr_advance_d / row_pr_advance_m (F G b D V N A E i x y) in M using I :=
  ⟪∃ j α B R β C T U, Formula.satisfies_isSuccessor_iff(j, i) ∧ entry_sat_l(i, α, A) ∧ entry_sat_l(j, β, A) ∧
    entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, G) ∧ entry_sat_l(β, C, F) ∧ entry_sat_l(β, T, G) ∧
    entry_sat_l(i, U, E) ∧ row_pr_move_sat_l(α, B, R, b, D, V, N, β, T, U, x, y)⟫


end YesMetaZFC.Model.Forcing.Internal
