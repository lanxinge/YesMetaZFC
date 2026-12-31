import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Pool
import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.ApproxFormula

/-! # Fischer–Koelbing–Wohofsky 谱的原语言力迫公式 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

open SetTheory.Ideal

/-- 三项按定义域、目标序数、旧图池排列。 -/
set_predicate Lf_force_d[M] / lf_force_m (B R p t w a) in M
    using lf_body_m, lf_body_m_freeClosed :=
  ⟪force_at_anchor_sat_l(rowₛ[t, w, a], B, R, B, p, a)⟫

set_predicate Lf_params_d[M] / lf_params_m (F κ X A t w a) in M :=
  ⟪Lf_pool_d(κ, X, A) ∧ check_sat_l(F, κ, t) ∧ check_sat_l(F, X, w) ∧ check_sat_l(F, A, a)⟫

/-- 实际正条件迫使有新鲜函数，地面存在某个序数目标界。 -/
set_predicate Lf_spectrum_d[M] / lf_spectrum_m (F B R κ) in M :=
  ⟪∃ X A t w a, Formula.satisfies_isOrdinal_iff(X) ∧ Lf_params_d(F, κ, X, A, t, w, a) ∧
    ∃ p ∈ B, Lf_force_d(B, R, p, t, w, a)⟫

noncomputable def lf_not_body_m : Formula 1 3 := .neg lf_body_m

@[simp] theorem lf_not_closed_l : lf_not_body_m.FreeClosed := lf_body_m_freeClosed

set_predicate Lf_negative_d[M] / lf_negative_m (B R p t w a) in M
    using lf_not_body_m, lf_not_closed_l :=
  ⟪force_at_anchor_sat_l(rowₛ[t, w, a], B, R, B, p, a)⟫

variable (I : kpair_convention_l.Interpretation M)

/-- 任意地面序数 κ 按其地面共尾度判定，每一个条件均给出相应的力迫判断。 -/
set_predicate Lf_verdict_d / lf_verdict_m (ω F B R κ) in M using I :=
  ⟪∀ X A t w a, Formula.satisfies_isOrdinal_iff(X) → Lf_params_d(F, κ, X, A, t, w, a) →
    ∀ p ∈ B, ((¬ Formula.satisfies_isCofinality_iff(ω, κ)) → Lf_negative_d(B, R, p, t, w, a)) ∧
      (Formula.satisfies_isCofinality_iff(ω, κ) → ω ⊆ X → Lf_force_d(B, R, p, t, w, a))⟫

/-- 每个参数组都实际存在旧集合和规范名称。 -/
set_predicate Lf_available_d / lf_available_m (ω F B) in M using I :=
  ⟪F ∈ B ∧ (∀ D, ∃ P S t w a, La_params_d(ω, F, D, P, S, t, w, a)) ∧
    (∀ κ X, ∃ A t w a, Lf_params_d(F, κ, X, A, t, w, a))⟫

/-- 同时给出矩阵与原力迫关系的谱等式，不以实际泛型的存在为前提。 -/
set_predicate Lf_exact_d / lf_exact_m (ω F B R) in M using I :=
  ⟪Lf_available_d(ω, F, B) ∧ La_verdict_d(ω, F, B, R) ∧
  ∀ κ, (Formula.satisfies_isOrdinal_iff(κ) → Lf_verdict_d(ω, F, B, R, κ) ∧
      (Lv_spectrum_d(B, κ) ↔ Formula.satisfies_isCofinality_iff(ω, κ)) ∧
      (Lf_spectrum_d(F, B, R, κ) ↔ Formula.satisfies_isCofinality_iff(ω, κ))) ∧
    ((Formula.satisfies_isRegularCardinal_iff(κ) ∧ Lv_spectrum_d(B, κ)) ↔
      Formula.satisfies_extensionalEq_iff_eq(κ, ω)) ∧
    ((Formula.satisfies_isRegularCardinal_iff(κ) ∧ Lf_spectrum_d(F, B, R, κ)) ↔
      Formula.satisfies_extensionalEq_iff_eq(κ, ω))⟫

/-- 纯集合论闭句：存在完整树偏序，每份合法呈现均满足逐条件判据和两个谱等式。 -/
set_predicate Lf_statement_d / lf_statement_m () bound in M using I :=
  ⟪∀ ω J, Formula.satisfies_isOmega_iff(ω) → Id_ideal_d(ω, J) → Id_nonprincipal_d(ω, J) →
    (∃ F B R, Lv_site_d(ω, J, F, B, R) ∧ Lp_family_d(ω, J, F, B)) ∧
    ∀ F B R, Lv_site_d(ω, J, F, B, R) → Lf_exact_d(ω, F, B, R)⟫

noncomputable def fresh_sentence_m : Sentence :=
  Sentence.ofFormula lf_statement_m lf_statement_m_freeClosed

variable {I} {B R p t w a κ F X A : M.Domain}
theoremₛ force_read_l (ext : Extensional M) :
    Lf_force_d M B R p t w a ↔ Forces_d M B R B lf_body_m (fn_env_l w a t) p := by
  unfold Lf_force_d
  exact forces_env_l ext lf_body_m lf_body_m_freeClosed _ _ (by rowₛ) p

theoremₛ negative_read_l (ext : Extensional M) :
    Lf_negative_d M B R p t w a ↔ Forces_d M B R B (.neg lf_body_m) (fn_env_l w a t) p := by
  unfold Lf_negative_d
  exact forces_env_l ext lf_not_body_m lf_not_closed_l _ _ (by rowₛ) p

theoremₛ params_l (z : M.Models ZF) (b : M.mem F B) (κ X : M.Domain) :
    ∃ A t w a, Lf_params_d M F κ X A t w a := by
  obtain ⟨A, y⟩ := pool_exists_l z κ X
  obtain ⟨t, h, _, _⟩ := zf_check_l M z b κ
  obtain ⟨w, g, _, _⟩ := zf_check_l M z b X
  obtain ⟨a, u, _, _⟩ := zf_check_l M z b A
  exact ⟨A, t, w, a, y, h, g, u⟩

end YesMetaZFC.Model.Forcing.Internal.Laver
