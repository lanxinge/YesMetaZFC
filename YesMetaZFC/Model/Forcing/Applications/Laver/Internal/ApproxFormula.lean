import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Subsets

/-! # 地面可数近似的扩张公式及泛型判据 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

/-- D 是定义域，P 是旧幂集，S 仅含旧宇宙中至多可数的子集。
量词 A 遍历整个扩张，不限于地面名称图的特定表示。 -/
set_predicate La_body_d[M] / la_body_m (D P S) bound in M :=
  ⟪∀ A, A ⊆ D → (∀ d ∈ S, ∃ g ∈ P, ∀ i, i ∈ g ↔ i ∈ d ∧ i ∈ A) → A ∈ P⟫

variable (I : kpair_convention_l.Interpretation M)

set_predicate La_pool_d / la_pool_m (ω D P S) in M using I :=
  ⟪(∀ g, g ∈ P ↔ g ⊆ D) ∧
    (∀ d, d ∈ S ↔ d ⊆ D ∧ Formula.satisfies_cardinalLessOrEqual_iff(d, ω))⟫

set_predicate La_params_d / la_params_m (ω F D P S t w a) in M using I :=
  ⟪La_pool_d(ω, D, P, S) ∧ check_sat_l(F, D, t) ∧ check_sat_l(F, P, w) ∧ check_sat_l(F, S, a)⟫

set_predicate La_force_d[M] / la_force_m (B R p t w a) in M
    using la_body_m, la_body_m_freeClosed :=
  ⟪force_at_anchor_sat_l(rowₛ[t, w, a], B, R, B, p, a)⟫

set_predicate La_verdict_d / la_verdict_m (ω F B R) in M using I :=
  ⟪∀ D P S t w a, La_params_d(ω, F, D, P, S, t, w, a) →
    ∀ p ∈ B, La_force_d(B, R, p, t, w, a)⟫

variable {I} {ω J F D P S : M.Domain}
variable {B R b κ X C p : M.Domain} {U : M.Domain → Prop}
variable {z : M.Models ZF} {e : M.Domain → Name_quot_l M B R B U}
local_alias "E" => extension_l M z B R B U
local_alias "K" => kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))

theoremₛ approx_params_l (Z : M.Models ZFC) (I : kpair_convention_l.Interpretation M)
    (o : M.IsOmega ω) (h : M.mem F B) (D : M.Domain) :
    ∃ P S t w a, La_params_d I ω F D P S t w a := by
  have hZ := ZFC.models_zf_l Z
  letₛ P := ⟪𝒫(D)⟫
  obtain ⟨S, s, _⟩ := small_family_l Z I o D
  obtain ⟨t, ct, _, _⟩ := zf_check_l M hZ h D
  obtain ⟨w, cw, _, _⟩ := zf_check_l M hZ h P
  obtain ⟨a, ca, _, _⟩ := zf_check_l M hZ h S
  exact ⟨P, S, t, w, a, ⟨hP, s⟩, ct, cw, ca⟩

theoremₛ approx_force_read_l {t w a} (ext : Extensional M) :
    La_force_d M B R p t w a ↔ Forces_d M B R B la_body_m (fn_env_l w a t) p := by
  unfold La_force_d
  exact forces_env_l ext la_body_m la_body_m_freeClosed _ _ (by rowₛ) p

namespace World
variable (W : World z B R U b e)
local_alias "K'" => InnerModel.kp_pair_l (ZF.modelsKP W.zf)
include W

/-- 在泛型商中直接判定可数近似公式。 -/
theoremₛ approx_body_l (L : View I ω J F B) (pool : La_pool_d I ω D P S) :
    La_body_d E (e D) (e P) (e S) := by
  intro A sub h
  have small (d) (l : d ⊑ D) (c : M.CardinalLessOrEqual I d ω) :
      ∃ g, ∀ i, M.mem i d → (M.mem i g ↔ e i ∈ A) := by
    obtain ⟨x, m, u⟩ := h (e d) ((W.member_l _ _).mp ((pool.2 d).mpr ⟨l, c⟩))
    obtain ⟨g, _, rfl⟩ := (W.full _ _).mp m
    refine ⟨g, ?_⟩
    intro i hi
    exact (W.member_l g i).trans ((u (e i)).trans
      ⟨And.right, fun y => ⟨(W.member_l _ _).mp hi, y⟩⟩)
  obtain ⟨g, rfl⟩ := W.subset_approx_l L sub small
  exact (W.member_l _ _).mp ((pool.1 g).mpr fun i m =>
    (W.member_l _ _).mpr (sub _ ((W.member_l _ _).mp m)))

/-- 对每个模型内可数子集作交后都旧，推出原集合就是旧对象。 -/
theoremₛ intersection_approx_l (L : View I ω J F B) {A : (E).Domain}
    (sub : (E).MemberSubset A (e D))
    (h : ∀ d, d ⊑ D → M.CardinalLessOrEqual I d ω →
      ∃ g, ∀ i : (E).Domain, i ∈ e g ↔ i ∈ e d ∧ i ∈ A) :
    ∃ g, e g = A := by
  apply W.subset_approx_l L sub
  intro d u v
  obtain ⟨g, a⟩ := h d u v
  exact ⟨g, fun i m => (W.member_l g i).trans ((a (e i)).trans
    ⟨And.right, fun y => ⟨(W.member_l _ _).mp m, y⟩⟩)⟩

end World

end YesMetaZFC.Model.Forcing.Internal.Laver
