import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Theorem
import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Union
import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Strict

/-! # Question 7.18 的内部密度零实例与 ZFC 闭句推导 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

open SetTheory.Ideal InnerModel

variable (I : kpair_convention_l.Interpretation M) in
/-- 地面模型必须实际含有内部密度零理想及全部前缀树，不能由空的呈现类得到结论。 -/
set_predicate Dz_answer_d / dz_answer_m () bound in M using I :=
  ⟪∃ ω J F B R, Dz_ideal_d(ω, J) ∧ Dz_strict_ideal_d(ω, J) ∧ Lv_site_d(ω, J, F, B, R) ∧
      Lp_family_d(ω, J, F, B) ∧ Lf_exact_d(ω, F, B, R)⟫

noncomputable def question_7_18_m : Sentence :=
  Sentence.ofFormula dz_answer_m dz_answer_m_freeClosed

variable {I : kpair_convention_l.Interpretation M} {ω J F B R κ : M.Domain}

theoremₛ Lv_site_d.generic_l (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
    {U} (G : Generic_d M B R B U) (κ : M.Domain) :
    M.IsRegularCardinal I κ ∧ InGeneric_l (ZFC.models_zf_l Z)
      (site.order_l.cond_l (ZFC.models_zf_l Z)) G κ ↔ κ = ω := by
  have L := site.site_l Z
  exact ⟨fun ⟨reg, h⟩ => (L.generic_spectrum_l site.order_l G reg).mp h, fun e => by
    subst κ
    exact ⟨L.omega_regular_l, L.generic_branch_l site.order_l G⟩⟩

/-- 统一入口。只给地模型和模型内的理想，构造约定俗成的完整树偏序。
同时得到地面两种谱、逐条件判定及任一商扩张中的谱。 -/
theoremₛ general_l (Z : M.Models ZFC) (o : M.IsOmega ω)
    (j : Id_ideal_d ω J) (n : Id_nonprincipal_d ω J) :
    let K := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))
    ∃ F B R, Lv_site_d K ω J F B R ∧ Lp_family_d K ω J F B ∧
      Lf_exact_d K ω F B R ∧ ∃ O : Cond_order_d M B R B,
      ∀ U (G : Generic_d M B R B U) κ, M.IsRegularCardinal K κ ∧
        InGeneric_l (ZFC.models_zf_l Z) O G κ ↔ κ = ω := by
  let K := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))
  obtain ⟨F, B, R, h, style⟩ := full_presentation_l Z K o j n
  exact ⟨F, B, R, h, style, h.exact_l Z, h.order_l.cond_l (ZFC.models_zf_l Z),
    fun _ G => h.generic_l Z G⟩

/-- 密度零理想在地面构造，阈值和有限乘积均由内部自然数计量。 -/
theoremₛ question_7_18_l (Z : M.Models ZFC) :
    let K := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))
    ∃ ω J F B R, Dz_ideal_d K ω J ∧ Dz_strict_ideal_d K ω J ∧
      Lv_site_d K ω J F B R ∧ Lp_family_d K ω J F B ∧
      Lf_exact_d K ω F B R ∧ ∃ O : Cond_order_d M B R B,
      ∀ U (G : Generic_d M B R B U) κ, M.IsRegularCardinal K κ ∧
        InGeneric_l (ZFC.models_zf_l Z) O G κ ↔ κ = ω := by
  have z := ZFC.models_zf_l Z
  let K := kp_pair_l (ZF.modelsKP z)
  letₛ ω := ⟪ωₛ[M]⟫
  obtain ⟨J, d⟩ := density_exists_l K z ω
  obtain ⟨j, n⟩ := density_ideal_l K Z hω d
  obtain ⟨F, B, R, h, style, g⟩ := general_l Z hω j n
  exact ⟨ω, J, F, B, R, d, strict_ideal_l K z hω d, h, style, g⟩

theoremₛ density_entails_l : SetTheory.SemanticallyEntails.{u} ZFC question_7_18_m := by
  intro N Z
  let K := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))
  obtain ⟨ω, J, F, B, R, d, s, h, style, t, _⟩ := question_7_18_l Z
  apply (Structure.satisfiesSentence_iff _ _).mpr
  intro ρ
  exact (dz_answer_sat_l K Z.1 ⟨Fin.elim0, ρ⟩).mpr ⟨ω, J, F, B, R, d, s, h, style, t⟩

/-- 问题 7.18 的原语言闭句由既有 ZFC 理论推出。 -/
theoremₛ question_7_18_d : Definitional.Project.Derives ZFC question_7_18_m := by
  apply FirstOrderSemantics.complete_l
    (Logic.FirstOrder.Derives.theory_axiom ⟨_, .zf .extensionality, rfl⟩)
  exact density_entails_l

end YesMetaZFC.Model.Forcing.Internal.Laver
