import YesMetaZFC.SetTheory.InnerModel.Relative.LarDC
import YesMetaZFC.SetTheory.Descriptive.Game.ADPlus
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.CollapseTest
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.LReal
open scoped YesMetaZFC.Tactic.Slim

/-! # L(A, ℝ) 中的加强决定性闭句

外部泛 Baire 条件和大基数句均沿用原来的定义。
只需 ZF 即可在这个相对模型内从 AD⁺ 读回完整 DC。
另记下逐坐标坍缩树判据下 AD 与实数依赖选择的对象理论推导。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

noncomputable def LargeCardinal.ub_lar_ad_plus_m : Formula 1 0 :=
  .forallE (.imp (gamma_infty_m .newest) (lar_assert_m adp_m))

theoremₛ LargeCardinal.ub_lar_ad_plus_closed_l : ub_lar_ad_plus_m.FreeClosed :=
  ⟨gamma_infty_m_freeClosed _ rfl,lar_assert_closed_l adp_m_freeClosed⟩

noncomputable def Axioms.ub_lar_ad_plus : Sentence :=
  Sentence.ofFormula ub_lar_ad_plus_m ub_lar_ad_plus_closed_l

theoremₛ ub_lar_ad_plus_axiom_sat_l :
    M.SatisfiesSentence Axioms.ub_lar_ad_plus ↔
      ∀ A, Gamma_infty_d hZF A → (lar_model_l hZF A).SatisfiesSentence Axioms.ad_plus := by
  rw [Structure.satisfiesSentence_iff]
  change (∀ f, Formula.satisfies (⟨Fin.elim0,f⟩ : Env M 0) ub_lar_ad_plus_m) ↔ _
  simp only [ub_lar_ad_plus_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,gamma_infty_sat_l hZF,
    lar_assert_sat_l hZF adp_m_freeClosed]
  exact ⟨fun h A => h (fun _ => A) A,fun h _ A => h A⟩

namespace InnerModel.Relative

/-- 在目标模型中已有 AD⁺ 时，背景只需 ZF。 -/
theoremₛ lar_dc_of_ad_plus_l {ω B A}
    (space : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B) (sub : M.MemberSubset A B)
    (adp : (lar_model_l hZF A).SatisfiesSentence Axioms.ad_plus) :
    (lar_model_l hZF A).SatisfiesSentence Axioms.dc_axiom :=
  (lar_dc_iff_real_l hZF space sub).mpr (ad_plus_dc_real_l (lar_model_zf_l hZF A) adp)

theoremₛ lar_ad_plus_dc_iff_l {ω B A}
    (space : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B) (sub : M.MemberSubset A B) :
    (lar_model_l hZF A).SatisfiesSentence Axioms.ad_plus_dc ↔
      (lar_model_l hZF A).SatisfiesSentence Axioms.ad_plus :=
  ad_plus_dc_axiom_sat_l.trans ⟨And.left,fun adp => ⟨adp,lar_dc_of_ad_plus_l hZF space sub adp⟩⟩

end InnerModel.Relative

/-- 只相对化一次。AD⁺ 与完整 DC 的集合量词都在同一个 Jensen 并类中解释。 -/
noncomputable def Axioms.ub_lar_ad_plus_dc : Sentence :=
  lar_all_s (gamma_infty_m .newest) (gamma_infty_m_freeClosed _ rfl) Axioms.ad_plus_dc

theoremₛ ub_lar_ad_plus_dc_axiom_sat_l :
    M.SatisfiesSentence Axioms.ub_lar_ad_plus_dc ↔
      ∀ A, Gamma_infty_d hZF A → (lar_model_l hZF A).SatisfiesSentence Axioms.ad_plus ∧
        (lar_model_l hZF A).SatisfiesSentence Axioms.dc_axiom :=
  (lar_all_sat_l hZF (gamma_infty_m_freeClosed .newest rfl) Axioms.ad_plus_dc
    (R := Gamma_infty_d hZF) (fun ρ => gamma_infty_sat_l hZF ρ .newest)).trans
      (forall_congr' fun _ => imp_congr_right fun _ => ad_plus_dc_axiom_sat_l)

include hZF in
theoremₛ ub_lar_ad_plus_dc_iff_l :
    M.SatisfiesSentence Axioms.ub_lar_ad_plus ↔ M.SatisfiesSentence Axioms.ub_lar_ad_plus_dc := by
  rw [ub_lar_ad_plus_axiom_sat_l hZF,ub_lar_ad_plus_dc_axiom_sat_l hZF]
  refine forall_congr' fun A => imp_congr_right fun ha => ?_
  obtain ⟨_,_,_,_,ub⟩ := ha
  exact ⟨fun h => ⟨h,lar_dc_of_ad_plus_l hZF ub.baire ub.sub h⟩,And.left⟩

/-- 将完整 DC 加入原结论不提高该闭句在 ZF 上的强度。 -/
noncomputable def Axioms.ub_lar_ad_plus_iff_dc : Sentence :=
  Sentence.equiv Axioms.ub_lar_ad_plus Axioms.ub_lar_ad_plus_dc

theoremₛ ub_lar_ad_plus_iff_dc_d :
    Definitional.Project.Derives ZF Axioms.ub_lar_ad_plus_iff_dc := by
  apply FirstOrderSemantics.complete_l
    (Logic.FirstOrder.Derives.theory_axiom ⟨_,.extensionality,rfl⟩)
  intro N z
  exact (Sentence.equiv_sat_l _ _).mpr (ub_lar_ad_plus_dc_iff_l z)

noncomputable def LargeCardinal.tc_lar_ad_dc_m : Formula 1 0 :=
  .forallE (.imp tc_hyp_m (.conj lar_ad_m (lar_assert_m dcr_axiom_m)))

noncomputable def Axioms.tc_lar_ad_dc : Sentence :=
  Sentence.ofFormula tc_lar_ad_dc_m
    ⟨tc_hyp_m_freeClosed,lar_ad_closed_l,lar_assert_closed_l dcr_axiom_m_freeClosed⟩

theoremₛ tc_lar_ad_dc_axiom_sat_l :
    M.SatisfiesSentence Axioms.tc_lar_ad_dc ↔
      ∀ A, Tc_hyp_d (kp_pair_l (ZF.modelsKP hZF)) A →
        (lar_model_l hZF A).SatisfiesSentence Axioms.ad_axiom ∧
        (lar_model_l hZF A).SatisfiesSentence Axioms.dc_real := by
  rw [Structure.satisfiesSentence_iff]
  change (∀ f, Formula.satisfies (⟨Fin.elim0,f⟩ : Env M 0) tc_lar_ad_dc_m) ↔ _
  simp only [tc_lar_ad_dc_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_conj_iff,
    tc_hyp_sat_l (kp_pair_l (ZF.modelsKP hZF)) hZF.1,lar_ad_sat_l hZF,lar_assert_sat_l hZF dcr_axiom_m_freeClosed]
  exact ⟨fun h A => h (fun _ => A) A,fun h _ A => h A⟩

namespace LargeCardinal

/-- 大基数、实数域和树判据一起放在蕴含式的前件。 -/
theoremₛ wd_tc_lar_ad_dc_d : Definitional.Project.Derives ZFC Axioms.tc_lar_ad_dc := by
  apply FirstOrderSemantics.complete_l
    (Logic.FirstOrder.Derives.theory_axiom ⟨_,.zf .extensionality,rfl⟩)
  intro M z
  apply (tc_lar_ad_dc_axiom_sat_l (ZFC.models_zf_l z)).mpr
  rintro A ⟨_,_,_,_,space,seq,bound,meas,trees⟩
  exact ⟨wd_tc_lar_ad_l z seq bound meas space trees,lar_dc_real_l z A⟩

end LargeCardinal
end YesMetaZFC.SetTheory
