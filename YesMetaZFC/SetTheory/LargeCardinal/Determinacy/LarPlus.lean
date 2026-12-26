import YesMetaZFC.SetTheory.Descriptive.Game.ADPlus
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.CollapseTest
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.LReal
open scoped YesMetaZFC.Tactic.Slim

/-! # L(A, ℝ) 中的加强决定性闭句

外部泛 Baire 条件和大基数句均沿用原来的定义。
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
