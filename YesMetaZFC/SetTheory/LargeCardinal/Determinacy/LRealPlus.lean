import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.RecoverComparisons
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.LarPlus
open scoped YesMetaZFC.Tactic.Slim

/-! # ω 个 Woodin 及其上一个可测基数推出 L(A, ℝ) 满足 AD⁺

先把逐坐标互补树假设下的结论从可数背景反射到任意模型。再把拓扑泛
Baire 性送入原来的乘积检验，用原谓词的双向查询取得逐坐标互补树。
最终从与 AD 定理完全相同的大基数理论得到对象语言闭句推导。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 每项 Woodin 分别有一对覆盖树已足够。无需给整列另设统一选树函数。 -/
theoremₛ wd_tc_lar_ad_plus_l {ω η κ B A} (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ)
    (base : Baire_d I ω B) (set : Tc_each_d I ω η B A) :
    (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus := by
  have valid (N : Structure.{u}) (z : N.Models ZFC) (s : Nat → N.Domain) (onto : Function.Surjective s)
      (ρ : Env N 1) (hyp : Formula.satisfies ρ tc_hyp_m) :
      Formula.satisfies ρ (lar_assert_m adp_m) := by
    have ze := ZFC.models_zf_l z
    obtain ⟨_,_,_,_,space,chain,fn,measure,trees⟩ := (tc_hyp_sat_l (kp_pair_l (ZF.modelsKP ze)) ze.1 ρ).mp hyp
    exact (lar_assert_sat_l ze adp_m_freeClosed ρ).mpr (wd_tc_plus_countable_l z s onto chain fn measure space trees)
  let ρ : Env M 1 := envₛ[A]
  exact (lar_assert_sat_l Z adp_m_freeClosed ρ).mp (FirstOrderSemantics.countable_consequence_l _ _
    tc_hyp_m_freeClosed (lar_assert_closed_l adp_m_freeClosed) valid CM ρ
    ((tc_hyp_sat_l I Z.1 ρ).mpr ⟨ω,η,κ,B,base,seq,bound,meas,set⟩))

/-- 原乘积的逐前缀稠密判定足以推出加强决定性。 -/
theoremₛ wd_regular_lar_ad_plus_l {ω η κ B A} (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ)
    (reg : Rp_regular_d Z ω η B A) : (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus :=
  wd_tc_lar_ad_plus_l CM seq bound meas reg.baire (((nm_literal_l CM seq bound meas reg).set_l CM).each_l CM)

/-- 原柱拓扑下的泛 Baire 谓词。 -/
theoremₛ wd_ub_lar_ad_plus_l {ω η κ B τ A} (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ)
    (top : Ds_baire_top_d I ω B τ) (ub : Ub_top_d Z ω B τ A) :
    (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus := by
  exact wd_regular_lar_ad_plus_l CM seq bound meas (ub_regular_l Z top ub)

/-- 对模型内部 Γ∞ 中的每个 A，实际的相对 Jensen 并类满足 AD⁺。 -/
theoremₛ wd_gamma_lar_ad_plus_l {ω η κ A} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ) (ha : Gamma_infty_d Z A) :
    (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus := by
  obtain ⟨w,_,_,top,ub⟩ := ha
  have eq := ub.baire.1.eq_l Z.1 hw
  subst w
  exact wd_ub_lar_ad_plus_l CM seq bound meas top ub

theoremₛ wd_lr_ad_plus_l {ω η κ} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ) :
    (InnerModel.Relative.lr_model_l Z).SatisfiesSentence Axioms.ad_plus := by
  obtain ⟨o,empty,_⟩ := hw.1.1
  obtain ⟨_,_,top,ub⟩ := ub_empty_l Z hw empty
  rw [← lar_model_empty_eq_l Z empty]
  exact wd_ub_lar_ad_plus_l CM seq bound meas top ub

/-- 大基数前提直接沿用原 AD 定理的 ZFCWoodinMeasurable。 -/
theoremₛ wd_ub_lar_ad_plus_d : Definitional.Project.Derives ZFCWoodinMeasurable Axioms.ub_lar_ad_plus := by
  apply wd_measured_complete_l
  rintro M z ⟨ω,η,κ,hw,seq,bound,meas⟩
  exact (ub_lar_ad_plus_axiom_sat_l (ZFC.models_zf_l z)).mpr fun _ ha =>
    wd_gamma_lar_ad_plus_l z hw seq bound meas ha

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

noncomputable def Axioms.lr_ad_plus : Sentence :=
  Sentence.ofFormula (lr_assert_m adp_m) (lr_assert_closed_l adp_m_freeClosed)

/-- 树判据的闭句也将大基数假设写在前件里。 -/
noncomputable def Axioms.tc_lar_ad_plus : Sentence :=
  Sentence.ofFormula (.forallE (.imp tc_hyp_m (lar_assert_m adp_m)))
    ⟨tc_hyp_m_freeClosed,lar_assert_closed_l adp_m_freeClosed⟩

theoremₛ lr_ad_plus_axiom_sat_l :
    M.SatisfiesSentence Axioms.lr_ad_plus ↔
      (InnerModel.Relative.lr_model_l Z).SatisfiesSentence Axioms.ad_plus := by
  rw [Structure.satisfiesSentence_iff]
  obtain ⟨x⟩ := M.nonempty
  exact ⟨fun h => (lr_assert_sat_l Z adp_m_freeClosed ⟨Fin.elim0,fun _ => x⟩).mp (h _),
    fun h f => (lr_assert_sat_l Z adp_m_freeClosed ⟨Fin.elim0,f⟩).mpr h⟩

theoremₛ tc_lar_ad_plus_axiom_sat_l :
    M.SatisfiesSentence Axioms.tc_lar_ad_plus ↔ ∀ A, Tc_hyp_d (kp_pair_l (ZF.modelsKP Z)) A →
      (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus := by
  rw [Structure.satisfiesSentence_iff]
  simp only [Axioms.tc_lar_ad_plus,Sentence.ofFormula,Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff,tc_hyp_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1,
    lar_assert_sat_l Z adp_m_freeClosed]
  exact ⟨fun h A => h (fun _ => A) A,fun h _ A => h A⟩

namespace LargeCardinal

/-- 各坍缩分别有一对树的版本。 -/
theoremₛ wd_tc_lar_ad_plus_d : Definitional.Project.Derives ZFC Axioms.tc_lar_ad_plus := by
  apply FirstOrderSemantics.complete_l
    (Logic.FirstOrder.Derives.theory_axiom ⟨_,.zf .extensionality,rfl⟩)
  intro M z
  apply (tc_lar_ad_plus_axiom_sat_l (ZFC.models_zf_l z)).mpr
  rintro A ⟨_,_,_,_,space,seq,bound,meas,trees⟩
  exact wd_tc_lar_ad_plus_l z seq bound meas space trees

/-- 无外加谓词的闭句。 -/
theoremₛ wd_lr_ad_plus_d : Definitional.Project.Derives ZFCWoodinMeasurable Axioms.lr_ad_plus := by
  apply wd_measured_complete_l
  rintro M z ⟨ω,η,κ,hw,seq,bound,meas⟩
  exact (lr_ad_plus_axiom_sat_l (ZFC.models_zf_l z)).mpr (wd_lr_ad_plus_l z hw seq bound meas)

end LargeCardinal
end YesMetaZFC.SetTheory
