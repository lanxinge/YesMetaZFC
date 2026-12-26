import YesMetaZFC.SetTheory.InnerModel.Relative.LarDCExact
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.RecoverComparisons
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.LarPlus
open scoped YesMetaZFC.Tactic.Slim

/-! # ω 个 Woodin 及其上一个可测基数推出 L(A, ℝ) 满足 AD⁺ + DC

先把逐坐标互补树假设下的结论从可数背景反射到任意模型。再把拓扑泛
Baire 性送入原来的乘积检验，用原谓词的双向查询取得逐坐标互补树。
主定理 wd_ub_lar_ad_plus_dc_d 在原来的大基数理论中直接复用 AD⁺ 推导，
再用 ZF 已证的闭句等价取得完整 DC。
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

/-! ## AD⁺ 与完整 DC -/

/-- 每个坐标各有覆盖树时，实数集参数满足内部 DC 的提升条件。 -/
theoremₛ wd_tc_lar_ad_plus_dc_l {ω η κ B A} (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ)
    (base : Baire_d I ω B) (set : Tc_each_d I ω η B A) :
    (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus_dc :=
  (lar_ad_plus_dc_iff_l Z base set.1).mpr (wd_tc_lar_ad_plus_l CM seq bound meas base set)

/-- 给定原柱拓扑和泛 Baire 见证时直接使用。 -/
theoremₛ wd_ub_lar_ad_plus_dc_l {ω η κ B τ A} (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ)
    (top : Ds_baire_top_d I ω B τ) (ub : Ub_top_d Z ω B τ A) :
    (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus_dc :=
  (lar_ad_plus_dc_iff_l Z ub.baire ub.sub).mpr (wd_ub_lar_ad_plus_l CM seq bound meas top ub)

/-- 主定理的模型论形式。参数资格在背景中判断，两项结论都在 L(A, ℝ) 内解释。 -/
theoremₛ wd_gamma_lar_ad_plus_dc_l {ω η κ A} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ) (ha : Gamma_infty_d Z A) :
    (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus_dc := by
  obtain ⟨w,_,_,top,ub⟩ := ha
  obtain rfl := ub.baire.1.eq_l Z.1 hw
  exact wd_ub_lar_ad_plus_dc_l CM seq bound meas top ub

theoremₛ wd_lr_ad_plus_dc_l {ω η κ} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ) :
    (InnerModel.Relative.lr_model_l Z).SatisfiesSentence Axioms.ad_plus_dc := by
  obtain ⟨o,empty,_⟩ := hw.1.1
  obtain ⟨_,_,top,ub⟩ := ub_empty_l Z hw empty
  rw [← lar_model_empty_eq_l Z empty]
  exact wd_ub_lar_ad_plus_dc_l CM seq bound meas top ub

/-- 先对任意两个闭句证明消去规则，以免展开相对化后的公式。 -/
private theoremₛ wd_equiv_d (p q : Sentence) (h : Definitional.Project.Derives ZF (Sentence.equiv p q))
    (hp : Definitional.Project.Derives ZFCWoodinMeasurable p) :
    Definitional.Project.Derives ZFCWoodinMeasurable q := by
  have ext : Logic.FirstOrder.Theory.Extends (fo_theory ZFCWoodinMeasurable) (fo_theory ZF) := by
    rintro _ ⟨s,h,rfl⟩
    exact ⟨s,.zfc (.zf h),rfl⟩
  exact Logic.FirstOrder.Derives.iff_elim_left (left := fo_sentence p) (right := fo_sentence q)
    (Logic.FirstOrder.Derives.theory_weaken ext h) hp

/-- 主定理。把 ZF 中的等价推导搬到原大基数理论，直接对 AD⁺ 推导消去双条件。 -/
theoremₛ wd_ub_lar_ad_plus_dc_d :
    Definitional.Project.Derives ZFCWoodinMeasurable Axioms.ub_lar_ad_plus_dc :=
  wd_equiv_d Axioms.ub_lar_ad_plus Axioms.ub_lar_ad_plus_dc ub_lar_ad_plus_iff_dc_d wd_ub_lar_ad_plus_d

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private noncomputable def lr_sentence_l (s : Sentence) : Sentence :=
  Sentence.ofFormula (lr_assert_m s.formula) (lr_assert_closed_l s.freeClosed)

private theoremₛ lr_sentence_sat_l (s : Sentence) :
    M.SatisfiesSentence (lr_sentence_l s) ↔
      (InnerModel.Relative.lr_model_l Z).SatisfiesSentence s := by
  obtain ⟨x⟩ := M.nonempty
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => x⟩
  exact (Sentence.sat_at_l _ ρ).symm.trans (lr_assert_sat_l Z s.freeClosed ρ)

noncomputable def Axioms.lr_ad_plus : Sentence := lr_sentence_l Axioms.ad_plus
noncomputable def Axioms.lr_ad_plus_dc : Sentence := lr_sentence_l Axioms.ad_plus_dc

theoremₛ lr_ad_plus_axiom_sat_l :
    M.SatisfiesSentence Axioms.lr_ad_plus ↔
      (InnerModel.Relative.lr_model_l Z).SatisfiesSentence Axioms.ad_plus :=
  lr_sentence_sat_l Z _

theoremₛ lr_ad_plus_dc_axiom_sat_l :
    M.SatisfiesSentence Axioms.lr_ad_plus_dc ↔
      (InnerModel.Relative.lr_model_l Z).SatisfiesSentence Axioms.ad_plus_dc :=
  lr_sentence_sat_l Z _

/-- 逐坐标检验的两个闭句均将大基数条件置于前件中。 -/
noncomputable def Axioms.tc_lar_ad_plus : Sentence :=
  lar_all_s tc_hyp_m tc_hyp_m_freeClosed Axioms.ad_plus

noncomputable def Axioms.tc_lar_ad_plus_dc : Sentence :=
  lar_all_s tc_hyp_m tc_hyp_m_freeClosed Axioms.ad_plus_dc

theoremₛ tc_lar_ad_plus_axiom_sat_l :
    M.SatisfiesSentence Axioms.tc_lar_ad_plus ↔ ∀ A, Tc_hyp_d (kp_pair_l (ZF.modelsKP Z)) A →
      (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus :=
  lar_all_sat_l Z tc_hyp_m_freeClosed Axioms.ad_plus (tc_hyp_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1)

theoremₛ tc_lar_ad_plus_dc_axiom_sat_l :
    M.SatisfiesSentence Axioms.tc_lar_ad_plus_dc ↔ ∀ A, Tc_hyp_d (kp_pair_l (ZF.modelsKP Z)) A →
      (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus_dc :=
  lar_all_sat_l Z tc_hyp_m_freeClosed Axioms.ad_plus_dc (tc_hyp_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1)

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

theoremₛ wd_tc_lar_ad_plus_dc_d : Definitional.Project.Derives ZFC Axioms.tc_lar_ad_plus_dc := by
  apply FirstOrderSemantics.complete_l
    (Logic.FirstOrder.Derives.theory_axiom ⟨_,.zf .extensionality,rfl⟩)
  intro M z
  apply (tc_lar_ad_plus_dc_axiom_sat_l (ZFC.models_zf_l z)).mpr
  rintro A ⟨_,_,_,_,space,seq,bound,meas,trees⟩
  exact wd_tc_lar_ad_plus_dc_l z seq bound meas space trees

theoremₛ wd_lr_ad_plus_dc_d :
    Definitional.Project.Derives ZFCWoodinMeasurable Axioms.lr_ad_plus_dc := by
  apply wd_measured_complete_l
  rintro M z ⟨ω,η,κ,hw,seq,bound,meas⟩
  exact (lr_ad_plus_dc_axiom_sat_l (ZFC.models_zf_l z)).mpr (wd_lr_ad_plus_dc_l z hw seq bound meas)

end LargeCardinal
end YesMetaZFC.SetTheory
