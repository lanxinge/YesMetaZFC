import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredCounterPayoff
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

/-! # ω 个 Woodin 及其上一个可测基数推出 L(A, ℝ) 满足 AD

A 是模型内部的拓扑泛 Baire 集。滤子空间给出的对称名同时沿查询树吸收
和正规测度尾迭代返回，两个解释都识别为 A 在测试实数上的限制。
取空谓词即得到原来的 L(ℝ) 决定性句子。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 对任意内部拓扑泛 Baire 集 A，真实的相对 Jensen 并类 L(A, ℝ) 满足 AD。 -/
theoremₛ wd_ub_lar_ad_l {ω η κ B τ A} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ)
    (top : Ds_baire_top_d I ω B τ) (ub : Ub_top_d hZF ω B τ A) :
    (lar_model_l hZF A).SatisfiesSentence Axioms.ad_axiom :=
  Classical.byContradiction (nm_lar_counterexample_close_l hZFC hw seq bound meas top ub)

/-- 不需另给柱拓扑或实数族的版本。 -/
theoremₛ wd_gamma_lar_ad_l {ω η κ A} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ) (ha : Gamma_infty_d hZF A) :
    (lar_model_l hZF A).SatisfiesSentence Axioms.ad_axiom := by
  obtain ⟨w,_,_,top,ub⟩ := ha
  have eq := ub.baire.1.eq_l (ZFC.models_zf_l hZFC).1 hw
  subst w
  exact wd_ub_lar_ad_l hZFC hw seq bound meas top ub

theoremₛ wd_lr_ad_l {ω A κ} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω A)
    (bound : M.IsSetFunctionFromTo I A ω κ) (meas : Measurable_d I κ) :
    M.SatisfiesSentence Axioms.lr_ad := by
  obtain ⟨o,empty,_⟩ := hw.1.1
  obtain ⟨_,_,top,ub⟩ := ub_empty_l hZF hw empty
  have had := wd_ub_lar_ad_l hZFC hw seq bound meas top ub
  rw [lar_model_empty_eq_l hZF empty] at had
  exact (lr_ad_axiom_sat_l hZF).mpr had

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 对象理论的两个闭句与推导 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Descriptive
universe u

variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M) in
set_predicate Wd_measured_d / wd_measured_m () bound in M using I :=
  ⟪∃ ω η κ, Formula.satisfies_isOmega_iff(ω) ∧ wd_sequence_sat_l(ω, η) ∧
    Formula.satisfies_isFunctionFromTo_iff(η, ω, κ) ∧ measurable_sat_l(κ)⟫

noncomputable def ub_lar_ad_m : Formula 1 0 :=
  .forallE (.imp (gamma_infty_m .newest) lar_ad_m)

theoremₛ ub_lar_ad_closed_l : ub_lar_ad_m.FreeClosed :=
  ⟨gamma_infty_m_freeClosed _ rfl,lar_ad_closed_l⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive LargeCardinal
universe u

noncomputable def Axioms.woodin_measurable : Sentence :=
  Sentence.ofFormula wd_measured_m wd_measured_m_freeClosed

noncomputable def Axioms.ub_lar_ad : Sentence :=
  Sentence.ofFormula ub_lar_ad_m ub_lar_ad_closed_l

theoremₛ wd_measured_axiom_sat_l {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)
    (hE : Extensional M) : M.SatisfiesSentence Axioms.woodin_measurable ↔ Wd_measured_d I := by
  rw [Structure.satisfiesSentence_iff]
  constructor
  · intro h
    obtain ⟨x⟩ := M.nonempty
    exact (wd_measured_sat_l I hE ⟨Fin.elim0, fun _ => x⟩).mp (h (fun _ => x))
  · exact fun h f => (wd_measured_sat_l I hE ⟨Fin.elim0, f⟩).mpr h

theoremₛ ub_lar_ad_axiom_sat_l {M : Structure.{u}} (hZF : M.Models ZF) :
    M.SatisfiesSentence Axioms.ub_lar_ad ↔
      ∀ A, Gamma_infty_d hZF A → (lar_model_l hZF A).SatisfiesSentence Axioms.ad_axiom := by
  rw [Structure.satisfiesSentence_iff]
  change (∀ f, Formula.satisfies (⟨Fin.elim0,f⟩ : Env M 0) ub_lar_ad_m) ↔ _
  simp only [ub_lar_ad_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,gamma_infty_sat_l hZF,
    lar_ad_sat_l hZF]
  exact ⟨fun h A => h (fun _ => A) A,fun h _ A => h A⟩

namespace ZFCWoodinMeasurable
inductive Axiom : Definitional.Project.Theory where
  | zfc {s : Sentence} : ZFC s → Axiom s
  | measured : Axiom Axioms.woodin_measurable
end ZFCWoodinMeasurable

noncomputable abbrev ZFCWoodinMeasurable : Definitional.Project.Theory := ZFCWoodinMeasurable.Axiom

theoremₛ ZFCWoodinMeasurable.models_iff_l {M : Structure.{u}} :
    M.Models ZFCWoodinMeasurable ↔
      ∃ z : M.Models ZFC, Wd_measured_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) := by
  constructor
  · intro h
    have z : M.Models ZFC := ⟨h.1,fun s hs => h.2 s (.zfc hs)⟩
    exact ⟨z,(wd_measured_axiom_sat_l _ h.1).mp (h.2 _ .measured)⟩
  · rintro ⟨z,large⟩
    refine ⟨z.1,fun s hs => ?_⟩
    cases hs with
    | zfc ax => exact z.2 _ ax
    | measured => exact (wd_measured_axiom_sat_l _ z.1).mpr large

namespace LargeCardinal

/-- 由 ZFC 与指定 Woodin 列及其上方可测基数的语义后果取得闭句推导。 -/
theoremₛ wd_measured_complete_l {s : Sentence}
    (proof : ∀ {M : Structure.{0}} (z : M.Models ZFC),
      Wd_measured_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) → M.SatisfiesSentence s) :
    Definitional.Project.Derives ZFCWoodinMeasurable s := by
  apply FirstOrderSemantics.complete_l
    (Logic.FirstOrder.Derives.theory_axiom ⟨_, .zfc (.zf .extensionality), rfl⟩)
  intro M h
  obtain ⟨z,large⟩ := ZFCWoodinMeasurable.models_iff_l.mp h
  exact proof z large

/-- 从原 ZFC 公理和一个大基数闭句，推导对所有泛 Baire 谓词的决定性。 -/
theoremₛ wd_ub_lar_ad_d : Definitional.Project.Derives ZFCWoodinMeasurable Axioms.ub_lar_ad := by
  apply wd_measured_complete_l
  rintro M z ⟨ω,η,κ,hw,seq,bound,meas⟩
  exact (ub_lar_ad_axiom_sat_l (ZFC.models_zf_l z)).mpr fun _ ha =>
    wd_gamma_lar_ad_l z hw seq bound meas ha

/-- 空谓词特例仍给出原来的无参闭句。 -/
theoremₛ wd_lr_ad_d : Definitional.Project.Derives ZFCWoodinMeasurable Axioms.lr_ad := by
  apply wd_measured_complete_l
  rintro M z ⟨ω,η,κ,hw,seq,bound,meas⟩
  exact wd_lr_ad_l z hw seq bound meas

end LargeCardinal
end YesMetaZFC.SetTheory
