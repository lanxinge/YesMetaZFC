import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.PureSecondIncompleteness
import YesMetaZFC.Model.SmallGraph.ZFC
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Pure

/-! # 纯隶属语言中 ZFC 加自身一致性及其否定的模型

良基小图模型的内部自然数都有标准数码，逐码检验给出正侧。
第二不完备定理与一阶完备性给出负侧，其中的矛盾证明码异于每个标准数码。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureProvability

open Nonlogical.BasicSetTheory PureModel PureSentenceTransfer PureFinalArithmetic
open PureFinalTransfer PureSourceCoding ReducedProofCodeSemantics
open _root_.YesMetaZFC.Automation.RelationalTranslation
open _root_.YesMetaZFC.Automation
open _root_.YesMetaZFC.Automation.NaturalRosserSemantics (binary_satisfies natural_graph_satisfies)
open _root_.YesMetaZFC.Model.SmallGraph

set_option autoImplicit false
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature Expansion.model
attribute [local irreducible] ReducedProofPresentation.presentation PureRosser.translate

universe u
variable {M : Structure.{0,0,0,u} ℒ}

/-- 对任意证明表示，模型给不可推导句子提供的自然数见证异于每个标准数码。 -/
theorem nonstandard_code_m {T U : Nonlogical.BasicSetTheory.SetTheory}
    (P : Delta1ProofPresentation T U) {N : Structure.{0,0,0,u} signature}
    (hN : Theory.Models N T) {ψ : SetSentence} (hd : ¬ Derives U [] ψ)
    (hb : ((NaturalProofPresentation.graph P.graph).provability (IntrinsicQuotation.quote ψ)).TrueIn N) :
    ∃ p, mem N p (w N) ∧ P.graph.condition.body.satisfies
      (templateEnv (.cons p (.cons ((IntrinsicQuotation.quote ψ).eval (Env.empty : Env N [] [])) .nil))) ∧
      ∀ n, p ≠ numeral N n := by
  obtain ⟨p, h⟩ := (Delta0ProofGraph.provability_satisfies (NaturalProofPresentation.graph P.graph)
    (Env.empty : Env N [] []) (IntrinsicQuotation.quote ψ)).mp hb
  obtain ⟨hp, hc⟩ := (natural_graph_satisfies (𝒩 := N) P.graph p _).mp h
  refine ⟨p, hp, hc, ?_⟩
  intro n he
  have hn : (P.code n ψ).TrueIn N := by
    apply (binary_satisfies P.graph.condition (Env.empty : Env N [] [])
      (finite_numeral_term n) (IntrinsicQuotation.quote ψ)).mpr
    subst p
    exact hc
  cases h : P.checked n ψ with
  | true => exact hd (P.checked_sound h)
  | false => exact (P.reject h).semantically_entails N hN hn

/-- 纯 ZFC 模型若相信一个外部不可推导的句子有证明，则有非标准码通过原检查器。 -/
theorem nonstandard_proof_m (hM : Theory.Models M theory) {φ : Sentence ℒ}
    (hd : ¬ Derives theory [] φ) (hb : (provable_m φ).TrueIn M) :
    ∃ p, mem (E hM).model p (w (E hM).model) ∧
      CodeProof (E hM).model p ((IntrinsicQuotation.quote (embed_m φ)).eval
        (Env.empty : Env (E hM).model [] [])) ∧ ∀ n, p ≠ numeral (E hM).model n := by
  let ψ := embed_m φ
  have hs : ¬ Derives intrinsic_zfc_theory [] ψ := fun h => hd ((derives_iff_m φ).mp h)
  have hb' := (PureRosser.translate_truth_iff hM (ReducedProvability.provable ψ)).mp hb
  exact nonstandard_code_m ReducedProofPresentation.presentation
    (N := (E hM).model) (PureZFCModels.models hM) (ψ := ψ) hs hb'

/-- 良基小图商本身满足 ZFC 加对象句子 Con(ZFC)。 -/
theorem sg_models_con_m :
    Theory.Models sg_model.{u} (Theory.insert consistency_m theory) := by
  refine Theory.models_insert.mpr ⟨?_, sg_models_zfc⟩
  intro hb
  obtain_dep ⟨p, hp, _, hn⟩ := nonstandard_proof_m (M := sg_model.{u}) sg_models_zfc
    (φ := .falsum) zfc_consistent hb
  obtain ⟨n, he⟩ := (PureStandardCut.std_acc_iff_m sg_models_zfc hp).mp (SG_set.mem_wf.apply p)
  exact hn n he

open HenkinSignature in
/-- 以 ¬Con(ZFC) 为种子完成 Henkin 理论，再把典范模型约化到纯隶属语言。 -/
theorem exists_model_not_con_m :
    ∃ M : Structure.{0,0,0,0} ℒ, Theory.Models M (Theory.insert (.neg consistency_m) theory) := by
  have B : Completeness.Henkin.Background (liftTheory theory) :=
    ⟨fun hf => zfc_consistent (Derives.lowerHenkin (sentence := .falsum) hf),
      fun hs => liftTheory_avoids hs⟩
  obtain_dep ⟨H, hH, hc⟩ := Completeness.Henkin.exists_countermodel_of_not_derives
    B PureRosserSchedule.target (liftFormula consistency_m)
    (fun h => second_incompleteness_m zfc_consistent (Derives.lowerHenkin h))
  exact ⟨henkinReduct H, Theory.models_insert.mpr
    ⟨fun h => hc ((trueIn_liftFormula consistency_m).mpr h), models_henkinReduct hH⟩⟩

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureProvability
