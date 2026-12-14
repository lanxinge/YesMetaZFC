import YesMetaZFC.Model.ZFC.Pure.PureGraphCoverage
import YesMetaZFC.Model.Interpretation.DefinitionChain
import YesMetaZFC.Model.Interpretation.ModelClosure
import YesMetaZFC.Model.ZFC.Pure.PureCompletedStage

/-! # 旧阶段规格到最终纯扩张的统一传输

每个定义只在其构造阶段验证一次。两个分支分别汇入最终解释，
整条链的闭句、开放公式和函数值保持均由 Chain 的归纳定理给出。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureFinalTransfer
open PureModel Nonlogical.BasicSetTheory
open _root_.YesMetaZFC.Automation.RelationalTranslation
open _root_.YesMetaZFC.Automation.ModelClosure
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 400000
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature Expansion.model
universe x
noncomputable abbrev S := Nonlogical.BasicSetTheory.signature
variable {ℳ : Structure.{0,0,0,x} ℒ}
noncomputable abbrev E (hℳ : Theory.Models ℳ theory) := PureCompletedStage.expansion hℳ

/-- 把定义阶段的原规格沿链传输，在终点按原槽序关闭。 -/
theoremₛ close_m {ρ : S.SortSymbol → (ℒ).SortSymbol} {A B : Stage S ρ ℳ}
    (p : Chain A B) {free : SetContext} (φ : SetOpenFormula free)
    (hc : formulaCovered A.fc A.rc φ = true)
    (h : Curried free
      (fun a => φ.satisfies (templateEnv a : Env A.model.model [] free))) :
    (Metatheory.Formula.forall_close φ).satisfies (Env.empty : Env B.model.model [] []) :=
  close_of_values φ fun a => (p.transfer φ hc a).mp
    (Curried.apply h a)

variable (hℳ : Theory.Models ℳ theory)

private noncomputable abbrev stage {I : Interpretation S ℒ} {e : Expansion I ℳ}
    (fc : FunctionSymbol → Bool) (rc : RelationSymbol → Bool) (h : Realizes e) :
    Stage S I.sort ℳ := ⟨I.function, I.relation, fc, rc, e, h⟩

noncomputable abbrev atCompletedStage :=
  stage PureCompletedStage.functionCovered PureCompletedStage.relationCovered (PureCompletedStage.realizes hℳ)
noncomputable abbrev atLogicalStage :=
  stage PureLogicalStage.functionCovered PureLogicalStage.relationCovered (PureLogicalStage.realizes hℳ)
noncomputable abbrev atAllSchemaStage :=
  stage PureAllSchemaStage.functionCovered PureAllSchemaStage.relationCovered (PureAllSchemaStage.realizes hℳ)
noncomputable abbrev atTransformStage :=
  stage PureTransformStage.functionCovered PureTransformStage.relationCovered (PureTransformStage.realizes hℳ)
noncomputable abbrev atLogicalSchemaStage :=
  stage PureLogicalSchemaStage.functionCovered PureLogicalSchemaStage.relationCovered (PureLogicalSchemaStage.realizes hℳ)
noncomputable abbrev atRelatedStage :=
  stage PureRelatedStage.functionCovered PureRelatedStage.relationCovered (PureRelatedStage.realizes hℳ)
noncomputable abbrev atRelatedSyntaxStage :=
  stage PureRelatedSyntaxStage.functionCovered PureRelatedSyntaxStage.relationCovered (PureRelatedSyntaxStage.realizes hℳ)
noncomputable abbrev atStructureStage :=
  stage PureStructureStage.functionCovered PureStructureStage.relationCovered (PureStructureStage.realizes hℳ)
noncomputable abbrev atSyntaxStage :=
  stage PureSyntaxStage.functionCovered PureSyntaxStage.relationCovered (PureSyntaxStage.realizes hℳ)
noncomputable abbrev atRoundTwoStage :=
  stage PureRoundTwoStage.functionCovered PureRoundTwoStage.relationCovered (PureRoundTwoStage.realizes hℳ)
noncomputable abbrev atConcatenationStage :=
  stage PureConcatenationStage.functionCovered PureConcatenationStage.relationCovered (PureConcatenationStage.realizes hℳ)
noncomputable abbrev atNaturalDifferenceStage :=
  stage PureNaturalDifferenceStage.functionCovered PureNaturalDifferenceStage.relationCovered (PureNaturalDifferenceStage.realizes hℳ)
noncomputable abbrev atFiniteUniverseStage :=
  stage PureFiniteUniverseStage.functionCovered PureFiniteUniverseStage.relationCovered (PureFiniteUniverseStage.realizes hℳ)
noncomputable abbrev atSetStage :=
  stage PureSetStage.functionCovered PureNaturalRelations.relationCovered (PureSetStage.realizes hℳ)
noncomputable abbrev atArithmeticStage :=
  stage PureArithmeticStage.functionCovered PureNaturalRelations.relationCovered (PureArithmeticStage.realizes hℳ)
noncomputable abbrev atDifferenceStage :=
  stage PureDifferenceStage.functionCovered PureNaturalRelations.relationCovered (PureDifferenceStage.realizes hℳ)
noncomputable abbrev atSequenceStage :=
  stage PureSequenceStage.functionCovered PureNaturalRelations.relationCovered (PureSequenceStage.realizes hℳ)
noncomputable abbrev atCollectionStage :=
  stage PureCollectionStage.functionCovered PureNaturalRelations.relationCovered (PureCollectionStage.realizes hℳ)
noncomputable abbrev atNaturalRelations :=
  stage PureStageTwoBase.functionCovered PureNaturalRelations.relationCovered (PureStageTwoSemantics.realizes hℳ)
noncomputable abbrev atRoundOneRelations :=
  stage PureStageBase.functionCovered PureRoundOneRelations.relationCovered (PureStageSemantics.realizes hℳ)
noncomputable abbrev atValueStage :=
  stage PureRelatedStage.functionCovered PureValueStage.relationCovered (PureValueStage.realizes hℳ)

theoremₛ fromLogicalStage : Chain (atLogicalStage hℳ) (atCompletedStage hℳ) :=
  .step PureCompletedStage.prior_extension (.done _)
theoremₛ fromAllSchemaStage : Chain (atAllSchemaStage hℳ) (atCompletedStage hℳ) :=
  .step PureLogicalStage.prior_extension (fromLogicalStage hℳ)
theoremₛ fromTransformStage : Chain (atTransformStage hℳ) (atCompletedStage hℳ) :=
  .step PureAllSchemaStage.prior_extension (fromAllSchemaStage hℳ)
theoremₛ fromLogicalSchemaStage : Chain (atLogicalSchemaStage hℳ) (atCompletedStage hℳ) :=
  .step PureTransformStage.prior_extension (fromTransformStage hℳ)
theoremₛ fromRelatedStage : Chain (atRelatedStage hℳ) (atCompletedStage hℳ) :=
  .step PureLogicalSchemaStage.prior_extension (fromLogicalSchemaStage hℳ)
theoremₛ fromRelatedSyntaxStage : Chain (atRelatedSyntaxStage hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (fromRelatedStage hℳ)
theoremₛ fromStructureStage : Chain (atStructureStage hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (fromRelatedSyntaxStage hℳ)
theoremₛ fromSyntaxStage : Chain (atSyntaxStage hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (fromStructureStage hℳ)
theoremₛ fromRoundTwoStage : Chain (atRoundTwoStage hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (fromSyntaxStage hℳ)
theoremₛ fromConcatenationStage : Chain (atConcatenationStage hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (fromRoundTwoStage hℳ)
theoremₛ fromNaturalDifferenceStage : Chain (atNaturalDifferenceStage hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (fromConcatenationStage hℳ)
theoremₛ fromFiniteUniverseStage : Chain (atFiniteUniverseStage hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (fromNaturalDifferenceStage hℳ)
theoremₛ fromSetStage : Chain (atSetStage hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (fromFiniteUniverseStage hℳ)
theoremₛ fromArithmeticStage : Chain (atArithmeticStage hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (fromSetStage hℳ)
theoremₛ fromDifferenceStage : Chain (atDifferenceStage hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (fromArithmeticStage hℳ)
theoremₛ fromSequenceStage : Chain (atSequenceStage hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (fromDifferenceStage hℳ)
theoremₛ fromCollectionStage : Chain (atCollectionStage hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (fromSequenceStage hℳ)
theoremₛ fromNaturalRelations : Chain (atNaturalRelations hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (fromCollectionStage hℳ)
theoremₛ fromRoundOneRelations : Chain (atRoundOneRelations hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (fromNaturalRelations hℳ)
theoremₛ fromValueStage : Chain (atValueStage hℳ) (atCompletedStage hℳ) :=
  .step (by apply extend_m <;> rfl) (.done _)

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureFinalTransfer
