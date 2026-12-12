import YesMetaZFC.Model.ZFC.Pure.PureGraphCoverage
import YesMetaZFC.Model.Interpretation.RelationalInheritance
import YesMetaZFC.Model.ZFC.Pure.PureLogicalStage
import YesMetaZFC.Model.ZFC.Pure.PureValueStage

/-! # 有限支撑基全部符号的实际纯解释

在逻辑闭包阶段加入两个求值关系。两条分支的原公理由扩张链统一传入。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureCompletedStage
open PureModel
open _root_.YesMetaZFC.Automation.RelationalTranslation
open Nonlogical.BasicSetTheory FormalSystem
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 400000
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature Expansion.model
universe x
noncomputable abbrev S := Nonlogical.BasicSetTheory.signature
noncomputable abbrev s := SetSort.set
variable {ℳ : Structure.{0,0,0,x} ℒ}

noncomputable def interpretation : Interpretation S ℒ where
  sort := fun _ => setSort
  function := PureLogicalStage.interpretation.function
  relation symbol := match symbol with
    | .termValue => PureValueFixedPoint.termGraph
    | .termListValue => PureValueFixedPoint.listGraph
    | symbol => PureLogicalStage.interpretation.relation symbol
noncomputable def functionCovered := PureLogicalStage.functionCovered
noncomputable def relationCovered : RelationSymbol → Bool
  | .termValue | .termListValue => true
  | symbol => PureLogicalStage.relationCovered symbol

/-- 当前扩张保留上一完整阶段的覆盖与实际图。 -/
theorem prior_extension : CoveredExtension PureLogicalStage.interpretation interpretation.function interpretation.relation
    PureLogicalStage.functionCovered PureLogicalStage.relationCovered functionCovered relationCovered := by
  apply extend_m <;> rfl

theorem functional (hℳ : Theory.Models ℳ theory) : Functional interpretation ℳ := by
  exact PureLogicalStage.functional hℳ
noncomputable def expansion (hℳ : Theory.Models ℳ theory) : Expansion interpretation ℳ :=
  _root_.YesMetaZFC.Automation.RelationalTranslation.expansion (functional hℳ)
theorem realizes (hℳ : Theory.Models ℳ theory) : Realizes (expansion hℳ) := expansion_realizes (functional hℳ)

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureCompletedStage
