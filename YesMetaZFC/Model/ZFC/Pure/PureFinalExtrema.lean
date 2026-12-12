import YesMetaZFC.Model.ZFC.Pure.PureFinalTransfer

/-! # 最终扩张中的三个原极值公理 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureFinalExtrema
open PureModel Nonlogical.BasicSetTheory PureFinalTransfer
open _root_.YesMetaZFC.Automation.RelationalTranslation
open _root_.YesMetaZFC.Automation.ModelClosure
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 400000
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature Expansion.model
universe x
noncomputable abbrev S := Nonlogical.BasicSetTheory.signature
variable {ℳ : Structure.{0,0,0,x} ℒ}

theorem minimum_linear_order (hℳ : Theory.Models ℳ theory) :
    minimum_linear_order_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromNaturalRelations hℳ) _ rfl fun output subset carrier relation =>
    PureStageTwoSemantics.minimum_definition_correct hℳ relation carrier subset output

theorem minimum_natural_order (hℳ : Theory.Models ℳ theory) :
    minimum_natural_order_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromNaturalRelations hℳ) _ rfl fun output subset carrier relation =>
    PureStageTwoSemantics.minimum_natural_definition_correct hℳ relation carrier subset output

theorem maximum_natural_order (hℳ : Theory.Models ℳ theory) :
    maximum_natural_order_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromNaturalRelations hℳ) _ rfl fun output subset carrier relation =>
    PureStageTwoSemantics.maximum_natural_definition_correct hℳ relation carrier subset output

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureFinalExtrema
