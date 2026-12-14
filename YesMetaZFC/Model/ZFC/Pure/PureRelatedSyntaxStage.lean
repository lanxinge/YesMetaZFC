import YesMetaZFC.Model.Interpretation.RelationalTransfer
import YesMetaZFC.Model.ZFC.Pure.PureRelatedSyntaxFixedPoint

/-! # 三个相关语法谓词的模型扩张

函数解释沿用前一阶段；每个符号集选择其内部不动点，三个关系取相应切片。
原递归定义实例由不动点方程证明，而非将循环正文当作非递归定义展开。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureRelatedSyntaxStage
open PureModel PureNaturalInduction PureRelatedSyntaxOperator PureRelatedSyntaxFixedPoint
open PureSyntaxOperator (Kind tuple)
open _root_.YesMetaZFC.Automation.RelationalTranslation
open _root_.YesMetaZFC.Automation
open Nonlogical.BasicSetTheory
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature Expansion.model
universe x
noncomputable abbrev S := Nonlogical.BasicSetTheory.signature
noncomputable abbrev s := SetSort.set
variable {ℳ : Structure.{0,0,0,x} ℒ}


noncomputable def interpretation : Interpretation S ℒ := { PureStructureStage.interpretation with
  relation := fun symbol => match symbol with
    | .isRelatedTermCodeAt => graph2 .term
    | .isRelatedTermListCodeAt => graph3
    | .isRelatedFormulaCodeAt => graph2 .formula
    | symbol => PureStructureStage.interpretation.relation symbol }

noncomputable def functionCovered := PureStructureStage.functionCovered
noncomputable def relationCovered : RelationSymbol → Bool
  | .isRelatedTermCodeAt | .isRelatedTermListCodeAt | .isRelatedFormulaCodeAt => true
  | symbol => PureStructureStage.relationCovered symbol

theoremₛ functional (hℳ : Theory.Models ℳ theory) : Functional interpretation ℳ := by
  exact PureStructureStage.functional (ℳ := ℳ) hℳ

noncomputable def expansion (hℳ : Theory.Models ℳ theory) : Expansion interpretation ℳ where
  function symbol args := match symbol,args with
    | .relatedNonlogicalSymbolSet,.nil => (E hℳ).function .omega .nil
    | symbol,args => (E hℳ).function symbol args
  relation symbol args := match symbol,args with
    | .isRelatedTermCodeAt,.cons symbols (.cons depth (.cons code .nil)) => membership ℳ (tuple hℳ .term depth (zero hℳ) code) (state hℳ symbols)
    | .isRelatedTermListCodeAt,.cons symbols (.cons depth (.cons length (.cons code .nil))) => membership ℳ (tuple hℳ .termList depth length code) (state hℳ symbols)
    | .isRelatedFormulaCodeAt,.cons symbols (.cons depth (.cons code .nil)) => membership ℳ (tuple hℳ .formula depth (zero hℳ) code) (state hℳ symbols)
    | symbol,args => (PureStructureStage.expansion hℳ).relation symbol args

theoremₛ realizes (hℳ) : Realizes (expansion hℳ) where
  function := by
    refine update_m SyntaxEncode.function_roundtrip [.relatedNonlogicalSymbolSet]
      (PureRoundTwoStage.realizes (ℳ := ℳ) hℳ).function ?_ ?_
    · rfl
    · intro args output
      cases args
      exact (PureRoundTwoStage.realizes (ℳ := ℳ) hℳ).function .omega .nil output
  relation := by
    refine update_m SyntaxEncode.relation_roundtrip
      [.isRelatedTermCodeAt, .isRelatedTermListCodeAt, .isRelatedFormulaCodeAt]
      (PureStructureStage.realizes (ℳ := ℳ) hℳ).relation ?_ ?_
    · rfl
    · refine ⟨?_, ?_, ?_⟩ <;> intro args
      · match args with
        | .cons σ (.cons d (.cons c .nil)) => balance [graph2_correct]
      · match args with
        | .cons σ (.cons d (.cons n (.cons c .nil))) => balance [graph3_correct]
      · match args with
        | .cons σ (.cons d (.cons c .nil)) => balance [graph2_correct]

/-- 原递归正文中所有递归调用均携带当前符号集，故逐参数不动点可装配为整个关系解释。 -/
theoremₛ condition_satisfaction (hℳ) (kind : Kind) (symbols depth length code : Carrier ℳ) :
    (condition kind).satisfies (templateEnv (.cons depth (.cons length (.cons code (.cons symbols .nil)))) : Env (expansion hℳ).model [] [s,s,s,s]) ↔
      Condition hℳ (state hℳ symbols) kind symbols depth length code := by
  -- 正文没有使用新增的符号集常量，可以保留当前关系并换回算子的函数解释。
  let J := regraph interpretation PureRoundTwoStage.interpretation.function interpretation.relation
  let N : Expansion J ℳ := ⟨(E hℳ).function, (expansion hℳ).relation⟩
  have hN : Realizes N := ⟨(PureRoundTwoStage.realizes hℳ).function, (realizes hℳ).relation⟩
  let args : Values (E hℳ).model.Carrier [s,s,s,s] :=
    .cons depth (.cons length (.cons code (.cons symbols .nil)))
  have h := transfer_covered interpretation J.function J.relation
    (expansion hℳ) (realizes hℳ) N hN PureRoundTwoStage.functionCovered (fun _ => true)
    (agree_m _ _ SyntaxEncode.function_roundtrip rfl) (fun _ _ => rfl)
    (condition kind) (by cases kind <;> rfl) args
  have e := PredicateExpansion.evaluate_correct (M := (E hℳ).model)
    (expansion hℳ).relation (templateEnv args) (condition kind)
  rw [← PredicateExpansion.with_templateEnv] at e
  refine h.trans (e.trans ?_)
  cases kind <;> apply_rfl

theoremₛ term_definition (hℳ symbols depth code) :
    (FormalSystem.related_term_code_at_definition_instance (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))).satisfies
      (templateEnv (.cons symbols (.cons depth (.cons code .nil))) : Env (expansion hℳ).model [] [s,s,s]) := by
  refine ((equation hℳ .term symbols depth (zero hℳ) code).trans
    (condition_satisfaction hℳ .term symbols depth (zero hℳ) code).symm).trans ?_
  exact and_iff_right (zero_eq hℳ).symm

theoremₛ term_list_definition (hℳ symbols depth length code) :
    (FormalSystem.related_term_list_code_at_definition_instance (.fvar .here) (.fvar (.there .here))
      (.fvar (.there (.there .here))) (.fvar (.there (.there (.there .here))))).satisfies
      (templateEnv (.cons symbols (.cons depth (.cons length (.cons code .nil)))) : Env (expansion hℳ).model [] [s,s,s,s]) := by
  exact (equation hℳ .termList symbols depth length code).trans
    (condition_satisfaction hℳ .termList symbols depth length code).symm

theoremₛ formula_definition (hℳ symbols depth code) :
    (FormalSystem.related_formula_code_at_definition_instance (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))).satisfies
      (templateEnv (.cons symbols (.cons depth (.cons code .nil))) : Env (expansion hℳ).model [] [s,s,s]) := by
  refine ((equation hℳ .formula symbols depth (zero hℳ) code).trans
    (condition_satisfaction hℳ .formula symbols depth (zero hℳ) code).symm).trans ?_
  refine (and_iff_right (zero_eq hℳ).symm).trans ?_
  simp only [related_formula_code_at_condition, related_formula_binary_condition,
    related_formula_predicate_condition, related_formula_negation_condition,
    related_formula_implication_condition, related_formula_universal_condition,
    Formula.satisfies, Formula.satisfies_existsFreeTop] <;> apply_rfl

theoremₛ dependencies_covered (kind) : formulaCovered functionCovered relationCovered (condition kind) = true := by cases kind <;> rfl

/-- 旧正文的纯翻译相同就可在新阶段逐参数传输。 -/
theoremₛ transfer (hℳ) {parameters} (body : Formula S [] parameters)
    (hTranslate : openFormula interpretation body = openFormula PureStructureStage.interpretation body)
    (args : Values (expansion hℳ).model.Carrier parameters) :
    body.satisfies (templateEnv args : Env (PureStructureStage.expansion hℳ).model [] parameters) ↔
      body.satisfies (templateEnv args : Env (expansion hℳ).model [] parameters) := by
  exact transfer_regraph (ℳ := ℳ) PureStructureStage.interpretation interpretation.function interpretation.relation
    (PureStructureStage.expansion (ℳ := ℳ) hℳ) (PureStructureStage.realizes (ℳ := ℳ) hℳ)
    (expansion (ℳ := ℳ) hℳ) (realizes (ℳ := ℳ) hℳ) body hTranslate args

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureRelatedSyntaxStage
