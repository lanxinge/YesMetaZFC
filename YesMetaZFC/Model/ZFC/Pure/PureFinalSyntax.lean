import YesMetaZFC.Model.ZFC.Pure.PureFinalTransfer

/-! # 最终扩张中的语法、逻辑与求值公理闭句

保留原闭句的合取结构与参数顺序；此前最小不动点方程在所有对象参数上成立。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureFinalSyntax
open PureModel Nonlogical.BasicSetTheory FormalSystem PureFinalTransfer
open _root_.YesMetaZFC.Automation.RelationalTranslation
open _root_.YesMetaZFC.Automation.ModelClosure
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 400000
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature Expansion.model
universe x
noncomputable abbrev S := Nonlogical.BasicSetTheory.signature
noncomputable abbrev s := SetSort.set
variable {ℳ : Structure.{0,0,0,x} ℒ}

/-- 将参数列倒序放入闭包的自由上下文，逐项保持原有排序。 -/
private def rev_args {σ : Signature.{0,0,0}} : (Γ : SortContext σ) → Arguments σ [] Γ.reverse Γ
  | [] => .nil
  | a :: Γ => by
    rw [List.reverse_cons]
    exact .cons (.fvar (Variable.last Γ.reverse a))
      ((rev_args Γ).renameFree fun x => x.appendRight a)

/-- 在开放公式上核对槽序，再用代入语义关闭，避免展开整棵公式求值。 -/
private theorem close_rev {𝒩 : Structure.{0,0,0,x} S} {Γ : SetContext}
    (φ : SetOpenFormula Γ)
    (h : Curried Γ (fun v => φ.satisfies (templateEnv v : Env 𝒩 [] Γ)))
    {ψ : SetOpenFormula Γ.reverse} (e : φ.substituteFree (argumentsSubstitution (rev_args Γ)) = ψ) :
    (Metatheory.Formula.forall_close ψ).satisfies (Env.empty : Env 𝒩 [] []) := by
  subst ψ
  apply (forall_close_iff _).mpr
  intro η
  rw [Formula.satisfies_substituteFree]
  exact (all_environments φ).mp (fun v => h.apply v) _

theorem structural_syntax (hℳ : Theory.Models ℳ theory) :
    structural_syntax_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply ((fromSyntaxStage hℳ).closed _ (by dsimp only [atSyntaxStage]; decide +kernel)).mp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine close_rev (Γ := [s,s])
      (term_code_at_definition_instance vₘ[.here] vₘ[.there .here]) ?_ ?_
    · exact PureSyntaxStage.term_definition hℳ
    · rw [term_code_at_definition_instance_substituteFree] <;> rfl
  · refine close_rev (Γ := [s,s,s])
      (term_list_code_at_definition_instance vₘ[.here] vₘ[.there .here] vₘ[.there (.there .here)]) ?_ ?_
    · exact PureSyntaxStage.term_list_definition hℳ
    · rw [term_list_code_at_definition_instance_substituteFree] <;> rfl
  · refine close_rev (Γ := [s,s])
      (formula_code_at_definition_instance vₘ[.here] vₘ[.there .here]) ?_ ?_
    · exact PureSyntaxStage.formula_definition hℳ
    · rw [formula_code_at_definition_instance_substituteFree] <;> rfl

theorem related_term (hℳ : Theory.Models ℳ theory) :
    related_term_code_at_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply ((fromRelatedSyntaxStage hℳ).closed _ (by dsimp only [atRelatedSyntaxStage]; decide +kernel)).mp
  refine close_rev (Γ := [s,s,s])
    (related_term_code_at_definition_instance vₘ[.here] vₘ[.there .here] vₘ[.there (.there .here)]) ?_ ?_
  · exact PureRelatedSyntaxStage.term_definition hℳ
  · rw [related_term_code_at_definition_instance_substituteFree] <;> rfl

theorem related_term_list (hℳ : Theory.Models ℳ theory) :
    related_term_list_code_at_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply ((fromRelatedSyntaxStage hℳ).closed _ (by dsimp only [atRelatedSyntaxStage]; decide +kernel)).mp
  refine close_rev (Γ := [s,s,s,s])
    (related_term_list_code_at_definition_instance vₘ[.here] vₘ[.there .here] vₘ[.there (.there .here)]
      vₘ[.there (.there (.there .here))]) ?_ ?_
  · exact PureRelatedSyntaxStage.term_list_definition hℳ
  · rw [related_term_list_code_at_definition_instance_substituteFree] <;> rfl

theorem related_formula (hℳ : Theory.Models ℳ theory) :
    related_formula_code_at_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply ((fromRelatedSyntaxStage hℳ).closed _ (by dsimp only [atRelatedSyntaxStage]; decide +kernel)).mp
  refine close_rev (Γ := [s,s,s])
    (related_formula_code_at_definition_instance vₘ[.here] vₘ[.there .here] vₘ[.there (.there .here)]) ?_ ?_
  · exact PureRelatedSyntaxStage.formula_definition hℳ
  · rw [related_formula_code_at_definition_instance_substituteFree] <;> rfl

theorem related_term_set (hℳ : Theory.Models ℳ theory) :
    related_term_set_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRelatedStage hℳ) _ (by dsimp only [atRelatedStage]; decide +kernel) fun b a =>
    PureRelatedStage.term_set_definition hℳ a b

theorem related_formula_set (hℳ : Theory.Models ℳ theory) :
    related_formula_set_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRelatedStage hℳ) _ (by dsimp only [atRelatedStage]; decide +kernel) fun b a =>
    PureRelatedStage.formula_set_definition hℳ a b

theorem syntax_transform (hℳ : Theory.Models ℳ theory) :
    syntax_transform_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply ((fromTransformStage hℳ).closed _ (by dsimp only [atTransformStage]; decide +kernel)).mp
  refine close_rev (Γ := [s,s,s,s,s,s,s])
    (syntax_transform_definition_instance vₘ[.here] vₘ[.there .here] vₘ[.there (.there .here)]
      vₘ[.there (.there (.there .here))] vₘ[.there (.there (.there (.there .here)))]
      vₘ[.there (.there (.there (.there (.there .here))))]
      vₘ[.there (.there (.there (.there (.there (.there .here)))))]) ?_ ?_
  · exact PureTransformStage.syntaxTransform_definition hℳ
  · rw [syntax_transform_definition_instance_substituteFree] <;> rfl

theorem free_variable_occurs (hℳ : Theory.Models ℳ theory) :
    free_variable_occurs_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply ((fromTransformStage hℳ).closed _ (by dsimp only [atTransformStage]; decide +kernel)).mp
  refine close_rev (Γ := [s,s,s])
    (free_variable_occurs_definition_instance vₘ[.here] vₘ[.there .here] vₘ[.there (.there .here)]) ?_ ?_
  · exact PureTransformStage.freeVariableOccurs_definition hℳ
  · rw [free_variable_occurs_definition_instance_substituteFree] <;> rfl

theorem structure_axiom (hℳ : Theory.Models ℳ theory) :
    structure_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromStructureStage hℳ) _ (by dsimp only [atStructureStage]; decide +kernel) fun c b a =>
    PureStructureStage.structure_definition hℳ a b c

theorem modus_ponens (hℳ : Theory.Models ℳ theory) :
    modus_ponens_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  refine close_m (fromRelatedStage hℳ) _ (by dsimp only [atRelatedStage]; decide +kernel) fun c b a =>
    PureRelatedStage.modus_ponens_definition hℳ a b c

theorem term_value (hℳ : Theory.Models ℳ theory) :
    term_value_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply ((fromValueStage hℳ).closed _ (by dsimp only [atValueStage]; decide +kernel)).mp
  refine close_rev PureValueStage.termValueDefinition ?_ ?_
  · exact PureValueStage.termValue_definition hℳ
  · simp only [PureValueStage.termValueDefinition, subst_free, term_value_condition,
      term_value_variable_condition, term_value_constant_condition, term_value_application_condition,
      assignment_space_term] <;> rfl

theorem term_list_value (hℳ : Theory.Models ℳ theory) :
    term_list_value_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply ((fromValueStage hℳ).closed _ (by dsimp only [atValueStage]; decide +kernel)).mp
  refine close_rev PureValueStage.termListValueDefinition ?_ ?_
  · exact PureValueStage.termListValue_definition hℳ
  · simp only [PureValueStage.termListValueDefinition, subst_free, term_list_value_condition] <;> rfl

theorem related_syntax (hℳ : Theory.Models ℳ theory) :
    related_syntax_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) :=
  ⟨related_term hℳ, related_term_list hℳ, related_formula hℳ, related_term_set hℳ, related_formula_set hℳ⟩

theorem nonlogical_symbols (hℳ : Theory.Models ℳ theory) :
    related_nonlogical_symbol_set_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply ((fromStructureStage hℳ).closed _ (by dsimp only [atStructureStage]; decide +kernel)).mp
  have h := PureStructureStage.nonlogical_definition hℳ
  rwa [templateEnv_nil] at h

theorem schema_axioms (hℳ : Theory.Models ℳ theory) :
    (propositional_axiom_schema_definition_axiom.conj
      (quantifier_axiom_schema_definition_axiom.conj equality_axiom_schema_definition_axiom)).satisfies
      (Env.empty : Env (E hℳ).model [] []) := by
  rw [← templateEnv_nil (ℳ := (E hℳ).model)]
  exact ⟨((fromLogicalSchemaStage hℳ).transfer propositional_axiom_schema_definition_axiom
      (by dsimp only [atLogicalSchemaStage]; decide +kernel) .nil).mp
      (PureLogicalSchemaStage.propositional_axioms hℳ),
    ((fromAllSchemaStage hℳ).transfer quantifier_axiom_schema_definition_axiom
      (by dsimp only [atAllSchemaStage]; decide +kernel) .nil).mp
      (PureAllSchemaStage.quantifier_axioms hℳ),
    ((fromAllSchemaStage hℳ).transfer equality_axiom_schema_definition_axiom
      (by dsimp only [atAllSchemaStage]; decide +kernel) .nil).mp
      (PureAllSchemaStage.equality_axioms hℳ)⟩

theorem logical_axioms (hℳ : Theory.Models ℳ theory) :
    logical_axiom_code_definition_axiom.satisfies (Env.empty : Env (E hℳ).model [] []) := by
  apply ((fromLogicalStage hℳ).closed _ (by dsimp only [atLogicalStage]; decide +kernel)).mp
  have h := PureLogicalStage.logical_code_axioms hℳ
  rwa [templateEnv_nil] at h

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureFinalSyntax
