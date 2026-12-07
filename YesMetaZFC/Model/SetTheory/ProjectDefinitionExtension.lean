import YesMetaZFC.Model.SetTheory.ProjectCompleteness
import YesMetaZFC.Model.Interpretation.RelationalSemantics
import YesMetaZFC.Model.Interpretation.ModelClosure

/-! # 由 Project 公式定义的新关系符号

定义正文只使用原 Project 语言，并将每个对象参数列为显式槽位。
每个原模型在同一对象域上满足扩张的全部定义公理，故扩张在原闭句上保守。
-/

namespace YesMetaZFC.SetTheory.Definitional.Project.RelationExtension
open Logic FirstOrder Automation.RelationalTranslation
universe u
variable {R : Type}

/-- 扩张签名加入任意有限元数的新关系，函数以图关系表示。 -/
noncomputable def signature_l (arity : R → Nat) : Signature.{0, 0, 0} where
  SortSymbol := SetSort
  FuncSymbol := Empty
  RelSymbol := Sum RelationSymbol R
  funcDomain f := nomatch f
  funcCodomain f := nomatch f
  relDomain
    | .inl .membership => [.set, .set]
    | .inr r => fo_bound_context (arity r)

attribute [local implicit_reducible] signature_l _root_.YesMetaZFC.SetTheory.signature Expansion.model

noncomputable abbrev Definitions (arity : R → Nat) :=
  (r : R) → {φ : Project.Formula 1 (arity r) // φ.FreeClosed}

variable {arity : R → Nat}

/-- 原语言进入扩张时，隶属关系对应于同名的原关系。 -/
noncomputable def inclusion_l (arity : R → Nat) : Automation.RelationalTranslation.Interpretation ℒ (signature_l arity) where
  sort := id
  function f := nomatch f
  relation
    | .membership => .rel (.inl .membership) (.cons (.fvar .here) (.cons (.fvar (.there .here)) .nil))

attribute [local implicit_reducible] inclusion_l

noncomputable def lift_l (arity : R → Nat) (s : Project.Sentence) : FirstOrder.Sentence (signature_l arity) :=
  sentence (inclusion_l arity) (fo_sentence s)

private noncomputable def template_l {n} (φ : {φ : Project.Formula 1 n // φ.FreeClosed}) :
    FirstOrder.Formula ℒ [] (fo_bound_context n) :=
  (fo_formula φ.val φ.property).substituteMapped (fun i => .fvar i) VariableSubstitution.empty

private noncomputable def lift_open_l {Γ : SortContext ℒ} (φ : FirstOrder.Formula ℒ [] Γ) :
    FirstOrder.Formula (signature_l arity) [] Γ :=
  formula (inclusion_l arity) (fun {sort} (i : Variable [] sort) => nomatch i) (fun i => .fvar i) φ

private noncomputable def reduct_l (N : FirstOrder.Structure.{0, 0, 0, u} (signature_l arity)) :
    Expansion (inclusion_l arity) N where
  function := N.funcInterp
  relation r := N.relInterp (.inl r)

private theorem reduct_realizes_l (N : FirstOrder.Structure.{0, 0, 0, u} (signature_l arity)) :
    Realizes (reduct_l N) where
  function f := nomatch f
  relation r v := by
    cases r
    cases v with | cons x v =>
    cases v with | cons y v =>
    cases v
    rfl

private theorem reduct_template_l (N : FirstOrder.Structure.{0, 0, 0, u} (signature_l arity))
    {Γ : SortContext ℒ} (v : Values N.Carrier Γ) :
    sourceEnv (reduct_l N) (templateEnv v : FirstOrder.Env N [] Γ)
      (fun {sort} (i : Variable [] sort) => nomatch i) (fun i => .fvar i) =
      (templateEnv v : FirstOrder.Env (reduct_l N).model [] Γ) := by
  apply FirstOrder.Env.ext
  · intro _ i
    cases i
  · intro _ i
    induction v with
    | nil => cases i
    | cons x v ih =>
      cases i with
      | here => rfl
      | there i => exact ih i

private theorem lift_open_correct_l (N : FirstOrder.Structure.{0, 0, 0, u} (signature_l arity))
    {Γ : SortContext ℒ} (φ : FirstOrder.Formula ℒ [] Γ) (v : Values N.Carrier Γ) :
    (lift_open_l (arity := arity) φ).satisfies (templateEnv v : FirstOrder.Env N [] Γ) ↔
      φ.satisfies (templateEnv v : FirstOrder.Env (reduct_l N).model [] Γ) := by
  unfold lift_open_l
  rw [formula_correct (reduct_l N) (reduct_realizes_l N), reduct_template_l]

private noncomputable def free_arguments_l {σ : Signature.{0, 0, 0}} :
    (Γ : SortContext σ) → Arguments σ [] Γ Γ
  | [] => .nil
  | k :: Γ => .cons (.fvar .here) ((free_arguments_l Γ).weakenFree k)

private theorem free_arguments_eval_l {σ : Signature.{0, 0, 0}}
    {M : FirstOrder.Structure.{0, 0, 0, u} σ} {Γ : SortContext σ} (v : Values M.Carrier Γ) :
    (free_arguments_l Γ).eval (templateEnv v : FirstOrder.Env M [] Γ) = v := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [Automation.ModelClosure.templateEnv_cons]
    change Values.cons x (((free_arguments_l _).weakenFree _).eval ((templateEnv v).pushFree x)) = _
    rw [Arguments.eval_weakenFree, ih]

/-- 逐个关闭定义的对象参数，得到新符号与原正文等价的闭公理。 -/
noncomputable def definition_l (D : Definitions arity) (r : R) : FirstOrder.Sentence (signature_l arity) :=
  Metatheory.Formula.forall_close (.iff
    (.rel (.inr r) (free_arguments_l (σ := signature_l arity) (fo_bound_context (arity r))))
    (lift_open_l (template_l (D r))))

noncomputable def theory_l (D : Definitions arity) (T : Project.Theory) : FirstOrder.Theory (signature_l arity) :=
  fun φ => (∃ s, T s ∧ φ = lift_l arity s) ∨ ∃ r, φ = definition_l D r

/-- 逐符号按原一阶正文解释新关系。 -/
noncomputable def expand_l (D : Definitions arity) (M : FirstOrder.Structure.{0, 0, 0, u} ℒ) :
    FirstOrder.Structure.{0, 0, 0, u} (signature_l arity) where
  Carrier := M.Carrier
  nonempty := M.nonempty
  funcInterp := M.funcInterp
  relInterp
    | .inl r, v => M.relInterp r v
    | .inr r, v => (template_l (D r)).satisfies (templateEnv v)

private theorem definition_true_l (D : Definitions arity)
    (M : FirstOrder.Structure.{0, 0, 0, u} ℒ) (r : R) :
    (definition_l D r).TrueIn (expand_l D M) := by
  apply Automation.ModelClosure.close_of_values
  intro v
  change (expand_l D M).relInterp (.inr r) ((free_arguments_l _).eval (templateEnv v)) ↔
    (lift_open_l (arity := arity) (template_l (D r))).satisfies (templateEnv v)
  rw [free_arguments_eval_l]
  exact (lift_open_correct_l (expand_l D M) (template_l (D r)) v).symm

theorem lift_true_l (D : Definitions arity) (M : FirstOrder.Structure.{0, 0, 0, u} ℒ)
    (s : Project.Sentence) : (lift_l arity s).TrueIn (expand_l D M) ↔ (fo_sentence s).TrueIn M :=
  sentence_correct (reduct_l (expand_l D M)) (reduct_realizes_l (expand_l D M)) (fo_sentence s)

/-- 每个原模型都在原对象域上扩张成定义理论的模型。 -/
theorem expands_l (D : Definitions arity) {T : Project.Theory}
    {M : FirstOrder.Structure.{0, 0, 0, u} ℒ} (hM : FirstOrder.Theory.Models M (fo_theory T)) :
    FirstOrder.Theory.Models (expand_l D M) (theory_l D T) := by
  rintro φ (⟨s, hs, rfl⟩ | ⟨r, rfl⟩)
  · exact (lift_true_l D M s).mpr (hM _ ⟨s, hs, rfl⟩)
  · exact definition_true_l D M r

/-- 扩张中可证的原闭句在原理论中可证。 -/
theorem conservative_l (D : Definitions arity) {T : Project.Theory} {s : Project.Sentence}
    (h : FirstOrder.Derives (theory_l D T) [] (lift_l arity s)) : Project.Derives T s := by
  apply FirstOrder.Completeness.strong_completeness (Automation.SyntaxNatCoding.schedule pure_symbols_l)
  intro M hM
  exact (lift_true_l D M s).mp (h.semantically_entails (expand_l D M) (expands_l D hM))

end YesMetaZFC.SetTheory.Definitional.Project.RelationExtension
