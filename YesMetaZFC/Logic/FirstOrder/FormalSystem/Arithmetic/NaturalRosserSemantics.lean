import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.NaturalProofPresentation
import YesMetaZFC.Model.Interpretation.RelationalEnvironment

/-! # 自然数证明图的 Rosser 比较语义

模板语义先归约到参数值。内部 ω 传递且包含于比较码域时，自然数包装使比较式
精确成为自然数见证及其自然数初始段上的原证明图，不要求外部标准性。
-/
namespace YesMetaZFC.Automation.NaturalRosserSemantics
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT
open RelationalTranslation
set_option autoImplicit false
universe x
variable {𝒩 : Structure.{0,0,0,x} signature}

noncomputable abbrev mem (𝒩 : Structure.{0,0,0,x} signature) (a b : 𝒩.Carrier .set) :=
  𝒩.relInterp .membership (.cons a (.cons b .nil))
noncomputable abbrev omega (𝒩 : Structure.{0,0,0,x} signature) := 𝒩.funcInterp .omega .nil

/-- 映射模板的语义与参数列表求值后的标准模板环境一致。 -/
private theoremₛ substituteMapped_template_satisfies
    {bound free sorts : SetContext} (env : Env 𝒩 bound free)
    (body : SetFormula [] sorts) (fs : VariableSubstitution signature sorts bound free)
    (args : Arguments signature bound free sorts)
    (hSub : ∀ {sort} (entry : Variable sorts sort), fs entry = argumentsSubstitution args entry) :
    (body.substituteMapped VariableSubstitution.empty fs).satisfies env ↔
      body.satisfies (templateEnv (args.eval env)) := by
  have hForm : body.substituteMapped VariableSubstitution.empty fs = applyTemplate body args :=
    Formula.substituteMapped_congr (fun _ => rfl) hSub body
  rw [hForm]
  exact applyTemplate_satisfies env body args

theoremₛ unary_satisfies (template : FormulaTemplate.Unary)
    {bound free : SetContext} (env : Env 𝒩 bound free) (term : SetTerm bound free) :
    (template term).satisfies env ↔ template.body.satisfies (templateEnv (.cons (term.eval env) .nil)) := by
  exact substituteMapped_template_satisfies env template.body _ (.cons term .nil) fun entry => by
    cases entry with
    | here => rfl
    | there previous => exact nomatch previous

theoremₛ binary_satisfies (template : FormulaTemplate.Binary)
    .. (env) (left right : SetTerm bound free) :
    (template left right).satisfies env ↔
      template.body.satisfies (templateEnv (.cons (left.eval env) (.cons (right.eval env) .nil))) := by
  exact substituteMapped_template_satisfies env template.body _ (.cons left (.cons right .nil)) fun entry => by
    cases entry with
    | here => rfl
    | there previous => cases previous with
      | here => rfl
      | there previous => exact nomatch previous

theoremₛ comparison_satisfies (G : Delta0ProofGraph) (D : Delta0CodeDomain)
    .. (env left right) :
    (G.comparison D left right).satisfies env ↔
      ∃ code, D.condition.body.satisfies (templateEnv (.cons code .nil) : Env 𝒩 [] [.set]) ∧
        G.condition.body.satisfies (templateEnv (.cons code (.cons (left.eval env) .nil))) ∧
        ∀ smaller, mem 𝒩 smaller code →
          ¬ G.condition.body.satisfies (templateEnv (.cons smaller (.cons (right.eval env) .nil))) := by
  refine exists_congr fun code => and_congr (unary_satisfies D.condition _ _) (and_congr ?_ ?_)
  · rw [binary_satisfies, Term.eval_weakenBound]
    rfl
  · refine forall_congr' fun smaller => imp_congr_right fun _ => not_congr ?_
    rw [binary_satisfies, Term.eval_weakenBound, Term.eval_weakenBound]
    rfl

theoremₛ natural_graph_satisfies (G) (code conclusion : 𝒩.Carrier .set) :
    (NaturalProofPresentation.graph G).condition.body.satisfies
      (templateEnv (.cons code (.cons conclusion .nil))) ↔
      mem 𝒩 code (omega 𝒩) ∧
        G.condition.body.satisfies (templateEnv (.cons code (.cons conclusion .nil))) := by
  exact and_congr_right fun _ => binary_satisfies G.condition _ _ _

/-- 外层见证和全部更小码只遍历内部自然数，旧码域不再增加约束。 -/
theoremₛ natural_comparison_satisfies (G D)
    (hDomain : ∀ code, mem 𝒩 code (omega 𝒩) →
      D.condition.body.satisfies (templateEnv (.cons code .nil) : Env 𝒩 [] [.set]))
    (hTransitive : ∀ code smaller, mem 𝒩 code (omega 𝒩) → mem 𝒩 smaller code →
      mem 𝒩 smaller (omega 𝒩))
    .. (env left right) :
    ((NaturalProofPresentation.graph G).comparison D left right).satisfies env ↔
      ∃ code, mem 𝒩 code (omega 𝒩) ∧
        G.condition.body.satisfies (templateEnv (.cons code (.cons (left.eval env) .nil))) ∧
        ∀ smaller, mem 𝒩 smaller code →
          ¬ G.condition.body.satisfies (templateEnv (.cons smaller (.cons (right.eval env) .nil))) := by
  rw [comparison_satisfies]
  apply exists_congr
  intro code
  rw [natural_graph_satisfies]
  constructor
  · rintro ⟨_, ⟨hc, hp⟩, hs⟩
    exact ⟨hc, hp, fun n hn h => hs n hn
      ((natural_graph_satisfies G n _).mpr ⟨hTransitive code n hc hn, h⟩)⟩
  · rintro ⟨hc, hp, hs⟩
    exact ⟨hDomain code hc, ⟨hc, hp⟩, fun n hn h => hs n hn
      ((natural_graph_satisfies G n _).mp h).2⟩

end YesMetaZFC.Automation.NaturalRosserSemantics
