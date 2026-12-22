import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectNumeralQuantifiers

/-! # 数码递归图自身反射的可分离公式 -/
namespace YesMetaZFC.Automation.ObjectNumeralTraceReflection
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem Logic.FirstOrder.Nonlogical.BasicSetTheory
open ObjectNumeralReflection
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def template : ProofT.FormulaTemplate.Binary :=
  ⟨ObjectNumeralSyntax.condition vₘ[.here] vₘ[.there .here]⟩

theoremₛ template_apply {bound free} (input output : SetTerm bound free) :
    template input output = ObjectNumeralSyntax.condition input output := by
  unfold template ProofT.FormulaTemplate.apply_two ProofT.FormulaTemplate.instantiate
  dsimp only
  rw [ObjectNumeralSyntax.condition_substituteMapped]
  rfl

noncomputable defₛ nextTerm .. (output) : SetTerm bound free :=
  ProofT.IntrinsicQuotation.node 2 [numₘ(ObjectNumeralSyntax.successorSymbol), output]

/-- 图真值、数码命名与内部可证明性都使用既有原公式。 -/
noncomputable defₛ atInput .. (graph : ProofT.Delta0ProofGraph)
    (input) : SetFormula bound free :=
  forallNatural
    (ObjectNumeralSyntax.condition (input.weakenFree SetSort.set) vₘ[.here] ⟶ₘ
      forallNumeral (input.weakenFree SetSort.set)
        (forallNumeral vₘ[.there .here]
          ((NaturalProofPresentation.graph graph).provability
            (ObjectCodeInstantiation.formula ProofT.IntrinsicQuotation.node
              (ObjectCodeInstantiation.prepend vₘ[.there .here] (fun _ => vₘ[.here])) template.body))))

end YesMetaZFC.Automation.ObjectNumeralTraceReflection
