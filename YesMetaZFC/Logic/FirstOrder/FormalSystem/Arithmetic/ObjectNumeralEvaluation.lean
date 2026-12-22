import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectNumeralQuantifiers

/-! # 二元算术项数码求值的公共归纳公式 -/
namespace YesMetaZFC.Automation.ObjectNumeralEvaluation
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem Logic.FirstOrder.Nonlogical.BasicSetTheory
open ObjectNumeralReflection
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable abbrev BinaryTerm := SetOpenTerm [.set,.set]

noncomputable defₛ termAt {bound free} (operation : BinaryTerm) (left right : SetTerm bound free) : SetTerm bound free :=
  operation.substituteMapped VariableSubstitution.empty
    (VariableSubstitution.cons left (VariableSubstitution.cons right VariableSubstitution.empty))

noncomputable defₛ body (operation) : SetOpenFormula [.set,.set,.set] :=
  operation.weakenFree SetSort.set ≐ₘ vₘ[.here]

noncomputable defₛ atPair .. (graph : ProofT.Delta0ProofGraph) (operation left right) : SetFormula bound free :=
  let l := (left.weakenFree SetSort.set).weakenFree SetSort.set
  let r := (right.weakenFree SetSort.set).weakenFree SetSort.set
  let values := ObjectCodeInstantiation.prepend (vₘ[.here] : SetTerm bound (.set :: .set :: .set :: free))
    (ObjectCodeInstantiation.prepend vₘ[.there (.there .here)] (fun _ => vₘ[.there .here]))
  forallNumeral left (forallNumeral (right.weakenFree SetSort.set)
    (forallNumeral (termAt operation l r)
      ((NaturalProofPresentation.graph graph).provability
        (ObjectCodeInstantiation.formula ProofT.IntrinsicQuotation.node values (body operation)))))

noncomputable defₛ atRight .. (graph operation right) : SetFormula bound free :=
  forallNatural (atPair graph operation vₘ[.here] (right.weakenFree SetSort.set))

end YesMetaZFC.Automation.ObjectNumeralEvaluation
