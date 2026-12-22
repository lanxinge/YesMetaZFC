import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectNumeralQuantifiers

/-! # 自然数严格序正负反射的实际对象公式 -/
namespace YesMetaZFC.Automation.ObjectNumeralOrder
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem Logic.FirstOrder.Nonlogical.BasicSetTheory
open ObjectNumeralReflection
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def body : SetOpenFormula [.set,.set] := vₘ[.here] ∈ₘ vₘ[.there .here]

noncomputable defₛ atPair {bound free} (graph : ProofT.Delta0ProofGraph)
    (left right : SetTerm bound free) : SetFormula bound free :=
  let values := ObjectCodeInstantiation.prepend
    (vₘ[.there .here] : SetTerm bound (.set :: .set :: free)) (fun _ => vₘ[.here])
  let code := ObjectCodeInstantiation.formula ProofT.IntrinsicQuotation.node values body
  let truth := (left.weakenFree SetSort.set).weakenFree SetSort.set ∈ₘ
    (right.weakenFree SetSort.set).weakenFree SetSort.set
  forallNumeral left (forallNumeral (right.weakenFree SetSort.set)
    (signed graph truth code))

noncomputable defₛ atRight .. (graph right) : SetFormula bound free :=
  forallNatural (atPair graph vₘ[.here] (right.weakenFree SetSort.set))

end YesMetaZFC.Automation.ObjectNumeralOrder
