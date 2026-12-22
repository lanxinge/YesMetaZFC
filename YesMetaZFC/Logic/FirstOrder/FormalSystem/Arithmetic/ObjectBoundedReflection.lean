import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectNumeralQuantifiers

/-! # 自然数有界全称的码骨架与证明组合性质 -/
namespace YesMetaZFC.Automation.ObjectBoundedReflection
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem Logic.FirstOrder.Nonlogical.BasicSetTheory
open ObjectNumeralReflection
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable defₛ allAt {free} (body : SetFormula [.set] free) (limit : SetOpenTerm free) : SetOpenFormula free :=
  .forallE .set ((bₘ[.here] ∈ₘ limit.weakenBound SetSort.set) ⟶ₘ body)

noncomputable defₛ existsAt .. (body limit) : SetOpenFormula free :=
  .existsE .set ((bₘ[.here] ∈ₘ limit.weakenBound SetSort.set) ∧ₘ body)

noncomputable def allBody {free : SetContext} (body : SetOpenFormula (.set :: free)) : SetOpenFormula (.set :: free) :=
  allAt (body.abstractFreeTop.weakenFree SetSort.set) vₘ[.here]

noncomputable def existsBody {free : SetContext} (body : SetOpenFormula (.set :: free)) : SetOpenFormula (.set :: free) :=
  existsAt (body.abstractFreeTop.weakenFree SetSort.set) vₘ[.here]

noncomputable def nextBody {free : SetContext} (body : SetOpenFormula (.set :: free)) : SetOpenFormula (.set :: free) :=
  allAt (body.abstractFreeTop.weakenFree SetSort.set) (Sₘ(vₘ[.here]))

noncomputable def zeroBody {free : SetContext} (body : SetOpenFormula (.set :: free)) : SetOpenFormula free :=
  allAt body.abstractFreeTop ∅ₘ

noncomputable def counterGuard {free : SetContext} : SetOpenFormula (.set :: .set :: free) :=
  vₘ[.there .here] ∈ₘ vₘ[.here]

noncomputable def counterResult {free : SetContext} (body : SetOpenFormula (.set :: free)) : SetOpenFormula (.set :: .set :: free) :=
  allAt ((body.abstractFreeTop.weakenFree SetSort.set).weakenFree SetSort.set) vₘ[.here]

universe u
noncomputable def allCode {α : Type u} (node : Nat → List α → α) (body limit : α) : α :=
  node 9 [node 7 [(node 2 [(node RelationSymbol.membership.ctorIdx []), (node 0 [node 0 []]), limit]), body]]

/-- 归纳性质只涉及实际数码图与证明图，不把任意外部性质用于分离。 -/
noncomputable def bundleAt {parameters free : SetContext} (graph : ProofT.Delta0ProofGraph)
    (body : SetOpenFormula (.set :: free)) (values : Nat → SetOpenTerm parameters)
    (limit : SetOpenTerm parameters) : SetOpenFormula parameters :=
  let inputs := forallNatural
    ((vₘ[.here] ∈ₘ limit.weakenFree SetSort.set) ⟶ₘ
      forallNumeral vₘ[.here]
        ((NaturalProofPresentation.graph graph).provability
          (ObjectCodeInstantiation.formula ProofT.IntrinsicQuotation.node
            (ObjectCodeInstantiation.prepend vₘ[.here]
              (fun i => ((values i).weakenFree SetSort.set).weakenFree SetSort.set)) body)))
  let output := forallNumeral limit
    ((NaturalProofPresentation.graph graph).provability
      (ObjectCodeInstantiation.formula ProofT.IntrinsicQuotation.node
        (ObjectCodeInstantiation.prepend vₘ[.here] (fun i => (values i).weakenFree SetSort.set)) (allBody body)))
  inputs ⟶ₘ output

end YesMetaZFC.Automation.ObjectBoundedReflection
