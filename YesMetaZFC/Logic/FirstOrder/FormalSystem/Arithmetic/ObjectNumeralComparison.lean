import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectNumeralReflection

/-! # 两个内部数码不等式反射的归纳公式

数值不等是对象公式的前提，结论为原证明图接受的不等式证明码。
-/
namespace YesMetaZFC.Automation.ObjectNumeralComparison
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable defₛ unequalAt {bound free} (graph : ProofT.Delta0ProofGraph)
    (left right : SetTerm bound free) : SetFormula bound free :=
  let first : SetTerm bound (.set :: .set :: free) := vₘ[.there .here]
  let second : SetTerm bound (.set :: .set :: free) := vₘ[.here]
  let l := (left.weakenFree SetSort.set).weakenFree SetSort.set
  let r := (right.weakenFree SetSort.set).weakenFree SetSort.set
  (((first ∈ₘ ωₘ) ∧ₘ ((second ∈ₘ ωₘ) ∧ₘ
    (ObjectNumeralSyntax.condition l first ∧ₘ (ObjectNumeralSyntax.condition r second ∧ₘ (¬ₘ (l ≐ₘ r)))))) ⟶ₘ
      (NaturalProofPresentation.graph graph).provability (ProofT.IntrinsicQuotation.node 4
        [ProofT.IntrinsicQuotation.node 3 [first, second]])).forallFreeTop SetSort.set |>.forallFreeTop SetSort.set

noncomputable defₛ unequalAll .. (graph left) : SetFormula bound free :=
  (((vₘ[.here] : SetTerm bound (.set :: free)) ∈ₘ ωₘ) ⟶ₘ
    unequalAt graph (left.weakenFree SetSort.set) vₘ[.here]).forallFreeTop SetSort.set

end YesMetaZFC.Automation.ObjectNumeralComparison
