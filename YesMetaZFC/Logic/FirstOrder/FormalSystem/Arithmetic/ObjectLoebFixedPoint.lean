import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectDiagonalFixedPoint
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.Hierarchy

/-! # 原证明图与 quotation 下的 Löb 固定点 -/
namespace YesMetaZFC.Automation.ObjectLoeb
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem Logic.FirstOrder.Nonlogical.BasicSetTheory
open ProofT
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def reflectionTemplate_m (G : Delta0ProofGraph) (φ : SetSentence) : FormulaTemplate.Unary :=
  ⟨G.provability (.fvar .here) ⟶ₘ φ.weakenFree SetSort.set⟩

theoremₛ reflection_apply_m (G : Delta0ProofGraph) (φ : SetSentence) (s : SetOpenTerm []) :
    reflectionTemplate_m G φ s = (G.provability s ⟶ₘ φ) := by
  rw [ObjectDiagonal.apply_unary_m, reflectionTemplate_m, Formula.instantiateFreeTop_imp,
    Formula.instantiateFreeTop_weakenFree]
  simp only [Delta0ProofGraph.provability, Formula.instantiateFreeTop, Formula.substitute,
    Substitution.instantiateFreeTop, Formula.substituteMapped, FormulaTemplate.apply_two_substituteMapped,
    Term.substituteMapped, Term.substituteMapped_weakenBound, VariableSubstitution.liftBound,
    VariableSubstitution.instantiateFreeTop]

/-- 具体固定点，保持原码域及结构 quotation。 -/
noncomputable def fixedPoint_m (D : Delta0CodeDomain) (G : Delta0ProofGraph) (φ : SetSentence) : SetSentence :=
  ObjectDiagonal.fixedPoint D (reflectionTemplate_m G φ)

theoremₛ fixed_point_m {T} (S : ObjectDiagonal.Support T)
    (G φ) :
    Derives T [] (fixedPoint_m S.core.code_domain G φ ↔ₘ
      (G.provability (IntrinsicQuotation.quote (fixedPoint_m S.core.code_domain G φ)) ⟶ₘ φ)) := by
  simpa only [fixedPoint_m, reflection_apply_m] using
    ObjectDiagonal.fixedPoint_spec S (reflectionTemplate_m G φ)

end YesMetaZFC.Automation.ObjectLoeb
