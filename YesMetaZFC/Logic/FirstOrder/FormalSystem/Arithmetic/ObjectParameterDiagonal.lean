import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectDiagonalRelation

/-! # 保留任意有限参数的对角固定点

自代入只替换首个编码槽；参数变量留在原上下文中。抽象与重新打开均复用公共 binder 定律。
-/
namespace YesMetaZFC.Automation.ObjectParameterDiagonal
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT ObjectDiagonal
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false
set_option maxRecDepth 4096
variable {parameters : SetContext}

/-- 对开放公式取原结构 quotation，再将闭编码项放入参数上下文。 -/
noncomputable def quote_m (φ : SetOpenFormula parameters) : SetOpenTerm parameters :=
  (IntrinsicQuotation.quote φ).substituteMapped VariableSubstitution.boundId VariableSubstitution.empty

noncomputable def templateBody_m (D : Delta0CodeDomain) (P : ParameterFormula_m parameters) :
    ParameterFormula_m parameters :=
  .existsE SetSort.set (relation D (parameters := parameters) (.fvar .here) (.bvar .here) ∧ₘ
    P.abstractFreeTop.weakenFree SetSort.set)

noncomputable def condition_m (D : Delta0CodeDomain) (P : ParameterFormula_m parameters)
    (input : SetOpenTerm parameters) : SetOpenFormula parameters :=
  .existsE SetSort.set (relation D (parameters := parameters) (input.weakenBound SetSort.set) (.bvar .here) ∧ₘ
    P.abstractFreeTop)

noncomputable def fixedPoint_m (D : Delta0CodeDomain) (P : ParameterFormula_m parameters) : SetOpenFormula parameters :=
  instantiate (templateBody_m D P) (code (templateBody_m D P))

private theoremₛ templateBody_at_m (D : Delta0CodeDomain) (P : ParameterFormula_m parameters) (number : Nat) :
    instantiate (templateBody_m D P) number = condition_m D P (numₘ(number)) := by
  rw [instantiate_eq_m]
  simp only [templateBody_m, Formula.instantiateFreeTop_existsE, Formula.instantiateFreeTop_conj,
    Formula.instantiateFreeTop_weakenFree, condition_m]
  congr 2
  simp only [Formula.instantiateFreeTop, Formula.substitute, Substitution.instantiateFreeTop,
    FormulaTemplate.apply_two_substituteMapped, Term.substituteMapped,
    VariableSubstitution.instantiateFreeTop, VariableSubstitution.boundId]

theoremₛ fixedPoint_shape_m (D P) :
    fixedPoint_m D P = condition_m D P (numₘ(code (templateBody_m D P))) :=
  templateBody_at_m D P _

theoremₛ quote_evaluate_m {T} (C : CertificateCore T) (φ : SetOpenFormula parameters) :
    Derives T ([] : Context signature parameters) (quote_m φ ≐ₘ numₘ(IntrinsicQuotation.value φ)) := by
  simpa only [quote_m, Formula.substituteFree, Formula.substitute, Substitution.free_map,
    Formula.substituteMapped, finite_numeral_term_substituteMapped] using
    ObjectLeastWitness.closed (free := parameters) (Γ := []) (IntrinsicQuotation.quote_evaluate C φ)

/-- 参数统一保留的实际固定点等价，不要求参数可由闭项命名。 -/
theoremₛ fixed_point_m {T} (S : Support T) (P : ParameterFormula_m parameters) :
    Derives T [] (fixedPoint_m S.core.code_domain P ↔ₘ
      P.instantiateFreeTop (quote_m (fixedPoint_m S.core.code_domain P))) := by
  let A := templateBody_m S.core.code_domain P
  have h := exists_at_quote_m S A (Γ := []) P.abstractFreeTop
    _ (quote_evaluate_m S.certificate (fixedPoint_m S.core.code_domain P))
  rw [Formula.instantiateTop_abstractFreeTop] at h
  change Derives T [] (condition_m S.core.code_domain P (numₘ(code A)) ↔ₘ _) at h
  rwa [← fixedPoint_shape_m] at h

end YesMetaZFC.Automation.ObjectParameterDiagonal
