import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectDiagonalRelation

/-! # 当前类型安全内核 quotation 的具体对角固定点

句子由两层存在公式和一次实际自由代入直接构造。对象证明消费自代入关系的
存在性及任意对象输出的唯一性，最后把自然数码传输回当前结构 quotation。
-/
namespace YesMetaZFC.Automation.ObjectDiagonal
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT IntrinsicQuotation QuineEncoding
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable def diagonalBody (D : Delta0CodeDomain) (P : FormulaTemplate.Unary) {bound free : SetContext}
    (input : SetTerm bound free) : SetFormula (SetSort.set :: bound) free :=
  relation D (parameters := []) (input.weakenBound SetSort.set) (.bvar .here) ∧ₘ P (.bvar .here)

noncomputable def diagonalCondition (D : Delta0CodeDomain) (P : FormulaTemplate.Unary) {bound free : SetContext}
    (input : SetTerm bound free) : SetFormula bound free :=
  .existsE SetSort.set (diagonalBody D P input)

@[simp] theoremₛ diagonalCondition_substituteMapped (D : Delta0CodeDomain) (P : FormulaTemplate.Unary)
    {sb sf tb tf : SetContext} (input : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (diagonalCondition D P input).substituteMapped bs fs =
      diagonalCondition D P (input.substituteMapped bs fs) := by
  simp [diagonalCondition, diagonalBody, Formula.substituteMapped,
    Term.substituteMapped, VariableSubstitution.liftBound]

noncomputable def diagonalTemplate (D : Delta0CodeDomain) (P : FormulaTemplate.Unary) : FormulaTemplate.Unary where
  body := diagonalCondition D P (.fvar .here)

@[simp] theoremₛ diagonalTemplate_apply (D P)
    {bound free} (input : SetTerm bound free) :
    diagonalTemplate D P input = diagonalCondition D P input := by
  simp [diagonalTemplate, FormulaTemplate.apply_one, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

/-- 完全确定的实际句子；不以抽象固定点契约或选择公理代替构造。 -/
noncomputable def fixedPoint (D : Delta0CodeDomain) (P : FormulaTemplate.Unary) : SetSentence :=
  instantiate (diagonalTemplate D P).body (code (diagonalTemplate D P).body)

/-- 对闭项应用一元模板，相当于实例化唯一的自由槽。 -/
theorem apply_unary_m (P : FormulaTemplate.Unary) (t : Code) :
    P t = P.body.instantiateFreeTop t := by
  unfold FormulaTemplate.apply_one FormulaTemplate.instantiate
  simp only [Formula.instantiateFreeTop, Formula.substitute, Substitution.instantiateFreeTop]
  congr 1
  · funext s v
    cases v
  · funext s v
    cases v with
    | here => rfl
    | there v => cases v

/-- 暴露最外层存在量词形状，避免使用者展开具体固定点的巨大 quotation。 -/
theoremₛ fixedPoint_shape (D P) :
    fixedPoint D P = diagonalCondition D P (numₘ(code (diagonalTemplate D P).body)) := by
  rw [fixedPoint, instantiate_eq_m, ← apply_unary_m, diagonalTemplate_apply]

/-- 对任意固定一元对象公式，给出当前 quotation 下的具体固定点及普通推导。 -/
theoremₛ fixedPoint_spec {T} (S : Support T) (P) :
    Derives T [] (fixedPoint S.core.code_domain P ↔ₘ
      P (IntrinsicQuotation.quote (fixedPoint S.core.code_domain P))) := by
  let A := (diagonalTemplate S.core.code_domain P).body
  have h := exists_at_quote_m S A (Γ := []) (P (.bvar .here))
    _ (IntrinsicQuotation.quote_evaluate S.certificate (fixedPoint S.core.code_domain P))
  rw [FormulaTemplate.apply_one_instantiateTop_bvar] at h
  change Derives T [] (diagonalCondition S.core.code_domain P (numₘ(code A)) ↔ₘ _) at h
  rwa [← fixedPoint_shape] at h

end YesMetaZFC.Automation.ObjectDiagonal
