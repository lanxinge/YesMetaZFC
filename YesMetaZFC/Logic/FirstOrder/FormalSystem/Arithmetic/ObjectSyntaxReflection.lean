import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectHornReflection
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectFormulaSyntax

/-! # 一般语法反射的实际归纳公式

三类行只以输入语法码为秩；上下文长度及参数个数不参与秩。
这些描述只用于证明原规则的下降性，不修改检查图。
-/
namespace YesMetaZFC.Automation.ObjectSyntaxReflection
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem Logic.FirstOrder.Nonlogical.BasicSetTheory
open ObjectHorn ObjectTermSyntax ObjectFormulaSyntax ObjectNumeralReflection
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false
-- 行形状与检查器共用 ObjectFormulaSyntax 中的 ranked 证明。

noncomputable def atInput {bound free : SetContext} (graph : ProofT.Delta0ProofGraph)
    (input : SetTerm bound free) : SetFormula bound free :=
  let lifted := ((input.weakenFree SetSort.set).weakenFree SetSort.set).weakenFree SetSort.set
  let b : SetTerm bound (.set :: .set :: .set :: free) := .fvar (.there (.there .here))
  let f : SetTerm bound (.set :: .set :: .set :: free) := .fvar (.there .here)
  let c : SetTerm bound (.set :: .set :: .set :: free) := .fvar .here
  forallNatural (forallNatural (forallNatural (ObjectHorn.allOf
    ([Row.term b f lifted, Row.arguments b f c lifted, Row.formula b f lifted].map fun row =>
      let root := ProofT.IntrinsicQuotation.node row.tag row.fields
      ObjectHorn.condition ObjectFormulaSyntax.rules root ⟶ₘ
        ObjectHornReflection.atRow graph ObjectFormulaSyntax.rules root))))

end YesMetaZFC.Automation.ObjectSyntaxReflection
