import YesMetaZFC.SetTheory.Definitional.ClosedFormula
import YesMetaZFC.Tactic.DeriveFreeClosed

/-! # 有限坐标模式的闭合记号 -/
namespace YesMetaZFC.SetTheory.Definitional

/-- 将允许自由名字的公式在闭合证据下读入有限坐标模式。 -/
macro "closedₛ " p:term : term =>
  `(ClosedFormula.of_open $p (by closedₛ))
macro "closedₛ[" h:term "] " p:term : term => `(ClosedFormula.of_open $p $h)

end YesMetaZFC.SetTheory.Definitional
