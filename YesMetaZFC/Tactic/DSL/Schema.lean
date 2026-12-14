import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy

/-! # 有界公式与模型读法 -/
namespace YesMetaZFC.SetTheory.Definitional.Project

/-- 从证书目标读出原正文，再在原正文上核验有界性。 -/
macro "deltaₛ " h:term : term => `(by
  apply Formula.IsDelta0.of_open_l
  exact $h)

/-- 用具名公式的现成满足关系定理读取对应的闭模式。 -/
macro "readₛ " h:term : term => `(by
  simp +zetaDelta only [schema_read]
  exact $h)

end YesMetaZFC.SetTheory.Definitional.Project
