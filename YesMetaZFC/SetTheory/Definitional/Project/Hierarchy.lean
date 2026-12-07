import YesMetaZFC.Model.SetTheory.ClosedFormula
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Syntax

/-!
# 项目公式 schema 的语义解释

纯语法数据位于 `Project.Hierarchy.Syntax`；本模块只增加结构中的表示关系。
-/

namespace YesMetaZFC
namespace SetTheory
namespace Definitional
namespace Project

universe u

namespace UnarySchema

/-- 一元 schema 在参数环境下表示的纸面类。 -/
noncomputable def denote {ℳ : Structure.{u}} {parameterCount : Nat}
    (schema : UnarySchema parameterCount)
    (env : Env ℳ parameterCount) (value : ℳ.Domain) : Prop :=
  ClosedFormula.denote (M := ℳ) schema.code (env.push value).bound

/-- 把闭模式嵌入开放语言时得到同一满足关系。 -/
theorem denote_iff {M : Structure.{u}} {n} (φ : UnarySchema n) (ρ : Env M n) (x : M.Domain) :
    φ.denote ρ x ↔ Formula.satisfies (ρ.push x) φ.code.erase :=
  ClosedFormula.denote_iff φ.code _

/-- 将闭合的具名正文用作模式时，按原正文的满足关系读取。 -/
@[simp] theorem read_open {M : Structure.{u}} {n} (p : Formula 1 (n + 1))
    (h : p.FreeClosed) (ρ : Env M n) (x : M.Domain) :
    (UnarySchema.mk (ClosedFormula.of_open p h)).denote ρ x ↔ Formula.satisfies (ρ.push x) p :=
  ClosedFormula.denote_of_open p h (ρ.push x)

end UnarySchema

namespace BinarySchema

/-- 二元 schema 在参数环境下表示的纸面二元类关系。 -/
noncomputable def denote {ℳ : Structure.{u}} {parameterCount : Nat}
    (schema : BinarySchema parameterCount)
    (env : Env ℳ parameterCount)
    (input output : ℳ.Domain) : Prop :=
  ClosedFormula.denote (M := ℳ) schema.code ((env.push input).push output).bound

/-- 把闭模式嵌入开放语言时得到同一满足关系。 -/
theorem denote_iff {M : Structure.{u}} {n} (φ : BinarySchema n) (ρ : Env M n) (x y : M.Domain) :
    φ.denote ρ x y ↔ Formula.satisfies ((ρ.push x).push y) φ.code.erase :=
  ClosedFormula.denote_iff φ.code _

/-- 将闭合的具名正文用作模式时，按原正文的满足关系读取。 -/
@[simp] theorem read_open {M : Structure.{u}} {n} (p : Formula 1 (n + 2))
    (h : p.FreeClosed) (ρ : Env M n) (x y : M.Domain) :
    (BinarySchema.mk (ClosedFormula.of_open p h)).denote ρ x y ↔ Formula.satisfies ((ρ.push x).push y) p :=
  ClosedFormula.denote_of_open p h ((ρ.push x).push y)

end BinarySchema

attribute [schema_read] UnarySchema.read_open BinarySchema.read_open ClosedFormula.erase_of_open
attribute [schema_eval] UnarySchema.read_open BinarySchema.read_open UnarySchema.denote_iff BinarySchema.denote_iff ClosedFormula.erase_of_open ClosedFormula.erase_reindex ClosedFormula.erase

/-- 用具名公式的现成满足关系定理读取对应的闭模式。 -/
macro "readₛ " h:term : term => `(by
  simp +zetaDelta only [schema_read]
  exact $h)

end Project
end Definitional
end SetTheory
end YesMetaZFC
