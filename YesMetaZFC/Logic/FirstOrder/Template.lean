import YesMetaZFC.Logic.FirstOrder.Derivation.Substitution.Basic

/-! # 把固定关系公式代入任意项列 -/
namespace YesMetaZFC.Automation.RelationalTranslation
open Logic Logic.FirstOrder
set_option autoImplicit false
variable {τ : Signature.{0,0,0}}

/-- 将排序异质参数列视作类型安全的同时自由代入。 -/
noncomputable def argumentsSubstitution {bound free sorts : SortContext τ}
    (arguments : Arguments τ bound free sorts) : VariableSubstitution τ sorts bound free :=
  fun entry => match arguments, entry with
    | .cons head _, .here => head
    | .cons _ tail, .there previous => argumentsSubstitution tail previous

noncomputable def applyTemplate {bound free sorts : SortContext τ}
    (body : Formula τ [] sorts) (arguments : Arguments τ bound free sorts) : Formula τ bound free :=
  body.substituteMapped VariableSubstitution.empty (argumentsSubstitution arguments)

end YesMetaZFC.Automation.RelationalTranslation
