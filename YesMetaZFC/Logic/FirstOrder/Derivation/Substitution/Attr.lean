import Lean.Elab.Tactic.Simp
import YesMetaZFC.Tactic.Balance

/-!
# 自由替换专用简化属性

独立注册 `subst_free` simp 集，供 `Substitution.Algebra` 及下游模块在保持全局 `simp`
干净的前提下受控约简 `substituteFree`。
-/

namespace YesMetaZFC.Logic.FirstOrder

/-- 自由变量替换构造子与槽位查表的受控简化集合。 -/
register_simp_attr subst_free

end YesMetaZFC.Logic.FirstOrder
