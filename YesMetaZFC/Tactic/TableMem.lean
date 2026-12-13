import YesMetaZFC.Tactic.Balance
/-! # 以查表位置证明有限规则表的成员关系 -/
namespace YesMetaZFC.Tactic.TableMem
open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
set_option autoImplicit false

/-- 沿列表查找目标行，允许表由拼接、映射等运算给出。
行号在细化时确定，内核只需验证该下标读回目标行，无需元素的可判定相等实例。 -/
elab "table_mem" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← whnf (← goal.getType)
  let_expr List.Mem _ a xs := t | throwError "需要列表成员目标"
  let mut tail := xs
  let mut i := 0
  repeat
    let l ← whnf tail
    let_expr List.cons _ x rest := l | throwError "未找到匹配的规则行"
    if x == a || (← withReducible <| isDefEq x a) then
      let h ← mkEqRefl (← mkAppM ``Option.some #[a])
      let e ← mkAppOptM ``List.mem_of_getElem? #[none, some xs, some (mkNatLit i), some a, some h]
      goal.assign e
      replaceMainGoal []
      return
    tail := rest
    i := i + 1

end YesMetaZFC.Tactic.TableMem
