import YesMetaZFC.Tactic.Slim.Chain
import Lean.Meta.Check

/-! # 只化简证明和目标之间的单个差异

在两个应用树上同步下降。每层恰好一边相同才继续，另一边保留为公共上下文。
对差异两端使用原规则集。若能合流，只做一次等式消去。其余情形复用已经填好的化简缓存。
-/
open Lean Meta Elab Tactic
namespace YesMetaZFC.Tactic.Slim.Slice

structure Hole where
  src : Expr
  dst : Expr
  path : Array (Bool × Expr)

private def locate? (x y : Expr) : Option Hole := Id.run do
  let mut a := x.consumeMData.headBeta.consumeMData
  let mut b := y.consumeMData.headBeta.consumeMData
  unless a.isApp && b.isApp && a.getAppFn == b.getAppFn do return none
  let mut path := #[]
  while a.isApp && b.isApp do
    if a.appFn! == b.appFn! then
      path := path.push (true, a.appFn!)
      a := a.appArg!.consumeMData
      b := b.appArg!.consumeMData
    else if a.appArg! == b.appArg! then
      path := path.push (false, a.appArg!)
      a := a.appFn!.consumeMData
      b := b.appFn!.consumeMData
    else break
  if path.isEmpty || a == b || (path.size == 1 && a.isFVar && b.isFVar) then return none
  return some ⟨a,b,path⟩

private def motive (s : Hole) (α : Expr) : Expr := Id.run do
  let mut z := mkBVar 0
  for (left,e) in s.path.reverse do z := if left then mkApp e z else mkApp z e
  return mkLambda `x .default α z

private def add? (x : Expr) : Option (Expr × Expr) := do
  guard (x.isAppOfArity ``Nat.add 2 || x.isAppOfArity ``HAdd.hAdd 6)
  return (x.appFn!.appArg!.consumeMData,x.appArg!.consumeMData)

/-- 单个加法节点的结合、交换。先核对用户启用的规则，再按实际等式类型验收。 -/
private def commute? (ctx : Simp.Context) (a b : Expr) : MetaM (Option Expr) := do
  let some (x,z) := add? a | return none
  let some (v,y) := add? x | return none
  unless ctx.simpTheorems.any (·.isLemma (.decl ``Nat.add_comm)) &&
         ctx.simpTheorems.any (·.isLemma (.decl ``Nat.add_assoc)) do return none
  let p := mkApp3 (mkConst ``Nat.add_right_comm) v y z
  check p
  if ← isDefEq (← inferType p) (← mkEq a b) then return some p
  return none

private def fit (s : Hole) (h : Expr) (pack : MkSimpContextResult) (ctx : Simp.Context)
    (pat : Option Chain.Plan) : MetaM (Option Expr × Simp.State) := do
  let α ← inferType s.src
  if α != (← inferType s.dst) then return (none,{})
  if α.isConstOf ``Nat then
    if let some p ← commute? ctx s.src s.dst then
      let f := motive s α
      check f
      return (some (mkApp6 (mkConst ``Eq.subst [.succ .zero]) α f s.src s.dst p h),{})
  let (a,cache) ← Chain.normal pack ctx pat s.dst
  let (b,cache) ← Chain.normal pack ctx pat s.src {cache with numSteps := 0}
  if a.expr != b.expr && !(← withReducible <| isDefEq a.expr b.expr) then
    return (none,{cache with numSteps := 0})
  let p ← match a.proof?,b.proof? with
    | none,none => return (some h,cache)
    | some q,none => mkEqSymm q
    | none,some r => pure r
    | some q,some r => mkEqTrans r (← mkEqSymm q)
  let f := motive s α
  -- 依赖实参可能要求同时改动别的槽位，只保留类型正确的单孔动机。
  check f
  let v := mkApp6 (mkConst ``Eq.subst [← getLevel α]) α f s.src s.dst p h
  if v.hasMVar then return (none,{cache with numSteps := 0})
  return (some v,cache)

def attempt (arg : Syntax) (goal : Expr) (pack : MkSimpContextResult) (ctx : Simp.Context)
    (pat : Option Chain.Plan) : TacticM (Option Expr × Simp.State) := do
  unless arg.isIdent && !goal.hasMVar do return (none,{})
  let some h ← Term.isLocalIdent? arg | return (none,{})
  let src ← instantiateMVars (← inferType h)
  if src.hasMVar || src == goal then return (none,{})
  let some s := locate? src goal | return (none,{})
  unless ← isProp src do return (none,{})
  let c ← readThe Core.Context
  let cap := (← IO.getNumHeartbeats)-c.initHeartbeats+1000000
  if c.maxHeartbeats != 0 && cap ≥ c.maxHeartbeats then return (none,{})
  let st ← saveState
  let result ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => {c with maxHeartbeats := cap}) (fit s h pack ctx pat))
    (fun ex => do
      if ex.isInterrupt then throw ex
      st.restore (restoreInfo := true)
      Core.checkMaxHeartbeats "Slice"
      pure (none,{}))
  if result.1.isSome then discard <| Term.addTermInfo arg h (lctx? := ← getLCtx)
  return result

end YesMetaZFC.Tactic.Slim.Slice
