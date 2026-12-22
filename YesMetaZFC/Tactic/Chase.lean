import YesMetaZFC.Tactic.Chase.Prove
import YesMetaZFC.Tactic.Transfer
import YesMetaZFC.Tactic.Balance

/-! # 交换图、有限行与因子分解的战术入口

`chaseₛ` 仅用于真正涉及映射规律或交换图的目标；一般收尾请用 `balance`。
有限行或有限行相等目标请用 `rowₛ`。显式 `as` 将结论或像点留在当前分支。
-/
namespace YesMetaZFC.Tactic.Chase
open Lean Meta Elab Tactic

initialize factorTag : LabelExtension ← registerLabelAttr `chase_factor "用配平器反向实例化的映射定理"

/-- 只让配平器确定上层定理的槽位，剩余交换图各在自己的上下文中求解。 -/
def combine (ts hints : Array Term) (extra : NameSet := {}) : TacticM Bool := do
  if ts.isEmpty then return ← run hints extra
  evalTactic (← `(tactic| refine_balance [$ts,*]))
  let rest ← getUnsolvedGoals
  for g in rest do
    if ← g.isAssigned then continue
    setGoals [g]
    discard <| run hints extra
  setGoals []
  return true

private def replay (initial : Tactic.SavedState) (g : MVarId) : TacticM Unit := do
  let pr ← instantiateMVars (mkMVar g)
  try TryThis.addExactSuggestion (← getRef) pr (checkState? := some initial)
  catch e =>
    if e.isRuntime || e.isInterrupt then throw e
    withOptions (pp.explicit.set · true) do
      TryThis.addExactSuggestion (← getRef) pr (checkState? := some initial)

def dispatch (ts : Array Term) (suggest := false) (allowAny := false) : TacticM Unit := withMainContext do
  let initial ← Tactic.saveState
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let isFin ← if allowAny then pure false else Option.isSome <$> finGoal? target
  let attrs := factorTag.getState (← getEnv)
  let mut lemmas := #[]
  let mut facts := #[]
  for t in ts do
    if !attrs.isEmpty && t.raw.isIdent then
      if let some e ← Term.resolveId? t.raw (withInfo := true) then
        if attrs.contains (nm e) then
          lemmas := lemmas.push t
          continue
    facts := facts.push t
  let extra : NameSet := attrs.foldl (·.insert ·) {}
  try
    let used ← combine lemmas facts extra
    if !allowAny then
      if isFin then
        throwErrorAt (← getRef) "有限行目标请用 rowₛ"
      else if !used then
        throwErrorAt (← getRef) "该目标未用到映射规律，请用 balance"
    if suggest then replay initial g
  catch e =>
    initial.restore
    throw e

syntax (name := chaseTac) "chaseₛ" (" [" term,* "]")? : tactic
syntax (name := rowTac) "rowₛ" (" [" term,* "]")? : tactic
syntax (name := chaseQuery) "chaseₛ?" (" [" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| rowₛ $[[$ts:term,*]]?) => withMainContext do
    unless (← finGoal? (← getMainTarget)).isSome do throwError "rowₛ 需要有限行或有限行相等目标"
    dispatch (ts.map (·.getElems) |>.getD #[]) false true
  | `(tactic| chaseₛ $[[$ts:term,*]]?) => dispatch (ts.map (·.getElems) |>.getD #[])
  | `(tactic| chaseₛ? $[[$ts:term,*]]?) => dispatch (ts.map (·.getElems) |>.getD #[]) true

open Lean.Parser.Tactic (rcasesPatMed)

/-- 把一个图上结论交给后续证明。命名保留命题，模式按局部存在消去解构。 -/
syntax (name := chaseFact) "chaseₛ" (" [" term,* "]")? &" as " rcasesPatMed " : " term : tactic
macro_rules
  | `(tactic| chaseₛ $[[$xs:term,*]]? as $p:rcasesPatMed : $t:term) =>
    `(tactic| obtain_dep $p:rcasesPatMed := (show $t from by chaseₛ $[[$xs,*]]?))

/-- 只从给定函数的真实全定义性取值。单值性、普通关系或任意同名集合都不够。 -/
private def totalFor (h : Flow.Fact) : Option Expr := do
  let t := Flow.front h.type
  let left := mkProj ``And 0
  let right := mkProj ``And 1
  if t.isAppOfArity fn0 4 then return left (right h.proof)
  let e ← if t.isAppOfArity funN 6 then some h.proof
    else if t.isAppOfArity injN 6 then some (left h.proof)
    else if t.isAppOfArity bijN 6 then some (left (left h.proof))
    else none
  return right (right e)

private def memberFor (h : Flow.Fact) (need : Expr) (facts : Array Flow.Fact) : TacticM Expr := do
  for u in facts do
    if ← isDefEqGuarded u.type need then return u.proof
  let local? := (← getLCtx).findDeclRev? fun d =>
    if !d.isImplementationDetail && Flow.front d.type == need then some d.toExpr else none
  if let some v := local? then return v
  let c : Transfer.Ctx := {pool := ← Flow.localIndex (deferColumns := true)}
  if let some v ← c.proof? need then return v
  return (← proveGoal need (facts.push h)).1

/-- 用已有成员证据直接取像，缺少时才沿提示和上下文追图。 -/
private def nameImage (f x : Term) (hs : Array Term) : TacticM Expr := do
  let h ← Transfer.readFact f
  let some get := totalFor h | throwErrorAt f "首项需要从指定定义域到陪域的函数、单射、双射或 Fn0_d 证据"
  let ty ← whnf (← inferType get)
  let a ← elabTermEnsuringType x ty.bindingDomain!
  let a ← instantiateMVars a
  let q := mkApp get a
  let need := (← whnf (← inferType q)).bindingDomain!
  let facts ← hs.mapM Transfer.readFact
  let v ← memberFor h need facts
  let e ← instantiateMVars (mkApp q v)
  if e.hasExprMVar || e.hasSorry then throwErrorAt x "取像的点或证据未确定"
  return e

syntax (name := chaseAt) "chaseₛ" " [" term,+ "]" " at " term:max &" as " rcasesPatMed : tactic
elab_rules : tactic
  | `(tactic| chaseₛ [$xs:term,*] at $x:term as $p:rcasesPatMed) => withMainContext do
    let ts := xs.getElems
    let e ← withNewMCtxDepth <| nameImage ts[0]! x (ts.extract 1 ts.size)
    let v ← Term.exprToSyntax e
    evalTactic (← `(tactic| obtain_dep $p:rcasesPatMed := $v))

end YesMetaZFC.Tactic.Chase
