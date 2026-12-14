import Lean.Elab.Command
import Lean.Meta.Basic
import Lean.Util.Sorry

/-! # 按结论复用定理节点

按带绑定变量的结论形状检索已经导入的定理。只允许完整的定理应用和已有证据。
索引只提供候选，不会把未验证的匹配交给证明，更不会生成额外前提。
-/

namespace ProofNodes
open Lean Meta Elab

initialize registerTraceClass `proofNodes

register_option proofNodes.maxTries : Nat := {
  defValue := 12
  descr := "一次查找至多尝试的定理数，设为零关闭复用。"
}

/-- 忽略外部实参，保留量词下绑定变量的次序、联结词和谓词头。
例如两个交集使用不同的模型与集合，仍能进入同一组。 -/
private partial def shape (e : Expr) (depth : Nat) : UInt64 := Id.run do
  let e := e.consumeMData
  match e with
  | .bvar k => return if k < depth then mixHash 1 (hash k) else 0
  | .lam _ _ b _ => return mixHash 2 (shape b (depth+1))
  | .forallE _ t b _ => return mixHash (mixHash 3 (shape t depth)) (shape b (depth+1))
  | .app .. =>
    let f := e.getAppFn
    let mut linked := false
    let mut code := hash (f.constName?.getD .anonymous)
    for a in e.getAppArgs do
      let v := shape a depth
      linked := linked || v != 0
      code := mixHash code v
    return if linked then code else 0
  | _ => return 0

private def key (e : Expr) : UInt64 :=
  let t := e.consumeMData
  mixHash (hash (t.getAppFn.constName?.getD .anonymous, t.getAppNumArgs)) (shape t 0)

private abbrev Table := Std.HashMap UInt64 (Array Name)
private abbrev Entry := UInt64 × Name
private def add (t : Table) (e : Entry) : Table :=
  t.alter e.1 fun xs => some ((xs.getD #[]).push e.2)

initialize book : SimplePersistentEnvExtension Entry Table ←
  registerSimplePersistentEnvExtension {
    addEntryFn := add
    addImportedFn := mkStateFromImportedEntries add {}
  }

/-- 构建入口时按模块前缀和结论常量登记可见定理，默认只登记存在定理。 -/
def collect (root : Name) (head : Name := ``Exists) : Command.CommandElabM Unit := do
  let env ← getEnv
  let mut entries := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless root.isPrefixOf mod do continue
    for decl in data.constants do
      let .thmInfo th := decl | continue
      if isPrivateName th.name || th.name.isInternal then continue
      let mut t := th.type
      while t.isForall do t := t.bindingBody!
      unless t.consumeMData.isAppOf head do continue
      if th.type.hasSorry || th.value.hasSorry then continue
      entries := entries.push (key t,th.name)
  modifyEnv fun e => entries.foldl (fun e item => book.addEntry e item) e
  trace[proofNodes] "为 {head} 登记 {entries.size} 条定理，共 {(book.getState (← getEnv)).size} 种形状"

/-- 只在结论已确定数据参数后尝试补证明。既不猜对象，也不从证明中引入新变量。 -/
private def applyKnown? (n : Name) (goal : Expr) (evidence : Array Expr) :
    MetaM (Option Expr) := do
  let snap ← Meta.saveState
  try
    withNewMCtxDepth <| withReducible do
      let f ← mkConstWithFreshMVarLevels n
      let (xs,_,res) ← forallMetaTelescope (← inferType f)
      unless ← isDefEq res goal do return none
      for x in xs do
        if ← x.mvarId!.isAssigned then continue
        let want ← instantiateMVars (← inferType x)
        if want.hasExprMVar || !(← isProp want) then return none
        let mut found := false
        for h in evidence do
          if ← isDefEq (← inferType h) want then
            x.mvarId!.assign h
            found := true
            break
        unless found do return none
      let v ← instantiateMVars (mkAppN f xs)
      if v.hasMVar || v.hasLooseBVars then return none
      unless ← isDefEq (← inferType v) goal do return none
      return some v
  catch e =>
    if e.isInterrupt || e.isMaxHeartbeat || e.isMaxRecDepth then throw e
    return none
  finally snap.restore

/-- 对已经共享的表达式只计一次。用共同的目标作为已知部分，按新增节点比较。 -/
private partial def visit (seen : Std.HashSet Expr) (e : Expr) : Std.HashSet Expr := Id.run do
  if seen.contains e then return seen
  let s := seen.insert e
  match e with
  | .app f a | .lam _ f a _ | .forallE _ f a _ => return visit (visit s f) a
  | .mdata _ v | .proj _ _ v => return visit s v
  | .letE _ t v b _ => return visit (visit (visit s t) v) b
  | _ => return s

/-- 局部完整证据优先。其余候选只在严格缩小当前构造时采用。 -/
def reuse (goal original : Expr) (evidence : Array Expr := #[]) : MetaM Expr := do
  let budget := proofNodes.maxTries.get (← getOptions)
  if budget == 0 then return original
  let goal ← instantiateMVars goal
  if goal.hasMVar || goal.hasLooseBVars then return original
  let lctx ← getLCtx
  for d in lctx do
    if !d.isImplementationDetail && d.type == goal then
      trace[proofNodes] "直接复用局部证据 {d.userName}"
      return d.toExpr
  let some names := (book.getState (← getEnv))[key goal]? | return original
  let mut start : Std.HashSet Expr := {}
  let mut limit := 0
  let mut best := original
  for n in names, _ in [:budget] do
    let some e ← applyKnown? n goal evidence | continue
    if limit == 0 then
      start := visit {} goal
      limit := (visit start original).size
    let size := (visit start e).size
    if size < limit then
      trace[proofNodes] "{n} 将本次构造的新增节点从 {limit-start.size} 减至 {size-start.size}"
      best := e
      limit := size
  return best

/-- 已有目标绑定，或目标含需跨层重复的结构时，沿用仓库的目标共享。
只含局部变量的孤立原子目标直接使用存在消去，避免另建 let 绑定。 -/
def shareTarget (target : Expr) : MetaM Bool := do
  let t := (← instantiateMVars target).consumeMData
  if t.isForall || t.isLet || t.getAppArgs.any (fun a => a.isApp || a.isLambda || a.isForall) then
    return true
  for d in ← getLCtx do
    if d.isLet && d.isImplementationDetail && d.value.consumeMData == t then return true
  return false

end ProofNodes
