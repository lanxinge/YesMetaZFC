import YesMetaZFC.Tactic.Transfer
import YesMetaZFC.Tactic.Balance

/-! # 交换图的点层证明 -/
namespace YesMetaZFC.Tactic.Chase
open Lean Meta Elab Tactic

private def localFacts : TacticM Flow.Pool := do
  let book := catalog.getState (← getEnv)
  if (← getLCtx).any fun d => book.slot.contains (nm d.type) ||
      d.type.isAppOf fn0 || d.type.isAppOf Transfer.smemN then
    return (← Transfer.Ctx.build #[]).pool
  Flow.localIndex (deferColumns := true)

/-- 对尚未绑定的参数保留空位，不能把一条候选规则的失败说成反例。 -/
private def invisible (l : LocalContext) (e : Expr) : Bool :=
  e.hasLooseBVars || (e.hasFVar && (e.find? fun x => x.isFVar && !l.contains x.fvarId!).isSome)

private def renderGap (l : LocalContext) (t : Expr) : MessageData := Id.run do
  if !invisible l t then return m!"{t}"
  let mut msg := m!"{nm t}"
  for a in t.getAppArgs do
    msg := msg ++ (if invisible l a then m!" _" else if a.isApp then m!" ({a})" else m!" {a}")
  return msg

private def diagnostic (s : DB) (t : Expr) : MetaM MessageData := do
  let mut msg := m!"尚未证得 {t}\n{s.stat.report}"
  if s.stat.ticks >= s.cfg.maxSteps then msg := msg ++ m!"，达到 chase.maxSteps"
  if s.stat.opened >= s.cfg.maxPoints && !(s.urgent.isEmpty && s.ready.isEmpty &&
      s.wait.isEmpty && s.delayed.isEmpty) then msg := msg ++ m!"，达到 chase.maxPoints"
  if s.stat.clipped > 0 then msg := msg ++ m!"，达到 chase.maxDepth"
  let l ← getLCtx
  if let some r := s.missing then
    msg := msg ++ m!"\n候选前提未匹配 {renderGap l r}"
  let facts := s.arrows
  let mut printed := 0
  let pat ← queryOf t
  for f in facts do
    if invisible l f.t then continue
    let a := f.t.getAppArgs
    for h in pat.needs do
      unless isEdge h && a[3]! == h.appArg! do continue
      let x := h.appFn!.appFn!.appArg!
      if x.hasLooseBVars then continue
      let m := mkApp3 (mkConst member f.t.getAppFn.constLevels!) a[0]! x a[4]!
      unless s.known.contains (s.uf.key m) do
        msg := msg ++ m!"\n沿 {a[3]!} 取像还需要 {m}"
    if printed < 4 then
      msg := msg ++ m!"\n可用函数 {a[3]!} ∶ {a[4]!} → {a[5]!}"
      printed := printed+1
  if facts.size > printed then msg := msg ++ m!"\n另有 {facts.size - printed} 条函数证据"
  return msg

/-- 长存在前缀用已有 pack 构造器按块验证。模板只编译一次，
后续连接只替换对象与证据，且所有临时局部变量都已抽象。 -/
private def packed (t : Expr) : TacticM Plan := do
  let r ← queryOf t
  if r.arity < 4 then return r
  let mut args := #[]
  let mut locals := #[]
  let mut ctx ← getLCtx
  let mut body := t
  for _ in [:r.arity] do
    if !body.isAppOfArity ``Exists 2 then return r
    let n ← mkFreshUserName `w
    let id ← mkFreshFVarId
    ctx := ctx.mkLocalDecl id n body.appFn!.appArg!
    locals := locals.push (mkFVar id)
    args := args.push (mkIdent n : Term)
    body := norm (body.appArg!.beta #[mkFVar id])
  let vals := locals
  for a in r.needs do
    let n ← mkFreshUserName `p
    let id ← mkFreshFVarId
    ctx := ctx.mkLocalDecl id n (a.instantiateRev vals)
    locals := locals.push (mkFVar id)
    args := args.push (mkIdent n : Term)
  let v ← observing? <| withoutRecover <| withLCtx ctx (← getLocalInstances) do
    let e ← elabTermEnsuringType (← `(pack⟨$args,*⟩)) t
    let e ← instantiateMVars e
    if e.hasExprMVar || e.hasSorry then failure
    pure (e.abstract locals)
  if let some e := v then
    trace[chase.detail] "分块打包 {r.arity} 个见证"
    return {r with proof := e}
  return r

/-- 避免长目标在每个消去分支下重复移位。 -/
private def shared (t e : Expr) : MetaM Expr := do
  if !e.isAppOfArity ``Exists.elim 5 || !t.hasFVar then return e
  if !e.appArg!.getLambdaBody.isAppOf ``Exists.elim then return e
  withLetDecl `T (mkSort .zero) t fun x =>
    mkLetFVars #[x] (e.replace fun v => if v == t then some x else none)

def leaf (t : Expr) (xs : Array Flow.Fact) (again : Expr → TacticM Expr) : TacticM Expr := do
  let p ← if t.isAppOf ``Eq then do pure (← Transfer.Ctx.build #[]).pool else localFacts
  let t := p.key t
  let init : DB := {target := t, cfg := ← config}
  let (_,s) ← (do
    initializeDB p xs
    if !(← get).owners.isEmpty then activate {pool := p} : Engine Unit).run init
  if let some h := s.known.find? (s.uf.key (normAtom t)) then
    return ← s.uf.move h.row.t (normAtom t) h.row.e
  if let some (_,a,b) := t.eq? then
    if let some h ← s.uf.eq? a b then return h
    if let some ext ← s.extFor? p t then
      let u ← inferType ext
      if u.isForall then
        let before ← saveState
        try
          let e ← again u.bindingDomain!
          return mkApp ext e
        catch ex =>
          before.restore
          if ex.isRuntime || ex.isInterrupt then throw ex
          trace[chase.detail] "逐点比较未闭合 {ex.toMessageData}"
  let query ← packed t
  let go (motive : Option Expr) : TacticM Expr := do
    let (result,s) ← (do
      listen #[query]
      solve : Engine (Option Expr)).run {s with motive}
    trace[chase] "{s.stat.report}"
    if let some e := result then
      if let some u := motive then return ← mkLetFVars #[u] e
      return ← if s.stat.opened >= 3 then shared t e else pure e
    throwError (← diagnostic s t)
  if query.arity >= 8 then
    return ← withLetDecl `T (mkSort .zero) t fun u => go (some u)
  go none

/-- 两个方向独立引入前提，避免见证和由局部等式导出的等价类跨分支。 -/
partial def prove (raw : Expr) (xs : Array Flow.Fact) : TacticM Expr := do
  let t ← unfoldMarked raw
  if let some (p,ext) ← finGoal? t then
    let h ← proveRow p xs
    return ← if ext then mkFunExt h else pure h
  if t.isForall then
    return ← withLocalDecl t.bindingName! t.binderInfo t.bindingDomain! fun x => do
      mkLambdaFVars #[x] (← prove (t.bindingBody!.instantiate1 x) xs)
  if let some (a,b) := t.iff? then
    let l ← prove (← mkArrow a b) xs
    let r ← prove (← mkArrow b a) xs
    return mkApp4 (mkConst ``Iff.intro) a b l r
  if t.isAppOfArity ``And 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    return mkApp4 (mkConst ``And.intro) a b (← prove a xs) (← prove b xs)
  leaf t xs (fun a => prove a xs)

def run (ts : Array Term) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless ← isProp t do throwError "追图的目标应为命题"
  let e ← withNewMCtxDepth do
    let facts ← ts.mapM Transfer.readFact
    instantiateMVars (← prove t facts)
  if e.hasExprMVar || e.hasSorry then throwError "证明仍含未定的项"
  unless ← g.checkedAssign e do throwError "见证超出当前分支"
  replaceMainGoal []

initialize factorTag : LabelExtension ← registerLabelAttr `chase_factor "用配平器反向实例化的映射定理"

/-- 只让配平器确定上层定理的槽位，剩余交换图各在自己的上下文中求解。 -/
def combine (ts hints : Array Term) : TacticM Unit := do
  if ts.isEmpty then return ← run hints
  evalTactic (← `(tactic| refine_balance [$ts,*]))
  let rest ← getUnsolvedGoals
  for g in rest do
    if ← g.isAssigned then continue
    setGoals [g]
    run hints
  setGoals []

private def replay (initial : Tactic.SavedState) (g : MVarId) : TacticM Unit := do
  let pr ← instantiateMVars (mkMVar g)
  try TryThis.addExactSuggestion (← getRef) pr (checkState? := some initial)
  catch e =>
    if e.isRuntime || e.isInterrupt then throw e
    withOptions (pp.explicit.set · true) do
      TryThis.addExactSuggestion (← getRef) pr (checkState? := some initial)

def dispatch (ts : Array Term) (suggest := false) : TacticM Unit := withMainContext do
  let initial ← Tactic.saveState
  let g ← getMainGoal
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
  try
    combine lemmas facts
    if suggest then replay initial g
  catch e =>
    initial.restore
    throw e

syntax (name := chaseTac) "chaseₛ" (" [" term,* "]")? : tactic
syntax (name := rowTac) "rowₛ" (" [" term,* "]")? : tactic
syntax (name := chaseQuery) "chaseₛ?" (" [" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| rowₛ $[[$ts:term,*]]?) => do
    unless (← finGoal? (← getMainTarget)).isSome do throwError "rowₛ 需要有限行或有限行相等目标"
    dispatch (ts.map (·.getElems) |>.getD #[])
  | `(tactic| chaseₛ $[[$ts:term,*]]?) => dispatch (ts.map (·.getElems) |>.getD #[])
  | `(tactic| chaseₛ? $[[$ts:term,*]]?) => dispatch (ts.map (·.getElems) |>.getD #[]) true

elab &"balance" "[" ts:term,* "]" &"via" "chaseₛ" "[" hs:term,* "]" : tactic =>
  combine ts.getElems hs.getElems

end YesMetaZFC.Tactic.Chase
