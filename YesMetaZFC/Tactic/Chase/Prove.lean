import YesMetaZFC.Tactic.Chase.Row
import YesMetaZFC.Tactic.ObtainDep

/-! # 追图引擎的证明后端

不依赖 `Balance`，既供 `chaseₛ`/`rowₛ` 直接调用，也供 `balance` 在配平失败时回退。
同时记录证明过程是否实际用到了映射规律，用于约束 `chaseₛ` 的适用范围。
-/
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

/-- 收集“规律”类常量：Arrow 内建投影与外延、登记表的 point/link、keyBook 值及 extra（chase_factor）。
不放入谓词名本身，避免仅仅出现在类型中的 `Rd_entry_d` 等被误判为映射规律。 -/
private def lawConsts (env : Environment) (extra : NameSet := {}) : NameSet := Id.run do
  let mut s : NameSet := extra
  for n in #[
    funN ++ `input_mem_of_pairMember, funN ++ `output_mem_of_pairMember,
    structN ++ `IsSetRelation.eq_of_pairMember_iff,
    fn0 ++ `bound_l, fn0 ++ `ext_l,
    inner ++ `fn0_of_function_l, inner ++ `fn0_function_l
  ] do s := s.insert n
  let book := catalog.getState env
  for (_, es) in book.point.toList do
    for e in es do s := s.insert e.decl
  for (_, es) in book.link.toList do
    for e in es do s := s.insert e.decl
  for (_, k) in (keyBook.getState env).toList do
    s := s.insert k.name
  return s

private def evidenceHead (env : Environment) (t : Expr) : Bool :=
  arrow t || t.isAppOf fn0 ||
    (catalog.getState env).slot.contains (nm t) ||
    (openTag.getState env).contains (nm t) ||
    (projectTag.getState env).contains (nm t)

/-- 收集被投影的自由变量，避免在纯遍历中反复调用 MetaM。 -/
private partial def projFVars (e : Expr) (acc : Array FVarId := #[]) : Array FVarId :=
  match e with
  | .proj _ _ s =>
    let acc := match s.consumeMData with
      | .fvar id => acc.push id
      | _ => acc
    projFVars s acc
  | .app f a => projFVars a (projFVars f acc)
  | .lam _ t b _ | .forallE _ t b _ => projFVars b (projFVars t acc)
  | .letE _ t v b _ => projFVars b (projFVars v (projFVars t acc))
  | .mdata _ b => projFVars b acc
  | _ => acc

/-- 证明是否消费了映射规律或对映射证据做了投影。 -/
private def mapUsed (e : Expr) (laws : NameSet) : MetaM Bool := do
  let env ← getEnv
  let book := catalog.getState env
  let opens := openTag.getState env
  let projs := projectTag.getState env
  let hit := (e.find? fun
    | .const n _ => laws.contains n
    | .proj n _ _ => book.slot.contains n || opens.contains n || projs.contains n
    | _ => false).isSome
  if hit then return true
  let lctx ← getLCtx
  for id in projFVars e do
    let some d := lctx.find? id | continue
    let ty := Flow.front (← instantiateMVars d.type)
    if evidenceHead env ty then return true
  return false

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

def leaf (t : Expr) (xs : Array Flow.Fact) (again : Expr → TacticM (Expr × Bool))
    (laws : NameSet) : TacticM (Expr × Bool) := do
  let p ← if t.isAppOf ``Eq then do pure (← Transfer.Ctx.build #[]).pool else localFacts
  let t := p.key t
  let init : DB := {target := t, cfg := ← config}
  let (_,s) ← (do
    initializeDB p xs
    if !(← get).owners.isEmpty then activate {pool := p} : Engine Unit).run init
  if let some h := s.known.find? (s.uf.key (normAtom t)) then
    let e ← s.uf.move h.row.t (normAtom t) h.row.e
    return (e, ← mapUsed e laws)
  if let some (_,a,b) := t.eq? then
    if let some h ← s.uf.eq? a b then
      return (h, ← mapUsed h laws)
    if let some ext ← s.extFor? p t then
      let u ← inferType ext
      if u.isForall then
        let before ← saveState
        try
          let (e, used) ← again u.bindingDomain!
          let pr := mkApp ext e
          return (pr, used || (← mapUsed pr laws))
        catch ex =>
          before.restore
          if ex.isRuntime || ex.isInterrupt then throw ex
          trace[chase.detail] "逐点比较未闭合 {ex.toMessageData}"
  let query ← packed t
  let go (motive : Option Expr) : TacticM (Expr × Bool) := do
    let (result,s) ← (do
      listen #[query]
      solve : Engine (Option Expr)).run {s with motive}
    trace[chase] "{s.stat.report}"
    if let some e := result then
      let e ← if let some u := motive then mkLetFVars #[u] e
        else if s.stat.opened >= 3 then shared t e else pure e
      return (e, ← mapUsed e laws)
    throwError (← diagnostic s t)
  if query.arity >= 8 then
    return ← withLetDecl `T (mkSort .zero) t fun u => go (some u)
  go none

/-- 两个方向独立引入前提，避免见证和由局部等式导出的等价类跨分支。 -/
partial def prove (raw : Expr) (xs : Array Flow.Fact) (laws : NameSet) : TacticM (Expr × Bool) := do
  let t ← unfoldMarked raw
  if let some (p,ext) ← finGoal? t then
    let h ← proveRow p xs
    let e ← if ext then mkFunExt h else pure h
    return (e, ← mapUsed e laws)
  if t.isForall then
    return ← withLocalDecl t.bindingName! t.binderInfo t.bindingDomain! fun x => do
      let (b, u) ← prove (t.bindingBody!.instantiate1 x) xs laws
      return (← mkLambdaFVars #[x] b, u)
  if let some (a,b) := t.iff? then
    let (l, u1) ← prove (← mkArrow a b) xs laws
    let (r, u2) ← prove (← mkArrow b a) xs laws
    return (mkApp4 (mkConst ``Iff.intro) a b l r, u1 || u2)
  if t.isAppOfArity ``And 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    let (l, u1) ← prove a xs laws
    let (r, u2) ← prove b xs laws
    return (mkApp4 (mkConst ``And.intro) a b l r, u1 || u2)
  leaf t xs (fun a => prove a xs laws) laws

/-- 追图结果，附带是否用到映射规律。 -/
def proveGoal (t : Expr) (facts : Array Flow.Fact) (extra : NameSet := {}) : TacticM (Expr × Bool) := do
  let laws := lawConsts (← getEnv) extra
  let (e, u) ← prove t facts laws
  let e ← instantiateMVars e
  return (e, u || (← mapUsed e laws))

/-- 运行追图证明器并赋值主目标，返回是否用到映射规律。 -/
def run (ts : Array Term) (extra : NameSet := {}) : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless ← isProp t do throwError "追图的目标应为命题"
  let (e, used) ← withNewMCtxDepth do
    let facts ← ts.mapM Transfer.readFact
    proveGoal t facts extra
  if e.hasExprMVar || e.hasSorry then throwError "证明仍含未定的项"
  unless ← g.checkedAssign e do throwError "见证超出当前分支"
  replaceMainGoal []
  return used

end YesMetaZFC.Tactic.Chase
