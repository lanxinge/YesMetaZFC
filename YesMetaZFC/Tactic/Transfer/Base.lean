import YesMetaZFC.Tactic.Flow.Index

/-! # 传输所用的局部证据
只依赖 Lean 和联合检索层。模型论中的定理按当前环境查找，因而不改变数学模块的导入次序。 -/
namespace YesMetaZFC.Tactic.Transfer
open Lean Meta Elab Tactic

initialize registerTraceClass `transfer
initialize registerTraceClass `transfer.detail

def zfc := `YesMetaZFC.SetTheory
def project := `YesMetaZFC.SetTheory.Definitional.Project
def inner := `YesMetaZFC.SetTheory.InnerModel
def internal := `YesMetaZFC.SetTheory.Internal
def domainN := `YesMetaZFC.SetTheory.Structure.Domain
def modelsN := `YesMetaZFC.SetTheory.Structure.Models
def satN := `YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
def envN := `YesMetaZFC.SetTheory.Env
def termN := `YesMetaZFC.SetTheory.Definitional.Term
def evalN := `YesMetaZFC.SetTheory.Definitional.Term.eval
def deltaN := `YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0
def sigmaN := `YesMetaZFC.SetTheory.Definitional.Project.Formula.IsSigma1
def closedN := `YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed
def envMapN := `YesMetaZFC.SetTheory.image_env_l
def smapN := `YesMetaZFC.SetTheory.Internal.Smap_d
def smemN := `YesMetaZFC.SetTheory.Internal.Smem_d
def peN := `YesMetaZFC.SetTheory.Pe_d
def entryN := `YesMetaZFC.SetTheory.InnerModel.Rd_entry_d
def pairN := `YesMetaZFC.SetTheory.Structure.PairMember

def norm (e : Expr) := Flow.front e

def inst (e : Expr) : MetaM Expr := do return norm (← instantiateMVars e)

def nameOf (e : Expr) := e.getAppFn.constName?.getD .anonymous

def unify (t u : Expr) : MetaM Unit := do
  unless t == u || (← isDefEq t u) do throwError "需要 {t}，实际为 {u}"

/-- 不允许由尝试一条读法时产生的赋值影响其它读法。 -/
def probe (k : MetaM α) : MetaM (Option α) := do
  let s ← saveState
  try return some (← k)
  catch ex =>
    s.restore
    if ex.isRuntime || ex.isInterrupt then throw ex
    return none

structure App where
  fn : Expr
  xs : Array Expr
  body : Expr
  deriving Inhabited

def App.read (f : Expr) (t? : Option Expr := none) : MetaM App := do
  let t ← match t? with
    | some t => pure t
    | none => inst (← inferType f)
  let (xs,_,ty) ← forallMetaTelescope t
  return ⟨f,xs,norm ty⟩

def App.named (n : Name) : MetaM App := do
  App.read (← mkConstWithFreshMVarLevels n)

def App.term (a : App) : MetaM Expr := do
  inst (mkAppN a.fn a.xs)

def App.check (a : App) : MetaM Expr := do
  let r ← a.term
  if r.hasExprMVar then
    for x in a.xs do
      if !(← x.mvarId!.isAssigned) then
        throwError "应用 {a.fn} 时尚缺 {← inst (← inferType x)}"
    throwError "应用 {a.fn} 时有尚未确定的参数"
  return r

structure Fact where
  e : Expr
  t : Expr
  deriving Inhabited

def Fact.of (e : Expr) : MetaM Fact := do
  pure ⟨e,← inst (← inferType e)⟩

structure Ctx where
  pool : Flow.Pool
  hints : Array Fact := #[]
  reads : Array Name := #[]
  points : Flow.Table Flow.Fact := {}
  elementary : PersistentHashMap Expr Fact := {}

def Ctx.key (c : Ctx) (t : Expr) := c.pool.key (norm t)

private def Ctx.addTheories (p : Flow.Pool) : MetaM Flow.Pool := do
  let mut out := p
  let env ← getEnv
  for f in p.rows do
    if !f.type.isAppOfArity modelsN 2 then continue
    let M := f.type.appFn!.appArg!
    let u := f.type.getAppFn.constLevels!
    let th := f.type.appArg!
    let mut h := f.proof
    if th.isConstOf (zfc ++ `ZFC) && env.contains (zfc ++ `ZFC.models_zf_l) then
      h := mkApp2 (mkConst (zfc ++ `ZFC.models_zf_l) u) M h
      out := out.add (mkApp2 (mkConst modelsN u) M (mkConst (zfc ++ `ZF))) h
    else if !th.isConstOf (zfc ++ `ZF) && !th.isConstOf (zfc ++ `KP) then continue
    if !th.isConstOf (zfc ++ `KP) && env.contains (zfc ++ `ZF.modelsKP) then
      let kp := mkApp2 (mkConst (zfc ++ `ZF.modelsKP) u) M h
      out := out.add (mkApp2 (mkConst modelsN u) M (mkConst (zfc ++ `KP))) kp
    out := out.add (mkApp (mkConst (zfc ++ `Extensional) u) M) (mkProj ``And 0 h)
  return out

/-- 对用户点名的结构或其投影，只打开一层已证明的字段。依赖字段按原结构投影。 -/
private def addFields (p : Flow.Pool) (e : Expr) : MetaM Flow.Pool := do
  let env ← getEnv
  let t ← inst (← inferType e)
  let n := nameOf t
  if !isStructure env n || n == ``And || n == ``Iff || n == smapN then return p
  let ctor := getStructureCtor env n
  if t.getAppNumArgs != ctor.numParams then return p
  let mut p := p
  for i in [:ctor.numFields] do
    let v := mkProj n i e
    let ty ← inst (← inferType v)
    if ← isProp ty then p := p.add (p.key ty) v
  return p

def Ctx.build (hints : Array Expr) : TacticM Ctx := do
  let mut p ← Flow.index #[]
  let mut hs := #[]
  let env ← getEnv
  let mut owners : ExprSet := {}
  for e in hints do
    let f ← Fact.of e
    hs := hs.push f
    if ← isProp f.t then p ← p.source e f.t
    else p := p.add (p.key f.t) e true
    if !f.t.isForall && !f.t.isAppOf smemN && !f.t.isAppOf modelsN then
      p ← addFields p e
    if let some info := env.getProjectionFnInfo? (nameOf e) then
      if let some owner := e.getAppArgs[info.numParams]? then
        unless owners.contains owner do
          owners := owners.insert owner
          p ← addFields p owner
  -- 一次整理初等性、内部模型与整行证据，子命题共享这些索引。
  let mut elementary : PersistentHashMap Expr Fact := {}
  for f in p.rows do
    if f.type.isAppOfArity peN 3 then
      elementary := elementary.insert f.type.appArg! ⟨f.proof,f.type⟩
    if f.type.isAppOf smemN then
      if let some u ← unfoldDefinition? f.type then p := p.add (p.key u) f.proof true
    if f.type.isForall && f.type.bindingDomain!.isAppOf ``Fin then
      let a := f.type.bindingBody!
      if a.isAppOfArity ``And 2 then
        let d := f.type.bindingDomain!
        for i in [:2] do
          let t := mkForall `i .default d a.getAppArgs[i]!
          let v := mkLambda `i .default d (mkProj ``And i (mkApp f.proof (mkBVar 0)))
          p := p.add t v
  let mut points : Flow.Table Flow.Fact := {}
  for f in p.quantified.findD 1 [] do
    let b := f.type.bindingBody!
    if f.type.bindingDomain!.isAppOf ``Fin && b.isApp && b.hasLooseBVar 0 then
      points := points.add b f true
  return {pool := ← addTheories p, hints := hs, points, elementary}

private def canMatch (x y : Expr) : Bool :=
  x.isForall == y.isForall && (x.isForall || x.getAppFn == y.getAppFn ||
    (x.isAppOf pairN && y.isAppOf entryN) || (x.isAppOf entryN && y.isAppOf pairN))

private def unique (t : Expr) (fs : List Flow.Fact) : MetaM (Option Expr) := do
  let s ← saveState
  -- 如果还有未检视的候选，不能把前缀中的命中当成唯一解。
  if t.hasExprMVar && !(fs.drop 24).isEmpty then return none
  let mut winner := none
  let mut saved := none
  for f in fs.take 24 do
    s.restore
    unless canMatch t f.type do continue
    if ← isDefEq t f.type then
      if !t.hasExprMVar then return some f.proof
      if winner.isSome then
        s.restore
        return none
      winner := some f.proof
      saved := some (← saveState)
  if let some state := saved then state.restore else s.restore
  return winner

/-- 先把赋值投影还原为真实对象，再用固定列检索。只在直接命中失败时处理这些投影。 -/
private def Ctx.reduceColumns (c : Ctx) (t : Expr) : MetaM Expr := do
  if !t.isApp || t.hasExprMVar then return t
  let mut args := t.getAppArgs
  let mut changed := false
  for j in [:args.size] do
    let e := args[j]!
    if e.isAppOfArity (envN ++ `bound) 4 || e.isAppOfArity evalN 4 || e.isAppOfArity ``Subtype.val 3 then
      let v ← whnf e
      if e != v then
        args := args.set! j v
        changed := true
  return if changed then c.key (mkAppN t.getAppFn args) else t

private def Ctx.bucket (c : Ctx) (pat : Expr) : Flow.Bucket Flow.Fact := Id.run do
  let b := c.pool.facts.best pat
  if b.len > 0 then return b
  -- 有定义相等而非语法相等的列时，用其它固定列缩小候选。
  let mut alt := c.pool.facts.all.findD (Flow.head pat) {}
  for v in c.pool.facts.hits pat do
    if v.len < alt.len then alt := v
  if alt.len > 24 then return {}
  return alt

/-- 整行证据也可读取单一坐标。只从已经指定的对象反求下标，不枚举 Fin 的所有元素。 -/
private def Ctx.point? (c : Ctx) (t key : Expr) : MetaM (Option Expr) := do
  if t.hasExprMVar then return none
  for bucket in c.points.hits key do
    for f in bucket.rev.take 24 do
      let b := f.type.bindingBody!
      if let some xs := Flow.fit b t 0 #[none] then
        if let some x := xs[0]! then
          if ← isDefEqGuarded f.type.bindingDomain! (← inferType x) then return some (mkApp f.proof x)
      if let some h ← probe do
          let i ← mkFreshExprMVar f.type.bindingDomain!
          unless ← isDefEq (b.instantiate1 i) t do failure
          let i ← inst i
          if i.hasExprMVar then failure
          return mkApp f.proof i
        then return some h
  return none

/-- 有未定对象时只收下由固定列唯一决定的结果。显式证据可以指定一个分支。 -/
def Ctx.find (c : Ctx) (ty : Expr) : MetaM (Option Expr) := do
  let t := c.key (← inst ty)
  if let some e := c.pool.known.find? t then return some e
  let u ← c.reduceColumns t
  if u != t then
    if let some e := c.pool.known.find? u then return some e
  let t := u
  for h in c.hints do
    if canMatch t h.t then
      let s ← saveState
      if ← isDefEq t h.t then return some h.e
      s.restore
  if t.isForall then
    return ← unique t (c.pool.quantified.findD t.getForallArity [])
  if !t.isApp && !t.isFVar then return none
  let mask := if t.hasExprMVar then t.replace fun e => if e.isMVar then some (mkBVar 0) else none
    else t
  let small := c.bucket mask
  if small.len > 0 then
    if let some h ← unique t small.rev then return some h
  if let some h ← c.point? t t then return some h
  if t.isAppOfArity pairN 6 || t.isAppOfArity entryN 4 then
    let a := t.getAppArgs
    let n := if t.isAppOf pairN then entryN else pairN
    let levels := t.getAppFn.constLevels!
    let args := if t.isAppOf pairN then #[a[0]!,a[3]!,a[4]!,a[5]!]
      else #[a[0]!,mkBVar 0,mkBVar 0,a[1]!,a[2]!,a[3]!]
    let v := mkAppN (mkConst n levels) args
    let alts := c.bucket v
    if let some h ← unique t alts.rev then return some h
    if let some h ← c.point? t v then return some h
  return none

/-- 子结构的外延性来自已有的传递性和实际成员关系，不从载体类型猜测。 -/
private def Ctx.theory? (c : Ctx) (t : Expr) : MetaM (Option Expr) := do
  let isTheory := t.isAppOfArity modelsN 2
  let model := nameOf (if isTheory then t.appFn!.appArg! else t.appArg!)
  let n := if isTheory then smapN ++ `native_models_l
    else if model == inner ++ `rt_model_l then inner ++ `rt_model_ext_l
    else if model == internal ++ `smdl_structure_l then internal ++ `smem_ext_l
    else Name.anonymous
  if n.isAnonymous || !(← getEnv).contains n then return none
  probe do
    let a ← App.named n
    unify a.body t
    if isTheory then
      let some g := c.hints.find? (·.t.isAppOf smapN) | failure
      for x in a.xs do
        if (← inferType x).isAppOf smapN then
          unify (← inst (← inferType x)) g.t
          x.mvarId!.assign g.e
    for _ in [:2] do
      for x in a.xs do
        if ← x.mvarId!.isAssigned then continue
        let u ← inst (← inferType x)
        unless ← isProp u do continue
        if let some e ← c.find u then unify x e
    if isTheory then
      for x in a.xs do
        if !(← x.mvarId!.isAssigned) then trace[transfer.detail] "理论传输未确定 {← inst (← inferType x)}"
    a.check

def Ctx.proof? (c : Ctx) (t : Expr) : MetaM (Option Expr) := do
  if let some h ← c.find t then return some h
  if t.hasExprMVar then return none
  if t.isAppOfArity (zfc ++ `Extensional) 1 || t.isAppOfArity modelsN 2 then
    return ← c.theory? (c.key t)
  if let some (_,a,b) := t.eq? then
    if ← isDefEq a b then return some (← mkEqRefl b)
  if t.isForall then
    return ← forallTelescope t fun xs b => do
      if let some (_,l,r) := b.eq? then
        if ← isDefEq l r then return some (← mkLambdaFVars xs (← mkEqRefl r))
      return none
  return none

def Ctx.fill (c : Ctx) (a : App) (except : Array Expr := #[]) : MetaM Unit := do
  for _ in [:2] do
    let mut progress := false
    for x in a.xs do
      if except.contains x || (← x.mvarId!.isAssigned) then continue
      let t ← inst (← inferType x)
      unless ← isProp t do continue
      if let some e ← c.proof? t then
        unify x e
        progress := true
    unless progress do break

/-- 精化传输或追图参数；允许把未指定的局部参数抽象回量词。 -/
def termValue (t : Term) (partialApp := false) : TacticM Expr := do
  let e ← withoutRecover <| elabTermForApply t (mayPostpone := false)
  let e ← instantiateMVars e
  if e.isMVar || e.hasSorry then throwErrorAt t "请提供已有证明或映射"
  if e.hasExprMVar then
    unless partialApp do throwErrorAt t "请固定该项的必要参数"
    return (← abstractMVars e (levels := false)).expr
  return e

/-- 追图参数与传输提示共享精化方式，未指定的局部参数抽象回量词。 -/
def readFact (t : Term) : TacticM Flow.Fact := do
  let e ← termValue t true
  return ⟨← instantiateMVars (← inferType e), e, none⟩

end YesMetaZFC.Tactic.Transfer
