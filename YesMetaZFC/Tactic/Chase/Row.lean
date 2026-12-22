import YesMetaZFC.Tactic.Chase.Engine
import Lean.Meta.Offset
import YesMetaZFC.Tactic.Transfer.Reading

/-! # 追图和传输共用的有限行

保留已有的整行证明。实际分列时只创建一个依赖 motive；多列缺失也只做
一次事实饱和。赋值与语义传输使用同一个行构造函数。
-/
namespace YesMetaZFC.Tactic.Chase
open Lean Meta Elab

/-- 单参数的整行证据只在查询已经给出坐标时实例化。
例如查询 f (xs i) 时，从 xs i 恢复下标，不枚举 i 的类型。 -/
private def atGoal (p : Flow.Pool) (points : ExprSet) : MetaM Flow.Pool := do
  if points.isEmpty then return p
  let mut q := p
  for f in p.rows do
    let t := f.type
    unless t.isForall && t.bindingBody!.hasLooseBVar 0 do continue
    let b := normAtom t.bindingBody!
    unless isEdge b || b.isAppOfArity member 3 do continue
    let args := if isEdge b then #[b.appFn!.appFn!.appArg!,b.appFn!.appArg!] else #[b.appFn!.appArg!]
    for a in args do
      unless a.hasLooseBVar 0 do continue
      for x in points do
        let some vs := Flow.matchArgs 1 a x | continue
        let i := vs[0]!
        if ← isDefEqGuarded t.bindingDomain! (← inferType i) then
          q := q.add (b.instantiate1 i) (mkApp f.proof i)
  return q

def initializeDB (p : Flow.Pool) (xs : Array Flow.Fact) : Engine Unit := do
  let goal := (← get).target
  let p ← atGoal p (Focus.mark {} goal).points
  let active ← focus p xs goal
  let keyAt := keyBook.getState (← getEnv)
  let source := xs.foldl (fun q x => q.add (p.key x.type) x.proof) p
  modify fun d => {d with focus := active, keyAt, source, indexed := !p.facts.all.isEmpty}
  for x in xs do
    give (p.key x.type) x.proof 0 true true
  for f in p.rows.reverse do
    let t := f.type
    if !active.admit t then continue
    if t.isForall && !(← isProp t) then continue
    if t.isForall || isEdge t || arrow t || t.isAppOf ``Eq || t.isAppOf ``And ||
        t.isAppOf ``Exists || t.isAppOf ``Iff || t.isAppOf member ||
        (t.isApp && (← isProp t)) then
      give t f.proof 0 true

def enrich (ctx : Transfer.Ctx) (s : DB) : MetaM Transfer.Ctx := do
  let mut p := ctx.pool
  for (key,h) in s.known.toList do
    if p.known.contains key then continue
    if isEdge key || key.isAppOf member || key.isAppOf Transfer.smapN then
      p := p.add key (← s.uf.move h.row.t key h.row.e)
  return {ctx with pool := p}

def Stats.report (s : Stats) : MessageData :=
  m!"候选 {s.ticks}，命中 {s.joined}，事实 {s.facts}，规则 {s.rules}，等式 {s.merged}，更新 {s.moves}，取点 {s.opened}，深度 {s.depth}，复用 {s.skipped}，截断 {s.clipped}"

private def directEq (c : Transfer.Ctx) (x y : Expr) : MetaM (Option Expr) := do
  if x == y || (← isDefEqGuarded x y) then return some (← mkEqRefl x)
  if let some h ← c.proof? (← mkEq x y) then return some h
  if let some h ← c.proof? (← mkEq y x) then return some (← mkEqSymm h)
  return none

private def column (c : Transfer.Ctx) (u : Union) (t : Expr) : MetaM (Option Expr) := do
  let some (_,x,y) := t.eq? | return ← c.proof? t
  if let some h ← directEq c x y then return some h
  let x ← whnf x
  let y ← whnf y
  if let some h ← u.eq? x y then return some h
  if !x.isApp || !y.isApp || x.appFn! != y.appFn! then return none
  if let some h ← directEq c x.appArg! y.appArg! then return some (← mkCongrArg x.appFn! h)
  return none

/-- 一条记录等式可一次给出若干非依赖坐标的等式。只在普通按列检索失败后读取。 -/
private def readFields (c : Transfer.Ctx) : MetaM Transfer.Ctx := do
  let env ← getEnv
  let mut p := c.pool
  for f in c.pool.rows do
    let some (ty,x,y) := f.type.eq? | continue
    let n := nm ty
    unless isStructure env n do continue
    let ctor := getStructureCtor env n
    unless ty.getAppNumArgs == ctor.numParams do continue
    for i in [:ctor.numFields] do
      let a := mkProj n i x
      let b := mkProj n i y
      let fn := mkLambda `u .default ty (mkProj n i (mkBVar 0))
      if (← inferType fn).bindingBody!.hasLooseBVar 0 then continue
      let t ← mkEq (← whnf a) (← whnf b)
      if !p.known.contains t then p := p.add t (← mkCongrArg fn f.proof)
  return {c with pool := p}

/-- 宽度为 n+k 时只拆已知的 k 列，余下的 Fin n 用同一条全称证据。
    不推测 n，也不逐个生成未知尾段的坐标。 -/
private def provePrefix (c : Transfer.Ctx) (t : Expr) : MetaM Expr := do
  if let some h ← c.proof? t then return h
  let some (n,k) ← (Lean.Meta.isOffset? t.bindingDomain!.appArg!).run
    | throwError "符号长度需要整行证据 {t}"
  if k == 0 || k > chase.maxSteps.get (← getOptions) then
    throwError "行前缀长度 {k} 需要整行证据"
  let family := mkLambda `i .default t.bindingDomain! t.bindingBody!
  withLetDecl `F (← inferType family) family fun f => do
    let mut m := f
    let mut cases := #[]
    for j in [:k] do
      let w ← Lean.Meta.mkOffset n (k-j-1)
      let z := mkApp3 (mkConst ``Fin.mk) (mkNatSucc w) (mkNatLit 0) (mkApp (mkConst ``Nat.zero_lt_succ) w)
      let p ← whnf (mkApp m z)
      let some h ← c.proof? p | throwError "第 {j+1} 列缺少 {p}"
      cases := cases.push (w,m,h)
      m := mkLambda `i .default (mkApp (mkConst ``Fin) w) (mkApp m (mkApp2 (mkConst ``Fin.succ) w (mkBVar 0)))
    let u ← withLocalDeclD `i (mkApp (mkConst ``Fin) n) fun i => do
      mkForallFVars #[i] (← whnf (mkApp m i))
    let some rest ← c.proof? u | throwError "前 {k} 列之后缺少整行证据 {u}"
    let mut e := rest
    for (w,fam,h) in cases.reverse do
      e := mkApp4 (mkConst ``Fin.cases [.zero]) w fam h e
    mkLetFVars #[f] e

def proveRow (t : Expr) (xs : Array Flow.Fact) : MetaM Expr := do
  let mut pool ← Flow.localIndex
  for x in xs do pool := pool.add (pool.key x.type) x.proof true
  let mut c : Transfer.Ctx := {pool}
  if let some v := pool.known.find? (pool.key t) then return v
  let w := t.bindingDomain!.appArg!
  let some n ← (Lean.Meta.evalNat w <|> do Lean.Meta.evalNat (← whnf w)).run
    | return ← provePrefix c t
  if n > chase.maxSteps.get (← getOptions) then throwError "行宽 {n} 超过 chase.maxSteps"
  let mut vs := #[]
  let mut read := false
  let mut chased := false
  let mut eqs : Union := {}
  for i in [:n] do
    let p := norm (t.bindingBody!.instantiate1 (← Transfer.indexLit n i))
    if let some h ← column c eqs p then
      vs := vs.push h
      continue
    if !read && p.isAppOf ``Eq then
      c ← readFields c
      read := true
      if let some h ← column c eqs p then
        vs := vs.push h
        continue
    if !chased then
      let (_,s) ← (do
        initializeDB c.pool xs
        activate c
        saturate : Engine Unit).run {cfg := ← config, target := t}
      c ← enrich c s
      eqs := s.uf
      chased := true
      trace[chase] "共享 {n} 列的追图结果，{s.stat.report}"
    let some h ← column c eqs p | throwError "第 {i+1}/{n} 列缺少 {p}"
    vs := vs.push h
  Transfer.casesFn t .zero vs

def finGoal? (t : Expr) : MetaM (Option (Expr × Bool)) := do
  if t.isForall && t.bindingDomain!.isAppOf ``Fin then return some (t,false)
  let some (ty,f,g) := t.eq? | return none
  let ty ← whnf ty
  unless ty.isForall && ty.bindingDomain!.isAppOf ``Fin do return none
  let p ← withLocalDeclD `i ty.bindingDomain! fun i =>
    do mkForallFVars #[i] (← mkEq (mkApp f i) (mkApp g i))
  return some (p,true)

def packValue (p : Transfer.Ctx) (ty x : Expr) : MetaM Expr := do
  if ← isDefEqGuarded (← inferType x) ty then return x
  let st ← whnf ty
  unless st.isAppOfArity ``Subtype 2 do throwError "{x} 不在预期的载体 {ty} 中"
  let pred := st.appArg!
  let need := pred.beta #[x]
  let some h ← p.proof? need | throwError "赋值缺少 {need}"
  return mkApp4 (mkConst ``Subtype.mk st.getAppFn.constLevels!) st.appFn!.appArg! pred x h

private def makeEnv (model? : Option Term) (args : Array Term) (expected? : Option Expr) :
    TermElabM Expr := do
  let mut m? ← model?.mapM fun t => Term.elabTerm t none
  if m?.isNone then
    if let some t := expected? then
      let t ← instantiateMVars t
      if t.isAppOfArity Transfer.envN 2 then m? := some t.appFn!.appArg!
  let mut vals := #[]
  for a in args do
    let x ← if model?.isNone && m?.isSome then
        Term.elabTermEnsuringType a (some (← Transfer.domOf m?.get!))
      else Term.elabTerm a none
    let x ← instantiateMVars x
    if m?.isNone then
      let ty ← instantiateMVars (← inferType x)
      unless ty.isAppOfArity Transfer.domainN 1 do throwErrorAt a "需指定赋值模型"
      m? := some ty.appArg!
    vals := vals.push x
  let some m := m? | throwError "空行需要指定赋值模型"
  let m ← instantiateMVars m
  let c : Transfer.Ctx := {pool := ← if model?.isSome || vals.isEmpty then Flow.localIndex else pure {}}
  if model?.isSome then
    let ty ← Transfer.domOf m
    let plain ← Transfer.probe <| vals.mapM (packValue c ty)
    if let some cells := plain then vals := cells
    else
      -- 只读已给出的图边。构造数据时不打开存在证据，点不会逃出证明作用域。
      let (_,s) ← (do
        initializeDB c.pool #[]
        activate c
        saturate : Engine Unit).run {cfg := ← config, target := mkConst ``True}
      let c ← enrich c s
      vals ← vals.mapM fun x => do packValue c ty x
  let v : Transfer.Values := {width := mkNatLit vals.size, cells := vals}
  v.toEnv m c

syntax:max (name := bareEnv) "envₛ[" term,* "]" : term
syntax:max (name := typedEnv) "envₛ[" term " | " term,* "]" : term
@[term_elab bareEnv, term_elab typedEnv] def envTerm : Term.TermElab := fun stx expected => do
  match stx with
  | `(envₛ[$args:term,*]) => makeEnv none args.getElems expected
  | `(envₛ[$m:term | $args:term,*]) => makeEnv (some m) args.getElems expected
  | _ => throwUnsupportedSyntax

end YesMetaZFC.Tactic.Chase
