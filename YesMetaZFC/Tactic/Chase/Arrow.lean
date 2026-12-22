import YesMetaZFC.Tactic.Chase.Store
import YesMetaZFC.Tactic.Transfer.Base

/-! # 从图的真实结构读取追踪规则

函数只给出单值性。只有各自的全域、单射或满射证据才提供相应的规则。
任意图仍可作为普通边使用。语义传输字段在此阶段保持不透明。
-/
namespace YesMetaZFC.Tactic.Chase
open Lean Meta

def arrow (t : Expr) : Bool :=
  let n := nm t
  n == funN || n == injN || n == bijN || n == ontoN || n == relN ||
    n == structN ++ `IsSetInjective

def readRule (e : Expr) : Engine Unit := do
  listen (← plan (← whnf (← inferType e)) e)

private def projRule (t h : Expr) (src : Bool) : Plan := Id.run do
  let a := t.getAppArgs
  let us := t.getAppFn.constLevels!
  let p := normAtom (mkApp6 (mkConst pair us) a[0]! a[1]! a[2]! (mkBVar 1) (mkBVar 0) a[3]!)
  let u := if src then 1 else 0
  let q := mkApp3 (mkConst member us) a[0]! (mkBVar u) a[5-u]!
  let nm := if src then `input_mem_of_pairMember else `output_mem_of_pairMember
  let e := mkAppN (mkConst (funN ++ nm) us) (a ++ #[mkBVar 2,mkBVar 1,h,mkBVar 0])
  return ⟨2,#[p],q,e,false,#[],none,false⟩

/-- 复合关系的第一个条件要求每个成员确实是有序对。只在要读坐标时打开关系性。 -/
def pairQuery (t : Expr) : Bool := Id.run do
  let mut q := t
  for _ in [:2] do
    unless q.isAppOf ``Exists && q.appArg!.isLambda do return false
    q := q.appArg!.bindingBody!
  return q.isAppOf (base ++ `KPair_d) ||
    q.isAppOf (base ++ `Definitional.Project.OrderedPairConvention.Interpretation.Codes)

private def readSingle (f : Expr) : Engine Unit := do
  if pairQuery (← get).target then readRule (mkProj ``And 0 f)
  readRule (mkProj ``And 1 f)

/-- 同一图可能同时作为函数、单射和初等映射出现。域与陪域按完整签名区分，
单值性与单射性按解释和图对象分别登记。 -/
private def readArrow (t h : Expr) (depth : Nat) (put : Expr → Expr → Engine Unit) : Engine Unit := do
  let n := nm t
  if n == relN then return ← readSingle h
  if n == ontoN || n == structN ++ `IsSetInjective then return ← readRule h
  let us := t.getAppFn.constLevels!
  let args := t.getAppArgs
  let graph := args.extract 0 4
  if n == bijN || n == injN then
    let left := if n == bijN then injN else funN
    let right := if n == bijN then mkAppN (mkConst ontoN us) args
      else mkAppN (mkConst (structN ++ `IsSetInjective) us) graph
    put right (mkProj ``And 1 h)
    return ← put (mkAppN (mkConst left us) args) (mkProj ``And 0 h)
  modify fun s => {s with arrows := s.arrows.push ⟨t,h,depth⟩}
  listen #[projRule t h true, projRule t h false]
  put (mkAppN (mkConst relN us) graph) (mkProj ``And 0 h)
  readRule (mkProj ``And 1 (mkProj ``And 1 h))

/-- 若某图的点边可由别的图拼出，暂缓由它的全定义性另取值。
被暂缓的规则仍保留在队列中。 -/
private def image? (u : Expr) : Option Expr := do
  guard (u.appArg!.isLambda)
  let t := norm u.appArg!.bindingBody!
  guard (t.isAppOfArity ``And 2 && t.appFn!.appArg!.isAppOf member)
  let r := normAtom t.appArg!
  guard (isEdge r && r.appFn!.appArg! == mkBVar 0)
  return r.appArg!

def fn0 := inner ++ `Fn0_d

/-- 内部函数图在 KP 下可直接读成库中的集合函数。在更弱环境中使用原有的
有界全称式和域、值界，不能从普通函数推出单射性。 -/
def readFn0 (t h : Expr) : Engine Unit := do
  let a := t.getAppArgs
  let us := t.getAppFn.constLevels!
  let bound := fn0 ++ `bound_l
  if !(← getEnv).contains bound then return
  let ty := mkApp (mkConst (structN ++ `Domain) us) a[0]!
  let pr ← withLocalDeclD `x ty fun x => withLocalDeclD `y ty fun y =>
    mkLambdaFVars #[x,y] (mkAppN (mkConst bound us) (a ++ #[x,y,h]))
  readRule pr
  readRule (mkProj ``And 0 (mkProj ``And 1 h))
  readRule (mkProj ``And 1 (mkProj ``And 1 h))

/-- 同域函数可比较共同值。对任意配对解释，还可用关系外延逐点比较双向图边。
以定义域和配对解释建表，避免逐对尝试所有陪域。 -/
def DB.extFor? (s : DB) (p : Flow.Pool) (t : Expr) : MetaM (Option Expr) := do
  let some (_,f,g) := t.eq? | return none
  let ext := fn0 ++ `ext_l
  let env ← getEnv
  let mut funs : Std.HashMap (Expr × Expr) (Expr × Expr) := {}
  let mut rels : Std.HashMap (Expr × Expr) (Expr × Expr) := {}
  -- 任意关系的外延也只需关系性和外延公理，没有全定义性要求。
  for (_,h) in s.known.toList do
    let t := h.row.t
    unless t.isAppOfArity (structN ++ `IsSetRelation) 4 do continue
    let a := t.getAppArgs
    unless a[3]! == f || a[3]! == g do continue
    let he := mkApp (mkConst (base ++ `Extensional) t.getAppFn.constLevels!) a[0]!
    if let some e := p.known.find? he then rels := rels.insert (a[3]!,a[2]!) (e,h.row.e)
  for a in s.arrows do
    let args := a.t.getAppArgs
    let u := args[3]!
    unless u == f || u == g do continue
    let i := args[2]!
    let k? := if i.isAppOf (inner ++ `kp_pair_l) then some i.appArg! else none
    let he := mkApp (mkConst (base ++ `Extensional) a.t.getAppFn.constLevels!) args[0]!
    if let some e := (p.known.find? he).orElse (fun _ => k?.map (mkProj ``And 0)) then
      rels := rels.insert (u,i) (e,mkProj ``And 0 (mkProj ``And 0 a.e))
    if let some k := k? then
      if env.contains ext then
        let fn ← mkAppM (inner ++ `fn0_of_function_l) #[k,a.e]
        funs := funs.insert (u,args[4]!) (mkProj ``And 0 k,fn)
  if env.contains ext then
    for fact in p.rows do
      if !fact.type.isAppOfArity fn0 4 then continue
      let a := fact.type.getAppArgs
      if a[3]! != f && a[3]! != g then continue
      let he := mkApp (mkConst (base ++ `Extensional) fact.type.getAppFn.constLevels!) a[0]!
      if let some e := p.known.find? he then
        funs := funs.insert (a[3]!,a[1]!) (e,fact.proof)
    for ((x,A),he,hf) in funs do
      if x == f then
        if let some (_,hg) := funs[(g,A)]? then return some (← mkAppM ext #[he,hf,hg])
  for ((x,i),he,hf) in rels do
    if x == f then
      if let some (_,hg) := rels[(g,i)]? then
        return some (← mkAppM (structN ++ `IsSetRelation.eq_of_pairMember_iff) #[he,hf,hg])
  return none

/-- 显式结构参数给出规则，普通局部结构仅在有登记时读取其函数字段。 -/
partial def give (raw proof : Expr) (depth := 0) (useRules := true) (expandRecord := false) : Engine Unit := do
  let t := normAtom raw
  if t.hasExprMVar || t.hasLooseBVars then return
  let key := (← get).uf.key t
  if (← get).known.contains key then return
  if let some (_,a,b) := t.eq? then
    if a != b then merge a b proof
    return
  trace[chase.detail] "证据 {t}"
  modify fun s => s.insert key ⟨t,proof,depth⟩
  if arrow t then return ← readArrow t proof depth fun a e => give a e depth
  if t.isAppOfArity fn0 4 then
    let a := t.getAppArgs
    let k := mkApp2 (mkConst Transfer.modelsN t.getAppFn.constLevels!) a[0]! (mkConst (base ++ `KP))
    let toFn := inner ++ `fn0_function_l
    if let some hk := (← get).source.known.find? k then
      if (← getEnv).contains toFn then
        let e ← mkAppM toFn #[hk,proof]
        return ← give (← inferType e) e depth
    return ← readFn0 t proof
  let env ← getEnv
  if (catalog.getState env).slot.contains (nm t) then
    modify fun s => {s with owners := s.owners.push ⟨t,proof,depth⟩}
  let tagged := (projectTag.getState env).contains (nm t)
  let expandRecord := expandRecord || (openTag.getState env).contains (nm t)
  if expandRecord || tagged then
    if let some (_,fields) := Flow.record? env t then
      for ty in fields, i in [:fields.size] do
        if expandRecord || arrow ty || (projectTag.getState env).contains (nm ty) then
          give ty (mkProj (nm t) i proof) depth true
      return
  let mut u := relationView env t
  if tagged || (openTag.getState env).contains (nm t) then
    if let some b ← unfoldDefinition? t then u := norm b
  if u.isAppOfArity ``And 2 then
    for ty in u.getAppArgs, i in [:2] do
      if !tagged || arrow ty || (projectTag.getState env).contains (nm ty) then
        give ty (mkProj ``And i proof) depth useRules
    return
  if u.isAppOfArity ``Exists 2 then
    let graph := image? u
    if let some j := graph then
      let s ← get
      if s.track.contains j then
        let edge := normAtom (norm u.appArg!.bindingBody!).appArg!
        let x := edge.appFn!.appFn!.appArg!
        unless x.hasLooseBVars do
          modify fun d => {d with images := d.images.insert (s.uf.root j,s.uf.root x) ⟨u,proof,depth⟩}
    if graph.isNone && (← get).focus.prefer u then
      modify fun s => {s with ready := ⟨u,proof,depth⟩ :: s.ready}
    else if graph.any (← get).derived.contains then
      modify fun s => {s with delayed := ⟨u,proof,depth⟩ :: s.delayed}
    else if (← get).focus.prefer u && (← get).ready.isEmpty then
      modify fun s => {s with urgent := ⟨u,proof,depth⟩ :: s.urgent}
    else modify fun s => {s with wait := ⟨u,proof,depth⟩ :: s.wait}
  else if useRules && (u.isForall || u.isAppOf ``Iff) then
    listen (← plan u proof)

/-- 登记只确定所有者。前置理论和模型证据用现有传输索引恢复；
遇到尚未指定的点就保留其后所有量词，交给连接引擎。 -/
def specialize (c : Transfer.Ctx) (f : Row) (record : Entry) : MetaM (Option Expr) :=
  Transfer.probe do
    let a ← Transfer.App.named record.decl
    let x := a.xs[record.pos]!
    Transfer.unify (← inferType x) f.t
    x.mvarId!.assign f.e
    let as := a.xs.extract 0 (record.pos+1)
    c.fill {a with xs := as}
    let mut e ← instantiateMVars (mkAppN a.fn as)
    if e.hasExprMVar then failure
    for v in a.xs.extract as.size a.xs.size do
      let t ← instantiateMVars (← inferType v)
      if t.hasExprMVar || !(← isProp t) then break
      let some h ← c.proof? t | break
      v.mvarId!.assign h
      e := mkApp e h
    return ← instantiateMVars e

def activate (c : Transfer.Ctx) (only : ExprSet := {}) : Engine Unit := do
  let book := catalog.getState (← getEnv)
  for row in (← get).owners do
    let some j := book.graph? row.t | continue
    if !only.isEmpty && !only.contains j then continue
    for rule in book.point.getD (nm row.t) #[] do
      if let some e ← specialize c row rule then
        trace[chase.detail] "使用映射事实 {rule.decl}"
        give (← inferType e) e row.depth

end YesMetaZFC.Tactic.Chase
