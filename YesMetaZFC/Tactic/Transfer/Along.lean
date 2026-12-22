import YesMetaZFC.Tactic.Chase.Row
import YesMetaZFC.Tactic.Transfer.Syntax

/-! # 由图对象确定语义传输路径

按复合的通常次序书写 [g,f]，先沿 f，再沿 g。图只用于检索。方向、公式所属
层次、载体和每个参数的实际对应，由 transferₛ 原有的传输定理逐项验证。
-/
namespace YesMetaZFC.Tactic.Chase
open Lean Meta
namespace Along
open Transfer

structure Paths where
  c : Transfer.Ctx
  routes : Transfer.Routes
  graph : Array Expr
  db : DB

private def paths (c : Transfer.Ctx) (s : DB) (graphs : Array Expr) : MetaM Paths := do
  let book := catalog.getState (← getEnv)
  let mut atGraph : Map Expr (Array Row) := {}
  for f in s.owners do
    let some j := book.graph? f.t | continue
    atGraph := atGraph.alter (s.uf.root j) (fun v => some ((v.getD #[]).push f))
  let mut routes := #[]
  for j in graphs do
    let mut here := #[]
    let rows := atGraph.findD (s.uf.root j) #[]
    for r in rows do
      here := here ++ (← Transfer.schemes c ⟨r.e,r.t⟩)
    if here.isEmpty then throwError "图 {j} 缺少可用的传输证据"
    routes := routes.push here
  return ⟨← enrich c s, routes, graphs, s⟩

/-- 每延长一次路径便确定新的一行。多个方向共享已检验的前缀，
缺失中间点时立即停在这一段，不等整条路径枚举完。 -/
private def extend (p : Paths) (a b : Reading) (both : Bool) (state : Array Link × Values)
    (r : Transfer.Scheme) (rev last : Bool) : MetaM (Array Link × Values) := do
  let (prev,v) := state
  let ls ← extendLink a b both prev r rev last
  if prev.isEmpty && isSat a.proposition then unify ls.back!.src.env a.sat.env
  if last then
    if isSat b.proposition then unify ls.back!.dst.env b.sat.env
    return (ls,v)
  let i := prev.size
  let l := ls.back!
  let j := p.graph[i]!
  let m ← inst l.dst.model
  let ty ← domOf m
  let jt ← inferType j
  let mut cells := #[]
  for col in [:(← v.length)] do
    let mut x ← v.atIndex col
    if v.row?.isSome then x ← whnf x
    if !(← isDefEqGuarded jt (← inferType x)) then x ← whnf (← mkAppM ``Subtype.val #[x])
    let key := (p.db.uf.root j,p.db.uf.root (p.c.key x),l.rev)
    let some y := p.db.point? key | throwError "第 {i+1} 段第 {col+1} 列在 {j} 上缺少 {x} 的对应点"
    cells := cells.push (← packValue p.c ty y)
  let v' : Values := {width := v.width, cells}
  unify l.dst.env (← v'.toEnv m p.c)
  return (ls,v')

/-- 原始满足式的读法是自身。端点保留原赋值，包括其自由变量分量。
只有中间段才需要按实际图边构造新行。 -/
private def endpoint (p : Paths) (n : Name) (t : Expr) : MetaM Reading := do
  let some s := sat? t | return ← Transfer.read p.c n t
  let app ← Transfer.App.read (mkApp (mkConst ``Iff.rfl) t)
  return ⟨app,s,{width := s.width, row? := some (mkProj envN 0 s.env)},t⟩

private def named (p : Paths) (g : Transfer.Goal) (n : Name) : MetaM Expr := do
  let a ← endpoint p n g.left
  let b ← endpoint p n g.right
  unify a.values.width b.values.width
  unify a.sat.code b.sat.code
  walk p.routes (#[],a.values) (extend p a b g.iff) fun (ls,_) => Transfer.prove p.c g a b ls

def push (p : Paths) (g : Transfer.Goal) : MetaM Expr := do
  let l := Transfer.isSat g.left
  let r := Transfer.isSat g.right
  if l && r then
    if p.graph.size > 1 && (sat? g.left).isSome && (sat? g.right).isSome then
      return ← named p g .anonymous
    return ← syntaxPath p.c g p.routes
  let mut names ← if l || r then mixedNames p.c g else readingNames p.c g.left
  if nameOf g.left != nameOf g.right then
    for n in ← readingNames p.c g.right do
      unless names.contains n do names := names.push n
  if names.isEmpty then throwError "没有可用的具名读法 {g.left}"
  let mut first := none
  for n in names do
    let save ← saveState
    try
      let e ← instantiateMVars (← if (l || r) && p.graph.size == 1 then mixedPath p.c g p.routes n else named p g n)
      if e.hasMVar || e.hasSorry then throwError "存在尚未指定的语义参数"
      return e
    catch ex =>
      save.restore
      if ex.isRuntime || ex.isInterrupt then throw ex
      if first.isNone then first := some ex.toMessageData
  throwError "沿图传输失败。{first.getD m!"无匹配读法"}"

/-- 合成图的点边给出实际中间点。只沿指定路径、从已知端点开始消去，
两个方向都无法对齐的列留给传输器诊断。 -/
private def joint? (env : Environment) (u : Expr) : Option (Array Expr × Expr × Expr) := do
  let mut v := u
  let mut gs := #[]
  let mut x := u
  repeat
    guard (v.isAppOfArity ``Exists 2 && v.appArg!.isLambda)
    let p := norm v.appArg!.bindingBody!
    guard (p.isAppOfArity ``And 2)
    let a := normAtom p.appFn!.appArg!
    guard (isEdge a && !a.appArg!.hasLooseBVars && a.appFn!.appArg! == mkBVar 0)
    if gs.isEmpty then x := a.appFn!.appFn!.appArg!
    else guard (a.appFn!.appFn!.appArg! == mkBVar 1)
    gs := gs.push a.appArg!
    v := relationView env (normAtom p.appArg!)
    if isEdge v then
      guard (v.appFn!.appFn!.appArg! == mkBVar 0 && !v.appFn!.appArg!.hasLooseBVars)
      return (gs.push v.appArg!,x,v.appFn!.appArg!)
  none

private def seeds (c : Transfer.Ctx) (limit : Nat) (t : Expr) : MetaM (List Expr) := do
  let t := c.key t
  let some a := sat? t | return t.getAppArgs.toList
  let some n ← getNatValue? a.width | return []
  if n > limit then throwError "传输行宽 {n} 超过 chase.maxSteps"
  let v : Values := {width := a.width, row? := some (mkProj envN 0 a.env)}
  let mut out := []
  for i in [:n] do
    let x ← whnf (← v.atIndex i)
    out := c.key x :: out
  return out.reverse

private def needed (env : Environment) (args : List Expr) (s : DB) (gs : Array Expr) : List Row := Id.run do
  let mut pairs : Std.HashSet (Expr × Expr) := {}
  for i in [:gs.size-1] do
    let a := s.uf.root gs[i]!
    let b := s.uf.root gs[i+1]!
    pairs := (pairs.insert (a,b)).insert (b,a)
  let mut active : ExprSet := {}
  for x in args do active := active.insert (s.uf.root x)
  let mut seen : Std.HashSet (Expr × Expr × Expr × Expr) := {}
  let mut out := []
  for h in s.wait ++ s.ready ++ s.urgent do
    let some (path,x,y) := joint? env h.t | continue
    let a := s.uf.root path[0]!
    let b := s.uf.root path.back!
    if !(List.range (path.size-1)).all (fun i => pairs.contains
        (s.uf.root path[i]!,s.uf.root path[i+1]!)) then continue
    let x := s.uf.root x
    let y := s.uf.root y
    if !(active.contains x || active.contains y) then continue
    if seen.contains (a,b,x,y) then continue
    seen := seen.insert (a,b,x,y)
    out := h::out
  return out

private partial def openChain (w : Row) (k : Engine (Option Expr)) : Engine (Option Expr) :=
  withWitness w fun y hy => do
    let body := norm (w.t.appArg!.beta #[y])
    let rest := relationView (← getEnv) body.appArg!
    if body.isAppOfArity ``And 2 && rest.isAppOf ``Exists then
      return ← openChain ⟨rest,mkProj ``And 1 hy,w.depth⟩ k
    k

/-- 没有现成的复合规格时，从左右两端分别跟踪传输所需的列。
沿已经登记的全定义性取像，只读已有的反向边，绝不凭单射性取原像。
新生成的末端仍须经交换律和单值性核对。 -/
private partial def follow (todo : List (Expr × List Expr)) (finish : Engine (Option Expr)) :
    Engine (Option Expr) := do
  let mut work := todo
  while let (x,path)::tail := work do
    work := tail
    let j::rest := path | continue
    let s ← get
    let g := s.uf.root j
    let u := s.uf.root x
    if let some y := (s.point? (g,u,false)).orElse (fun _ => s.point? (g,u,true)) then
      work := (y,rest)::tail
      continue
    let some w := s.images.find? (g,u) | continue
    if w.depth > s.cfg.maxDepth || s.stat.opened >= s.cfg.maxPoints then continue
    return ← withWitness w fun y _ => do
      saturate
      follow ((y,rest)::tail) finish
  finish

private def usePoints (c : Transfer.Ctx) (goal : Transfer.Goal) (gs : Array Expr)
    (xs ys : List Expr) (ws : List Row) : Engine (Option Expr) := do
  match ws with
  | [] =>
    saturate
    let forward := gs.toList
    let back := forward.reverse
    let ls := xs.map fun x => (x,forward)
    let rs := ys.map fun x => (x,back)
    follow (ls ++ rs) do
      let state ← get
      trace[chase] "恢复中间赋值，{state.stat.report}"
      return some (← push (← paths c state gs) goal)
  | w::ws => openChain w (usePoints c goal gs xs ys ws)

private def bridge (c : Transfer.Ctx) (goal : Transfer.Goal) (gs : Array Expr) (s : DB) :
    MetaM Expr := do
  let saved ← saveState
  try
    return ← push (← paths c s gs) goal
  catch e =>
    if e.isRuntime || e.isInterrupt then throw e
    saved.restore
    if gs.size < 2 then throw e
    let xs ← seeds c s.cfg.maxSteps goal.left
    let ys ← seeds c s.cfg.maxSteps goal.right
    let ws := needed (← getEnv) (xs ++ ys) s gs
    if ws.isEmpty && s.images.isEmpty then throw e
    let (some proof,_) ← (usePoints c goal gs xs ys ws).run s
      | throwError "恢复中间赋值所需见证超出追图预算"
    return proof

/-- 显式路径和按图名给出的路径共用传输器的读法、定理登记与终点检查。 -/
def transfer (c : Transfer.Ctx) (goal : Transfer.Goal) (t : Expr)
    (gs : Array Expr) (hs : Array Flow.Fact) : MetaM Expr := do
  if gs.isEmpty then throwError "传输路径不能为空"
  let active : ExprSet := gs.foldl (init := {}) (fun r g => r.insert g)
  let init : DB := {target := t, cfg := ← config, track := if gs.size > 1 then active else {}}
  let (_,s) ← (do
    initializeDB c.pool hs
    saturate
    activate c active
    saturate : Engine Unit).run init
  trace[chase] "语义路径 {gs.size} 段，{s.stat.report}"
  bridge c goal gs s

end Along
end YesMetaZFC.Tactic.Chase
