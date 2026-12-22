import YesMetaZFC.Tactic.Chase.Slice

/-! # 有证明的等价类与增量事实表

小类并向大类，父边保留等式。合并时只通知被移动的代表元所参与的行。
匹配阶段只看代表元，命中后才按原始前提搬运证据。
-/
namespace YesMetaZFC.Tactic.Chase
open Lean Meta

abbrev Map (α β : Type) [BEq α] [Hashable α] := PersistentHashMap α β

structure Union where
  parent : Map Expr (Expr × Expr) := {}
  size : Map Expr Nat := {}

def Union.root (u : Union) (x : Expr) : Expr := Id.run do
  let mut a := x
  while let some (b,_) := u.parent.find? a do a := b
  return a

def Union.key (u : Union) (t : Expr) : Expr := Id.run do
  if u.parent.isEmpty || !t.isApp then return t
  let mut a := t.getAppArgs
  let mut changed := false
  for i in [:a.size] do
    let x := a[i]!
    let b := u.root x
    if b != x then
      changed := true
      a := a.set! i b
  return if changed then mkAppN t.getAppFn a else t

def Union.path (u : Union) (x : Expr) : MetaM (Expr × Option Expr) := do
  let mut a := x
  let mut p := none
  while let some (b,h) := u.parent.find? a do
    p ← mkEqTrans? p (some h)
    a := b
  return (a,p)

def Union.eq? (u : Union) (x y : Expr) : MetaM (Option Expr) := do
  if x == y then return some (← mkEqRefl x)
  if u.root x != u.root y then return none
  let (_,h) ← u.path x
  let (_,g) ← u.path y
  mkEqTrans? h (← g.mapM mkEqSymm)

/-- 每个参数位置单独搬运；同一个变量在别的位置可能仍须保留。 -/
def Union.move (u : Union) (a b h : Expr) : MetaM Expr := do
  if a == b then return h
  let mut args := a.getAppArgs
  let want := b.getAppArgs
  if args.size != want.size || a.getAppFn != b.getAppFn then throwError "行头不匹配 {a} 与 {b}"
  let mut pr := h
  for i in [:args.size] do
    let x := args[i]!
    let y := want[i]!
    if x == y then continue
    let some eq ← u.eq? x y | throwError "需要 {x} = {y}"
    let motive := mkLambda `x .default (← inferType x)
      (mkAppN a.getAppFn (args.set! i (mkBVar 0)))
    pr ← mkEqNDRec motive pr eq
    args := args.set! i y
  return pr

structure Row where
  t : Expr
  e : Expr
  depth : Nat := 0
  deriving Inhabited

structure Hit where
  key : Expr
  row : Row
  id : Nat
  deriving Inhabited

structure Watch where
  rule : Plan
  pos : Nat
  id : Nat
  deriving Inhabited

inductive Event where
  | identify (k : KeyLaw) (a b : Hit)
  | fact (f : Hit)
  | rule (r : Plan) (id : Nat)
  deriving Inhabited

structure Stats where
  ticks : Nat := 0
  joined : Nat := 0
  facts : Nat := 0
  rules : Nat := 0
  moves : Nat := 0
  merged : Nat := 0
  opened : Nat := 0
  skipped : Nat := 0
  clipped : Nat := 0
  depth : Nat := 0
  deriving Inhabited

structure Config where
  maxSteps : Nat := 2048
  maxPoints : Nat := 64
  maxDepth : Nat := 3
  deriving Inhabited

def config : CoreM Config := do
  let o ← getOptions
  return ⟨chase.maxSteps.get o, chase.maxPoints.get o, chase.maxDepth.get o⟩

/-- 图和任一端点组成联合键。两张单列索引的短桶仍可能随网格宽度增长。 -/
abbrev Points := Map (Expr × Expr × Bool) (Flow.Bucket Hit)

structure DB where
  track : ExprSet := {}
  points : Points := {}
  images : Map (Expr × Expr) Row := {}
  cfg : Config := {}
  stat : Stats := {}
  uf : Union := {}
  known : Map Expr Hit := {}
  keyAt : NameMap KeyLaw := {}
  keyed : Map Expr Hit := {}
  source : Flow.Pool := {}
  indexed : Bool := false
  rows : Flow.Table Hit := {}
  watch : Flow.Table Watch := {}
  exactWatch : Map Expr (Flow.Bucket Watch) := {}
  touch : Map Expr (List Expr) := {}
  patterns : Map Expr (List (Nat × Plan)) := {}
  retired : Map Nat Bool := {}
  clock : Nat := 0
  setup : Bool := true
  terminal : Bool := false
  initial : Array Plan := #[]
  todo : List Event := []
  focus : Focus := {}
  urgent : List Row := []
  derived : ExprSet := {}
  delayed : List Row := []
  wait : List Row := []
  ready : List Row := []
  later : Array Plan := #[]
  result : Option Expr := none
  target : Expr := default
  motive : Option Expr := none
  missing : Option Expr := none
  progress : Nat := 0
  arrows : Array Row := #[]
  owners : Array Row := #[]
  deriving Inhabited

abbrev Engine := StateRefT DB MetaM

def exhausted : Engine Bool := do
  let s ← get
  return s.result.isSome || s.stat.ticks >= s.cfg.maxSteps

def tick : Engine Bool := do
  if ← exhausted then return false
  modify fun s => {s with stat := {s.stat with ticks := s.stat.ticks + 1}}
  return true

private def references (t : Expr) (f : Expr → α → α) (a : α) : α := Id.run do
  let mut a := a
  for x in t.getAppArgs do
    if !x.hasLooseBVars then a := f x a
  return a

def DB.insert (s : DB) (key : Expr) (r : Row) : DB := Id.run do
  if s.known.contains key then return s
  let h : Hit := ⟨key,r,s.clock⟩
  let touch := references key (fun x m => m.alter x fun l => some (key::l.getD [])) s.touch
  let mut events := if s.setup then s.todo else .fact h :: s.todo
  let mut keyed := s.keyed
  if let some law := s.keyAt.find? (nm key) then
    let a := key.getAppArgs
    if law.cols.all (· < a.size) then
      let k := mkAppN key.getAppFn (law.cols.map fun i => a[i]!)
      if let some old := keyed.find? k then
        if (s.known.find? old.key).any (·.id == old.id) then
          events := .identify law old h :: events
        else keyed := keyed.insert k h
      else keyed := keyed.insert k h
  let mut pts := s.points
  if isEdge key then
    let j := key.appArg!
    let x := key.appFn!.appFn!.appArg!
    let y := key.appFn!.appArg!
    pts := pts.alter (j,x,false) fun b => some ((b.getD {}).put h)
    pts := pts.alter (j,y,true) fun b => some ((b.getD {}).put h)
  return {s with
    points := pts, rows := s.rows.add key h, touch, keyed, clock := s.clock+1,
    known := s.known.insert key h, todo := events,
    stat := {s.stat with facts := s.stat.facts+1}}

def DB.best (s : DB) (a : Expr) : Flow.Bucket Hit := Id.run do
  if isEdge a && !a.appArg!.hasLooseBVars then
    let x := a.appFn!.appFn!.appArg!
    let y := a.appFn!.appArg!
    if !x.hasLooseBVars then return s.points.findD (a.appArg!,x,false) {}
    if !y.hasLooseBVars then return s.points.findD (a.appArg!,y,true) {}
  return s.rows.best a

def DB.listen (s : DB) (r : Plan) : DB := Id.run do
  if s.setup then return {s with initial := s.initial.push r}
  let mut w := s.watch
  let mut fixed := s.exactWatch
  let mut touch := s.patterns
  for t in r.needs, i in [:r.needs.size] do
    let p := s.uf.key t
    if p.hasLooseBVars then w := w.add p ⟨r,i,s.clock⟩ true
    else fixed := fixed.alter p fun m => some ((m.getD {}).put ⟨r,i,s.clock⟩)
    touch := references p (fun x m => m.alter x fun l => some ((s.clock,r)::l.getD [])) touch
  return {s with
    watch := w, exactWatch := fixed, patterns := touch, clock := s.clock+1,
    todo := .rule r s.clock :: s.todo, stat := {s.stat with rules := s.stat.rules+1}}

def listen (rs : Array Plan) : Engine Unit := do
  modify fun s => rs.foldl (init := s) DB.listen

/-- 一个双向读法刚用右端的同一组见证构造了左端，立刻拆回去不会增加信息。
仅在没有旧行、没有另一条来源且不会生成等词或新规则时静态消去这一反向触发。 -/
private def symbol (t : Expr) : Option (Expr × Expr) := do
  guard (isEdge t || t.isAppOfArity member 3)
  guard (!t.appArg!.hasLooseBVars)
  return (t.getAppFn,t.appArg!)

private partial def products (t : Expr) : Option (List Expr) := do
  let t := normAtom t
  if t.isAppOfArity ``Exists 2 && t.appArg!.isLambda then
    products t.appArg!.bindingBody!
  else if t.isAppOfArity ``And 2 then
    return (← products t.appFn!.appArg!) ++ (← products t.appArg!)
  else
    guard ((symbol t).isSome || t.isAppOf (base ++ `KPair_d))
    return [t]

private def initialPlans (s : DB) : Array Plan := Id.run do
  let rs := s.initial
  if !s.uf.parent.isEmpty || !s.todo.isEmpty || !s.wait.isEmpty || !s.urgent.isEmpty ||
      !s.ready.isEmpty || !s.delayed.isEmpty then return rs
  if !rs.any (·.query) then return rs
  if !rs.any (·.dst.isAppOf ``Exists) then return restrictPlans rs
  let mut sources : Std.HashMap (Expr × Expr) (Option (Name × Bool)) := {}
  for r in rs do
    if r.query then continue
    let some ts := products r.dst | return rs
    for t in ts do
      let some k := symbol t | continue
      let origin := if r.dst == t then r.pair? else none
      sources := sources.alter k fun v =>
        some (if v.isNone || v == some origin then origin else none)
  let mut live := #[]
  for r in rs do
    if !r.query then
      let mut dead := false
      for t in r.needs do
        let some k := symbol t | continue
        if (s.best t).len != 0 then continue
        if !sources.contains k then dead := true
        if let some (id,side) := r.pair? then
          if r.needs.size == 1 && sources[k]? == some (some (id,!side)) then dead := true
      if dead then continue
    live := live.push r
  return restrictPlans live

/-- 所有初始事实先批量建表，规则每条首查一次。以后只看新来的行。 -/
def launch : Engine Unit := do
  let s ← get
  if !s.setup then return
  let rs := initialPlans s
  let terminal := rs.any (·.query)
  -- 只由自反等式引出的规则通常是对角恒等箭头。先处理有外部证据的规则。
  let (later,now) := rs.partition fun r =>
    !r.query && !r.needs.isEmpty && r.needs.all (·.isAppOf ``Eq)
  let mut derived : ExprSet := {}
  for r in now do
    if !r.query && isEdge r.dst && !r.dst.appArg!.hasLooseBVars then
      derived := derived.insert r.dst.appArg!
  modify fun s => {s with initial := #[], setup := false, terminal, later, derived}
  listen now

def DB.valid (s : DB) (h : Hit) : Bool :=
  (s.known.find? h.key).any (fun g => g.id == h.id)

def DB.point? (s : DB) (k : Expr × Expr × Bool) : Option Expr := do
  let b ← s.points.find? k
  let h ← b.rev.find? s.valid
  return if k.2.2 then h.key.appFn!.appFn!.appArg! else h.key.appFn!.appArg!

/-- 仅沿被替换者的出现位置重排。旧索引惰性失效，旧证据留到实际使用时再搬运。 -/
private def DB.link (s : DB) (x y e : Expr) : DB := Id.run do
  let sizes := s.uf.size
  let total := sizes.findD x 1 + sizes.findD y 1
  let u := {s.uf with parent := s.uf.parent.insert x (y,e), size := sizes.insert y total}
  let mut d := {s with
    uf := u, touch := s.touch.erase x, patterns := s.patterns.erase x,
    stat := {s.stat with merged := s.stat.merged+1}}
  for key in s.touch.findD x [] do
    let some h := d.known.find? key | continue
    d := {d with known := d.known.erase key, stat := {d.stat with moves := d.stat.moves+1}}
    d := d.insert (u.key key) h.row
  for (id,r) in s.patterns.findD x [] do
    if d.retired.contains id then continue
    d := {d with retired := d.retired.insert id true}
    d := d.listen r
  return d

def merge (x y h : Expr) : Engine Unit := do
  let u := (← get).uf
  if u.root x == u.root y then return
  let (a,p) ← u.path x
  let (b,q) ← u.path y
  let h ← match p with
    | none => pure h
    | some v => mkEqTrans (← mkEqSymm v) h
  let h ← match q with
    | none => pure h
    | some v => mkEqTrans h v
  trace[chase.detail] "识别 {x} = {y}"
  if u.size.findD a 1 < u.size.findD b 1 then
    modify (·.link a b h)
  else
    let g ← mkEqSymm h
    modify (·.link b a g)
  let s ← get
  unless s.terminal do return
  if let some (_,v,w) := s.target.eq? then
    if let some e ← s.uf.eq? v w then modify fun z => {z with result := some e}

end YesMetaZFC.Tactic.Chase
