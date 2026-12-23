import YesMetaZFC.Tactic.Flow.Index
import YesMetaZFC.Tactic.ObtainDep
import Lean.Elab.Tactic.ElabTerm
import Lean.Elab.App
import Lean.Util.CollectLooseBVars

/-!
# 由证据正向实例化定理

`haveₛ g := f .. a b` 把 a、b 对齐到最后两个显式参数，前缀只靠统一恢复。
`haveₛ⟨x, h⟩ := e` 按存在和合取的依赖顺序拆解证明，右端也可使用 `..` 与 `via`。
`haveₛ g := f via [a]` 以 a 为必用证据，用局部事实补足其余前提。
两种形式都能在证明项中写成 `fillₛ f …`，结果就是原来的定理应用。
`haveₛ?`、`fillₛ?` 从原调用推荐简写。`trace.forward` 显示匹配及分支次数。
确定性的后缀恢复和图约束不占用 `forward.maxSteps` 的分支预算。
-/

namespace YesMetaZFC.Tactic.Forward
open Lean Meta Elab Term

initialize registerTraceClass `forward

private def resolve (s : Syntax) : TermElabM Expr := withRef s do
  if s.isIdent then
    if let some f ← Term.resolveId? s (withInfo := true) then return f
  Term.elabTerm s none

private def arity (t : Expr) : Nat := Id.run do
  let mut n := 0
  let mut u := t
  while u.isForall do
    if u.binderInfo.isExplicit then n := n + 1
    u := u.bindingBody!
  return n

/-- 后缀按位给出时不读取局部上下文。保留 Lean 对实例、强制转换和期望类型的处理。 -/
private def suffixApp (fn : Syntax) (args : Array Term) (expected : Option Expr) :
    TermElabM Expr := do
  let f ← resolve fn
  let t := (← instantiateMVars (← inferType f)).consumeMData
  let n := arity t
  if n < args.size then throwErrorAt fn "这里只有 {n} 个显式参数，却给出了 {args.size} 项"
  let gap := n - args.size
  trace[forward] "由末尾 {args.size} 项补齐 {gap} 个显式参数"
  let hole ← `(_)
  let xs := Array.replicate gap (Arg.stx hole) ++ args.map fun s => Arg.stx s.raw
  return (← Term.elabAppArgs f #[] xs expected false false).headBeta

syntax:max (name := fillTail) "fillₛ " term:max " .. " (colGt term:max)+ : term

register_option forward.maxSteps : Nat := {
  defValue := 256
  descr := "正向实例化中分支尝试的总上限。强制匹配不消耗分支预算。"
}

private structure Slot where
  x : Expr
  t : Expr
  proof : Bool
  name : Name
  deriving Inhabited

private structure Frame where
  pool : Flow.Pool
  app : Expr
  result : Expr
  inst : Array Expr
  cap : Nat
  full : Bool
  deferColumns : Bool := false
  interleave : Bool := false

private structure Found where
  term : Expr
  type : Expr
  state : Meta.SavedState

private structure Progress where
  steps : Nat := 0
  branches : Nat := 0
  answer : Option Found := none
  reason : MessageData := .nil

private abbrev Search := StateRefT Progress MetaM

private def visit (frame : Frame) (branch := false) : Search Unit := do
  if branch && (← get).branches >= frame.cap then
    throwError "已检查 {frame.cap} 个分支，尚未确认唯一性。请补充 via 的证据，或按顺序写出后缀"
  modify fun s => {s with steps := s.steps + 1, branches := s.branches + branch.toNat}

private def miss (why : MessageData) : Search Unit := do
  if let .nil := (← get).reason then
    modify fun s => { s with reason := why }

private def bindFact (s : Slot) (a : Flow.Fact) : MetaM Bool := do
  unless ← isDefEq s.t a.type do return false
  isDefEq s.x a.proof

/-- 将仅转交参数的定义读回原谓词。不在这里展开任意数学定义。 -/
private def atom (env : Environment) (t : Expr) : MetaM Expr := do
  let mut t := Flow.front (← instantiateMVars t)
  while t.getAppFn.isFVar do
    let some v := (← t.getAppFn.fvarId!.getDecl).value? | return t
    t := Flow.front (mkAppN v t.getAppArgs)
  let .const n _ := t.getAppFn | return t
  let some (.defnInfo d) := env.find? n | return t
  let body := d.value.getLambdaBody
  unless (body.getAppFn.isBVar || body.getAppFn.isConst) && body.getAppArgs.all (·.isBVar) do return t
  if let some e ← unfoldDefinition? t then return Flow.front e
  return t

/-- 已经确定的两个坐标若是不同的局部对象，或不同的字面量，就不再试整条边。
证明和局部别名仍按定义相等判断。 -/
private def compatible (t u : Expr) : MetaM Bool := do
  if t.getAppFn.isMVar || u.getAppFn.isMVar then return true
  if t.toHeadIndex != u.toHeadIndex then return false
  if t.getAppNumArgs != u.getAppNumArgs then return true
  let mut a := t
  let mut b := u
  while a.isApp && b.isApp do
    let x := a.appArg!
    let y := b.appArg!
    if x != y && ((x.isFVar && y.isFVar) || (x.isLit && y.isLit)) then
      unless ← isDefEq x y do return false
    a := a.appFn!
    b := b.appFn!
  return true

private def complete (q : Frame) : Search Unit := do
  for x in q.inst do
    if ← x.mvarId!.isAssigned then continue
    let t ← instantiateMVars (← inferType x)
    let .some v ← trySynthInstance t | return ← miss m!"尚缺实例 {t}"
    unless ← isDefEq x v do return ← miss m!"实例与 {t} 不相容"
  let e ← instantiateMVars q.app
  let t ← instantiateMVars q.result
  if e.hasExprMVar || t.hasExprMVar then return ← miss m!"仍有未确定的对象，请先固定实参：{e}"
  if let some v := (← get).answer then
    unless (← isDefEq t v.type) && (← isDefEq e v.term) do
      throwError "局部证据可导出不同结果，请补充 via 或标明类型。\n  {v.term} : {v.type}\n  {e} : {t}"
  else
    let found : Found := ⟨e,t,← Meta.saveState⟩
    modify fun s => { s with answer := some found }

/-- 用已经固定的实参查询最小的桶。未知对象只从证据的类型中读出。 -/
private def choices (p : Flow.Pool) (t : Expr) : Flow.Bucket Flow.Fact := Id.run do
  if !t.hasMVar then
    if let some e := p.known.find? t then return ⟨1,[⟨t,e,none⟩]⟩
  if t.isForall then
    let xs := p.quantified.findD t.getForallArity []
    return ⟨xs.length,xs⟩
  -- 还没有模型证据时，谓词的宇宙层级也可能未知。此时用常量名和元数初筛，
  -- 等第一份证据确定层级后即可恢复参数索引。
  if t.getAppFn.hasLevelMVar then
    let head := t.toHeadIndex
    let n := t.getAppNumArgs
    let mut b : Flow.Bucket Flow.Fact := {}
    for a in p.rows do
      if a.type.toHeadIndex == head && a.type.getAppNumArgs == n then b := b.put a
    return b
  return p.facts.best t

/-- 同一前提只取一份同型证明。保留所有不同的对象赋值，直到能排除歧义。 -/
private partial def finish (q : Frame) (slots : Array Slot) : Search Unit := do
  let mut pos := slots.size
  let mut best : Flow.Bucket Flow.Fact := {}
  for s in slots, i in [:slots.size] do
    unless s.proof do continue
    if ← s.x.mvarId!.isAssigned then continue
    let t := q.pool.key (Flow.front (← instantiateMVars s.t))
    if t.getAppFn.isMVar then continue
    let b := choices q.pool t
    if b.len == 0 then return ← miss m!"找不到 {s.name} 所需的局部证据 {t}"
    if pos == slots.size || b.len < best.len then
      pos := i
      best := b
      if b.len == 1 then break
  if pos == slots.size then return ← complete q
  let slot := slots[pos]!
  let rest := slots.eraseIdx! pos
  let snap ← Meta.saveState
  let mut fits := false
  for a in best.rev do
    visit q (best.len > 1)
    if ← bindFact slot a then
      fits := true
      finish q rest
    snap.restore
  unless fits do miss m!"没有局部证据能匹配 {← instantiateMVars slot.t}"

/-- 证据齐全时，参数槽和指定证据之间需要一一匹配。优先消去只有一种
可能的槽位，断开的链在相邻位置即可被排除。部分证据只要求每项均有去处。 -/
private def plan (q : Frame) (slots : Array Slot) (pins : Array Flow.Fact) :
    Search (Array (Nat × Nat)) := do
  let env ← getEnv
  let ts ← slots.mapM fun s => do return q.pool.key (← atom env s.t)
  let us ← pins.mapM fun a => do return q.pool.key (← atom env a.type)
  if q.full && pins.size > 1 then
    for t in ts, i in [:ts.size] do
      let mut sole : Option Nat := none
      let mut several := false
      for u in us, j in [:us.size] do
        if let some k := sole then
          -- 同一命题的多份证明仍逐一消耗，交换它们不产生新的对象赋值。
          if !u.hasMVar && us[k]! == u then continue
        if ← compatible t u then
          if sole.isSome then
            several := true
            break
          sole := some j
      if !several then
        if let some j := sole then return #[(i,j)]
        miss m!"给出的证据中找不到 {slots[i]!.name} 所需的 {t}"
        return #[]
  let mut best := #[]
  for u in us, j in [:us.size] do
    let mut next := #[]
    for t in ts, i in [:ts.size] do
      if ← compatible t u then next := next.push (i,j)
      if j > 0 && next.size >= best.size then break
    if next.isEmpty then
      miss m!"{pins[j]!.proof} : {u} 不能填入剩余参数"
      return #[]
    if j == 0 || next.size < best.size then
      best := next
      if best.size == 1 || q.full then break
  return best

/-- 高度或显式参数已确定全部对象时，一次查完已知前提。 -/
private def closeFacts (q : Frame) (slots : Array Slot) : Search Unit := do
  let mut rest := #[]
  for s in slots do
    if !s.proof then continue
    if ← s.x.mvarId!.isAssigned then continue
    let t := q.pool.key (Flow.front (← instantiateMVars s.t))
    if !t.hasMVar then
      if let some v := q.pool.known.find? t then
        visit q
        if ← bindFact s ⟨t,v,none⟩ then continue
        return ← miss m!"无法使用局部证据 {v}"
    rest := rest.push s
  if rest.isEmpty then complete q
  else if q.deferColumns then finish {q with pool := q.pool.indexColumns} rest
  else finish q rest

/-- 部分证据只是局部表中指定要用的行。若另一个前提只剩一个来源，
先利用这条事实确定对象，避免枚举所有指定证据的摆放次序。 -/
private def localStep (q : Frame) (slots : Array Slot) (pins : Array Flow.Fact) :
    MetaM (Option (Nat × Flow.Fact × Option Nat)) := do
  for s in slots, i in [:slots.size] do
    unless s.proof do continue
    let t := q.pool.key (Flow.front (← instantiateMVars s.t))
    if !t.hasExprMVar then continue
    let b := choices q.pool t
    if b.len != 1 then continue
    let fact := b.rev.head!
    let mut pin := none
    let mut other := false
    for a in pins, j in [:pins.size] do
      if a.proof == fact.proof then pin := some j
      else if ← compatible t (q.pool.key a.type) then
        other := true
        break
    if !other then return some (i,fact,pin)
  return none

/-- 每份指定证据都要用到，不要求按定理中的次序给出。 -/
private partial def anchor (q : Frame) (slots : Array Slot) (pins : Array Flow.Fact) :
    Search Unit := do
  if pins.isEmpty then return ← closeFacts q slots
  if q.interleave then
    if let some (i,a,j) ← localStep q slots pins then
      visit q
      unless ← bindFact slots[i]! a do return ← miss m!"局部事实 {a.proof} 与所需的前提不相容"
      let rest := match j with | some k => pins.eraseIdx! k | none => pins
      return ← anchor q (slots.eraseIdx! i) rest
  let paths ← plan q slots pins
  if paths.isEmpty then return
  let snap ← Meta.saveState
  let mut fits := false
  for (i,j) in paths do
    visit q (paths.size > 1)
    if ← bindFact slots[i]! pins[j]! then
      fits := true
      anchor q (slots.eraseIdx! i) (pins.eraseIdx! j)
    snap.restore
  unless fits do miss m!"指定证据与未填的参数不相容"

/-! ## 由出现位置确定整组参数

只取两端都能逐列辨认的参数。若模式中不同对象的数目与证据中相同，
任何全匹配都给出这些对象之间的双射。于是一个对象在每个谓词的每一列中
出现的次数保持不变。次数唯一的对象给出起点，列中只出现一次的对象确定那一行。
只在这些信息确定了全部行时使用结果。不依赖局部名称或证据排列。 -/

private structure Incidence where
  -- 列按倒序保存。同一列里的重复出现总是相邻的。
  uses : Std.HashMap Expr (List (Nat × Nat)) := {}
  rows : Array (List (Nat × Expr))

private def Incidence.column (s : Incidence) (k : Nat) (idx : List Nat)
    (tokens : Array Expr) : Incidence := Id.run do
  let ⟨uses,rows⟩ := s
  let mut use := uses
  let mut table := rows
  for i in idx, x in tokens do
    use := use.alter x fun xs => some ((k,i) :: xs.getD [])
    table := table.modify i ((k,x) :: ·)
  return ⟨use,table⟩

/-- 只使用确实可以区分的局部对象。排除可展开的别名、证明无关性及单点类型。
同一数据类型只检查一次。 -/
private def distinctData (x : Expr) : MetaM Bool := do
  let ty ← instantiateMVars (← inferType x)
  if ty.hasMVar then return false
  withNewMCtxDepth <| withLocalDeclD `other ty fun y => do
    return !(← isDefEq x y)

private abbrev Relation := HeadIndex × Nat

private def relation? (env : Environment) (t : Expr) : MetaM (Option Relation) := do
  let f := t.getAppFn
  if f.isFVar then
    if (← f.fvarId!.getDecl).isLet then return none
  else
    let .const n _ := f | return none
    match env.find? n with
    | some (.inductInfo _) | some (.axiomInfo _) | some (.opaqueInfo _) => pure ()
    | _ => return none
  return some (t.toHeadIndex,t.getAppNumArgs)

private def incidences (ts us : Array Expr) (bijection := true) : MetaM (Option (Incidence × Incidence)) := do
  let env ← getEnv
  let mut left : Std.HashMap Relation (List Nat) := {}
  let mut right : Std.HashMap Relation (List Nat) := {}
  for t in ts, i in [:ts.size] do
    let some a ← relation? env t | return none
    left := left.alter a fun is => some (i :: is.getD [])
  for u in us, j in [:us.size] do
    let some b ← relation? env u | return none
    right := right.alter b fun is => some (j :: is.getD [])
  let leftArgs := ts.map (·.getAppArgs)
  let rightArgs := us.map (·.getAppArgs)
  let mut data : Std.HashMap Expr Bool := {}
  let mut l : Incidence := {rows := Array.replicate ts.size []}
  let mut r : Incidence := {rows := Array.replicate us.size []}
  let mut key := 0
  for (rel,is) in left do
    let some js := right[rel]? | return none
    if bijection && js.length != is.length then return none
    for pos in [:rel.2] do
      let mut xs := #[]
      let mut ys := #[]
      for i in is do
        let x := leftArgs[i]![pos]!
        if !(x.isMVar || x.isFVar) then break
        if x.isFVar then
          if (← x.fvarId!.getDecl).isLet then break
        xs := xs.push x
      if xs.size != is.length then continue
      for j in js do
        let y := rightArgs[j]![pos]!
        if !y.isFVar then break
        if (← y.fvarId!.getDecl).isLet then break
        let ty ← inferType y
        let good ← match data[ty]? with
          | some ok => pure ok
          | none => do
            let ok ← distinctData y
            data := data.insert ty ok
            pure ok
        unless good do break
        ys := ys.push y
      if ys.size == js.length then
        if !bijection && ys.size > 1 && ys.all (· == ys[0]!) then continue
        l := l.column key is xs
        r := r.column key js ys
        key := key+1
  if key == 0 || (bijection && l.uses.size != r.uses.size) then return none
  return some (l,r)

/-- 每个对象的颜色就是其所在的列和出现次数。某个颜色只出现一次时，
它的任意一次出现都可以定位到这个对象。 -/
private abbrev Colors := Std.HashMap (List Nat) (Nat × Option Expr)

/-- 单列没有唯一行时，看同一行的若干列能否合在一起唯一定位。只使用
已知的对象对应，或者必须保持的颜色，临时结果仍需逐项统一。 -/
private def pairRows (l r : Incidence) (colors : Colors) (known : Std.HashMap Expr Expr)
    (initial : Std.HashMap Nat Nat) (taken : Std.HashSet Nat) : Option (Std.HashMap Nat Nat) := do
  let mut keys : Std.HashMap Expr (Nat × Option Expr) := {}
  let mut values : Std.HashMap Expr (Nat × Option Expr) := {}
  let mut fixed : Std.HashSet Expr := {}
  for (x,y) in known do
    keys := keys.insert x (0,some y)
    fixed := fixed.insert y
  for (x,uses) in l.uses do
    unless keys.contains x do keys := keys.insert x ((← colors[uses.map Prod.fst]?).1,none)
  for (y,uses) in r.uses do
    if fixed.contains y then values := values.insert y (0,some y)
    else values := values.insert y ((← colors[uses.map Prod.fst]?).1,none)
  let mut rows : Std.HashMap (List (Nat × Nat × Option Expr)) (Option Nat) := {}
  for row in r.rows, j in [:r.rows.size] do
    if taken.contains j then continue
    let key := row.map fun (c,y) => (c,values[y]!)
    rows := rows.alter key fun a => some (if a.isSome then none else some j)
  let mut links := initial
  for row in l.rows, i in [:l.rows.size] do
    if links.contains i then continue
    let key := row.map fun (c,x) => (c,keys[x]!)
    let some (some j) := rows[key]? | failure
    links := links.insert i j
    rows := rows.erase key
  return links

/-- 从唯一的出现模式向相邻前提传播。某列中重复的行不能按输入顺序配对。 -/
private def orient (l r : Incidence) : Option (Array (Nat × Nat)) := do
  let mut colors : Colors := {}
  for (x,uses) in r.uses do
    let next := colors.size
    colors := colors.alter (uses.map Prod.fst) fun prior =>
      some (match prior with | some (k,_) => (k,none) | none => (next,some x))
  let mut pending := #[]
  for (x,uses) in l.uses do
    if x.isFVar then pending := pending.push (x,x)
    else if let some (_,some y) := colors[uses.map Prod.fst]? then pending := pending.push (x,y)
  let mut known : Std.HashMap Expr Expr := {}
  let mut taken : Std.HashSet Nat := {}
  let mut links : Std.HashMap Nat Nat := {}
  while !pending.isEmpty do
    let (x,y) := pending.back!
    pending := pending.pop
    if let some b := known[x]? then
      guard (b == y)
      continue
    known := known.insert x y
    let ps := (← l.uses[x]?).toArray
    let qs := (← r.uses[y]?).toArray
    guard (ps.size == qs.size)
    for (col,i) in ps, (mark,j) in qs, a in [:ps.size] do
      guard (col == mark)
      if a > 0 && ps[a-1]!.1 == col || a+1 < ps.size && ps[a+1]!.1 == col then continue
      if let some p := links[i]? then
        guard (p == j)
        continue
      guard (!taken.contains j)
      links := links.insert i j
      taken := taken.insert j
      for (_,u) in l.rows[i]!, (_,v) in r.rows[j]! do
        pending := pending.push (u,v)
  if links.size != l.rows.size then links ← pairRows l r colors known links taken
  return links.toArray

private def exactPlan (slots : Array Slot) (pins : Array Flow.Fact) (start : Nat) :
    MetaM (Option (Array (Nat × Nat))) := do
  let env ← getEnv
  let ts ← slots.mapM fun s => atom env s.t
  let us ← pins.mapM fun a => atom env a.type
  let head := ts[0]!.getAppFn
  -- 同一个未填谓词在每条证据中都有相同的刚性首符号时，先统一谓词。
  if head.isMVar then
    if (← head.mvarId!.getDecl).index < start then return none
    let v := us[0]!.getAppFn
    unless ts.all (·.getAppFn == head) && us.all (·.getAppFn == v) do return none
    unless (← relation? env us[0]!).isSome do return none
    unless ← isDefEq head v do return none
  let ts ← if head.isMVar then ts.mapM instantiateMVars else pure ts
  let some (l,r) ← incidences ts us | return none
  return orient l r

/-! ## 局部证据允许重复使用时的高度约束

对同一谓词取相同的两列，得到一张有向图。一个可行的参数填充会把模式中的每条边
送到证据中的一条边，允许多个节点有相同的像。两张图都无环时，有向路的长度不变。
若最长路等长，模式最长路的第 i 个点只能落到证据图最长路的第 i 层。
只有该层恰好有一个对象时才固定这个值。 -/

private def levels (table : Incidence) : Option (Array (List Expr)) := do
  let mut degree : Std.HashMap Expr Nat := {}
  let mut edges : Std.HashMap Expr (List Expr) := {}
  for row in table.rows do
    let (_,v) :: (_,u) :: _ := row | continue
    guard (u != v)
    if !degree.contains u then degree := degree.insert u 0
    degree := degree.alter v fun n => some (n.getD 0 + 1)
    edges := edges.alter u fun es => some (v :: es.getD [])
  guard (!edges.isEmpty)
  let mut order := #[]
  for (u,d) in degree do
    if d == 0 then order := order.push u
  let mut down : Std.HashMap Expr Nat := {}
  let mut height := 0
  let mut k := 0
  while k < order.size do
    let u := order[k]!
    k := k+1
    let a := down.getD u 0
    height := max height a
    for v in edges.getD u [] do
      down := down.alter v fun b => some (max (b.getD 0) (a+1))
      let n := degree[v]!-1
      degree := degree.insert v n
      if n == 0 then order := order.push v
  guard (order.size == degree.size)
  let mut up : Std.HashMap Expr Nat := {}
  let mut result := Array.replicate (height+1) []
  for u in order.reverse do
    let mut a := 0
    for v in edges.getD u [] do a := max a (up[v]!+1)
    up := up.insert u a
    let d := down.getD u 0
    if d+a == height then result := result.modify d (u :: ·)
  return result

/-- 只在前提不会通过依赖类型互相赋值时使用图约束。
所有可变坐标必须是独立对象，不能是别的前提本身。 -/
private def plainRows (q : Frame) (slots : Array Slot) : MetaM (Option (Array Expr)) := do
  let env ← getEnv
  let ids := slots.foldl (fun ids s => if s.proof then ids.insert s.x else ids) ({} : Std.HashSet Expr)
  let mut ts := #[]
  for s in slots do
    if !s.proof then continue
    if ← s.x.mvarId!.isAssigned then return none
    let t := q.pool.key (Flow.front (← instantiateMVars s.t))
    unless (← relation? env t).isSome do return none
    for a in t.getAppArgs do
      if a.hasExprMVar && (!a.isMVar || ids.contains a) then return none
    ts := ts.push t
  return some ts

private inductive HeightResult where
  | unknown
  | shorter (need haveLength : Nat)
  | fixed

/-- 局部表中的事实可以比前提多。取出所有相关谓词，包括没有明确指定的行。
只有图的高度给出矛盾时才否决当前分支。环或未定的关系交还常规匹配。 -/
private def constrain (q : Frame) (ts : Array Expr) (pins : Array Flow.Fact)
    (start : Nat) : MetaM HeightResult := do
  let kinds := ts.foldl (fun (m : Std.HashSet Relation) t =>
    m.insert (t.toHeadIndex,t.getAppNumArgs)) {}
  if ts.size < 4 || ts.size == kinds.size then return .unknown
  let mut us := #[]
  for a in pins do
    let u := q.pool.key (Flow.front a.type)
    if u.hasMVar || !kinds.contains (u.toHeadIndex,u.getAppNumArgs) then return .unknown
    us := us.push u
  for a in q.pool.rows do
    let u := a.type
    if kinds.contains (u.toHeadIndex,u.getAppNumArgs) then us := us.push u
  let some (l,r) ← incidences ts us false | return .unknown
  let some xs := levels l | return .unknown
  let some ys := levels r | return .unknown
  if xs.size > ys.size then return .shorter (xs.size-1) (ys.size-1)
  if xs.size < ys.size then return .unknown
  let mut fixed : Nat := 0
  for part in xs, values in ys do
    let [y] := values | continue
    for x in part do
      if !x.isMVar then continue
      if (← x.mvarId!.getDecl).index < start then continue
      unless ← isDefEq x y do return .unknown
      fixed := fixed+1
  if fixed == 0 then return .unknown
  trace[forward] "最长路 {xs.size-1}，确定 {fixed} 个对象"
  return .fixed

private def connect (q : Frame) (slots : Array Slot) (pins : Array Flow.Fact) (start : Nat) : Search Unit := do
  if q.full && slots.size >= 5 then
    let saved ← Meta.saveState
    if let some pairs ← exactPlan slots pins start then
      trace[forward] "按列出现次数确定 {pairs.size} 项"
      for (i,j) in pairs do
        visit q
        unless ← bindFact slots[i]! pins[j]! do return ← miss m!"第 {i+1} 条前提与给出的证据不相容"
      return ← complete q
    saved.restore
  if !q.full && slots.size >= 4 then
    if let some ts ← plainRows q slots then
      let saved ← Meta.saveState
      match ← constrain q ts pins start with
      | .shorter n m =>
        return ← miss m!"前提中有长度为 {n} 的有向路，但局部证据图的最长路只有 {m} 条边"
      | .fixed => return ← anchor q slots pins
      | .unknown => saved.restore
      if !pins.isEmpty && pins.all (fun a =>
          a.proof.isFVar && q.pool.known.find? (q.pool.key a.type) == some a.proof) then
        return ← anchor {q with interleave := true} slots pins
  anchor q slots pins

/-- 没有写出关系且所有前提都用同一个未知谓词时，只尝试局部事实里
实际出现的关系前缀。不能用忽略参数的任意常值函数来填空。 -/
private def inferHead (q : Frame) (slots : Array Slot) (pins : Array Flow.Fact)
    (start : Nat) : Search Unit := do
  if q.full || !pins.isEmpty then return ← connect q slots pins start
  let mut common := none
  for s in slots do
    if !s.proof then continue
    let t := Flow.front (← instantiateMVars s.t)
    let f := t.getAppFn
    if !f.isMVar || !t.isApp then return ← connect q slots pins start
    let key := (f,t.getAppNumArgs)
    if let some prev := common then
      if prev != key then return ← connect q slots pins start
    else common := some key
  let some (u,n) := common | return ← connect q slots pins start
  if (← u.mvarId!.getDecl).index < start then return ← connect q slots pins start
  let mut seen : Std.HashSet Expr := {}
  let ty ← inferType u
  let saved ← Meta.saveState
  for a in q.pool.rows do
    if a.type.getAppNumArgs < n then continue
    let f := a.type.getBoundedAppFn n
    if seen.contains f || f.hasMVar then continue
    seen := seen.insert f
    unless ← isProp a.type do continue
    if ← isDefEq ty (← inferType f) then
      if ← isDefEq u f then
        visit q true
        connect q slots pins start
    saved.restore
  miss m!"局部事实不能确定关系。请先写出关系实参，或用 via 指定证据"

/-! ## 单次查找

很大的上下文里只给需要的谓词建表。如果指定的证据只剩少量可能位置，
先求这些位置所要求的坐标。筛选只排除确定不相容的对象。 -/

private structure Access where
  head : HeadIndex
  arity : Nat
  column : Option (Nat × Expr)
  scope : Option (Nat × Expr)

private def Access.covers (a b : Access) : Bool :=
  a.head == b.head && a.arity == b.arity &&
    (a.column.isNone || (a.scope == b.scope && a.column == b.column))

private def Access.allows (a : Access) (ctx : LocalContext) (t : Expr) : Bool := Id.run do
  if a.head != t.toHeadIndex || a.arity != t.getAppNumArgs then return false
  let some (i,x) := a.column | return true
  if let some (n,fn) := a.scope then
    if t.getBoundedAppFn n != fn then return true
  let y := t.getArg! i
  if y == x || y.hasMVar then return true
  if y.isFVar then return (ctx.find? y.fvarId!).any (·.isLet)
  return y.hasFVar

private def access (env : Environment) (t : Expr) : MetaM (Option Access) := do
  let t := Flow.front (← instantiateMVars t)
  if t.getAppFn.isMVar || t.isForall || t.getAppFn.isLet then return none
  if t.getAppFn.isFVar then
    if (← t.getAppFn.fvarId!.getDecl).isLet then return none
  let mut column := none
  let mut scope := none
  let mut count := 0
  if (← relation? env t).isSome then
    count := t.getAppNumArgs
  else if let .const n _ := t.getAppFn then
    -- 若关系是已确定实例的投影，先核对整个实例，再用它的对象参数剪枝。
    if let some info := env.getProjectionFnInfo? n then
      let k := t.getAppNumArgs - (info.numParams+1)
      let f := t.getBoundedAppFn k
      if k > 0 && !f.hasMVar then
        let view ← withReducibleAndInstances (whnf f)
        if (← relation? env view).isSome then
          scope := some (k,f)
          count := k
  if count > 0 then
    let mut a := t
    let mut i := t.getAppNumArgs
    for _ in [:count] do
      let x := a.appArg!
      i := i-1
      if x.isFVar then
        if !(← x.fvarId!.getDecl).isLet then
          if ← distinctData x then
            column := some (i,x)
            break
      a := a.appFn!
  return some ⟨t.toHeadIndex,t.getAppNumArgs,column,scope⟩

private def reads (slots : Array Slot) (pins : Array Flow.Fact) : MetaM (Option (Array Access)) := do
  let env ← getEnv
  let needs := slots.filter (·.proof)
  let mut reads := #[]
  if needs.size == 2 && pins.size == 1 then
    let a := pins[0]!
    let u ← atom env a.type
    let saved ← Meta.saveState
    for s in slots, i in [:slots.size] do
      if ← compatible (← atom env s.t) u then
        if ← bindFact s a then
          for other in slots, j in [:slots.size] do
            if i == j || !other.proof then continue
            let h ← access env other.t
            if let some k := h then reads := reads.push k
            else
              saved.restore
              return none
        saved.restore
      if reads.size > 4 then return none
    if !reads.isEmpty then return some reads
  for s in needs do
    let some k ← access env s.t | return none
    reads := reads.push k
  return some reads

/-- 第一行只为可能使用的事实建表。后续各行若超出了这次读取的范围，
升为一次完整索引，此后只增量加入同组新证据。 -/
private structure Cache where
  pool : Flow.Pool
  used : Option (Array Access) := none
  deferColumns : Bool := false

private def completeIndex : MetaM Cache := do
  return {pool := ← Flow.localIndex}

private def indexFor (cached : Option Cache) (slots : Array Slot) (pins : Array Flow.Fact) :
    MetaM Cache := do
  if let some c := cached then
    if c.deferColumns then return {pool := c.pool.indexColumns}
    if c.used.isNone then return c
  let ctx ← getLCtx
  -- 长证明中先按完整命题匹配。图约束固定了所有对象时无需建立参数索引。
  if cached.isNone && pins.isEmpty && slots.size >= 16 then
    if slots.all (fun s => !s.proof || !s.t.getAppFn.isMVar) then
      return {pool := ← Flow.localIndex (deferColumns := true), deferColumns := true}
  if ctx.numIndices < 64 || slots.size > 16 then return ← completeIndex
  let saved ← Meta.saveState
  let rules ← reads slots pins
  saved.restore
  let some rs := rules | return ← completeIndex
  if rs.size > 4 then return ← completeIndex
  if let some c := cached then
    if rs.all fun t => (c.used.getD #[]).any (·.covers t) then return c
    return ← completeIndex
  let p ← Flow.localIndex fun e =>
    let t := Flow.front e
    rs.any fun k => k.allows ctx t
  return ⟨p,some rs,false⟩

private def derive (cached : Option Cache) (f : Expr) (pins : Array Flow.Fact) (expected : Option Expr)
    (start : Nat) : MetaM (Expr × Option Cache) := do
  let t := (← instantiateMVars (← inferType f)).consumeMData
  let (xs,bs,r) ← forallMetaTelescope t
  let mut slots := #[]
  let mut inst := #[]
  -- 点记号可能把接收者之前的显式证据藏在偏应用内。只恢复本次解析新建
  -- 且直接出现在参数表中的位置，不改外层待证目标。
  if f.hasExprMVar then
    let spine := (← instantiateMVars f).getLambdaBody
    if spine.isApp && !spine.getAppFn.hasLooseBVars then
      let mut pre ← inferType spine.getAppFn
      for a in spine.getAppArgs do
        unless pre.isForall do break
        if a.isMVar && pre.binderInfo.isExplicit then
          if (← a.mvarId!.getDecl).index >= start then
            let ty ← inferType a
            slots := slots.push (Slot.mk a ty (← isProp ty) pre.bindingName!.eraseMacroScopes)
        pre := pre.bindingBody!
  let mut next := t
  for x in xs, b in bs do
    let name := next.bindingName!.eraseMacroScopes
    next := next.bindingBody!
    if b.isInstImplicit then inst := inst.push x
    else
      let ty ← inferType x
      let proof ← isProp ty
      if proof || b.isExplicit then slots := slots.push (Slot.mk x ty proof name)
  if let some wanted := expected then
    unless ← isDefEq r wanted do throwError "定理给出的 {r} 与要求的 {wanted} 不一致"
  -- 给出的证明正好覆盖全部前提时，不为无关的上下文建表。
  let full ← if slots.countP (·.proof) == pins.size then pins.allM fun a => isProp a.type
    else pure false
  let index ← if full then pure cached else pure (some (← indexFor cached slots pins))
  let p : Flow.Pool := (index.map (·.pool)).getD {}
  if full then slots := slots.filter (·.proof)
  let q : Frame := {
    pool := p, app := (mkAppN f xs).headBeta, result := r, inst, full
    cap := forward.maxSteps.get (← getOptions)
    deferColumns := !full && index.any (·.deferColumns) }
  let (_,u) ← (inferHead q slots pins start).run {}
  let some v := u.answer | throwError "{u.reason}"
  v.state.restore
  trace[forward] "局部事实 {p.size}，匹配 {u.steps} 次，分支 {u.branches} 次，得到 {v.term} : {v.type}"
  return (v.term,index)

private def anchoredApp (fn : Syntax) (refs : Array Term) (pool : Option Cache) (expected : Option Expr) :
    TermElabM (Expr × Option Cache) := do
  let start := (← getMCtx).mvarCounter
  let f ← resolve fn
  let pins ← refs.mapM fun ref => withRef ref do
    let v ← resolve ref
    let v ← instantiateMVars v
    let t ← instantiateMVars (← inferType v)
    -- 允许应用里的隐式对象由另一个前提确定。独立的空位不能充当证据。
    if v.isMVar || t.isMVar || v.hasSorry then
      -- 等式搬运等实参可能还在等 Lean 确定类型。只在这条路径延后一次。
      if !v.hasSorry then tryPostpone
      throwErrorAt ref "这里需要一份具体的局部证据或实参"
    return Flow.Fact.mk t v none
  derive pool f pins expected start

syntax:max (name := fillUsing) "fillₛ " term:max &" via " "[" term,* "]" : term

/-- 投影和未标注类型的局部绑定没有外部期望类型。这时直接按实参推断，
    已有期望类型含待定变量时仍交给 Lean 延后处理。 -/
@[term_elab fillTail, term_elab fillUsing] def evalFill : TermElab := fun stx expected => do
  if expected.isSome then tryPostponeIfNoneOrMVar expected
  match stx with
  | `(fillₛ $f:term .. $xs*) => suffixApp f xs expected
  | `(fillₛ $f:term via [$vs,*]) => Prod.fst <$> anchoredApp f vs.getElems none expected
  | _ => throwUnsupportedSyntax

declare_syntax_cat forwardRow
syntax ident (" : " term)? " := " term:max " .. " (colGt term:max)+ : forwardRow
syntax ident (" : " term)? " := " term:max &" via " "[" term,* "]" : forwardRow
syntax (name := haveForward) "haveₛ " many1Indent(forwardRow) : tactic

/-- 和原生 have 一样引入不可展开的局部证明。同一组里的后续命题可以直接引用它。 -/
private def introduce (id : Ident) (t? : Option Term)
    (prove : Option Expr → TermElabM (Expr × Option Cache)) : Tactic.TacticM (Option Cache) := do
  let expected ← t?.mapM fun t => Tactic.runTermElab (Term.elabType t)
  let (val,p) ← Tactic.runTermElab (prove expected)
  let e ← instantiateMVars val
  let ty ← instantiateMVars (← inferType e)
  if let some t := expected then
    unless ← isDefEq t ty do Term.throwTypeMismatchError none t ty e
  let t ← instantiateMVars (expected.getD ty)
  if e.hasExprMVar || t.hasExprMVar then throwErrorAt id "参数未确定，请补充实参或标注类型：{e}"
  let g ← Tactic.getMainGoal
  let target ← g.getType
  let (body,next) ← withLetDecl id.getId t e (nondep := true) fun v => do
    Term.addLocalVarInfo id v
    let new ← mkFreshExprSyntheticOpaqueMVar target (← g.getTag)
    Tactic.replaceMainGoal [new.mvarId!]
    let body ← mkLetFVars #[v] new (usedLetOnly := false) (generalizeNondepLet := false)
    return (body,p.map fun c => {c with pool := c.pool.add (c.pool.key t) v false false})
  g.assign body
  return next

@[tactic haveForward] def evalHave : Tactic.Tactic := fun stx => Tactic.withoutRecover do
  let mut index := none
  for row in stx[1].getArgs do
    let p := index
    index ← Tactic.withMainContext <| withRef row do
      match row with
      | `(forwardRow| $h:ident $[: $t]? := $f:term .. $xs*) =>
        introduce h t fun expected => return (← suffixApp f xs expected,p)
      | `(forwardRow| $h:ident $[: $t]? := $f:term via [$vs,*]) =>
        introduce h t (anchoredApp f vs.getElems p)
      | _ => throwUnsupportedSyntax

/-! ## 把正向推断的结果就地解构

保留原模式的语法树和位置。只处理最外层的后缀和证据列表，
普通项、嵌套模式以及依赖搬运均复用现有的消去器。
-/
section
open Lean.Parser.Tactic YesMetaZFC.Tactic.ObtainDep

/-- 只在右侧外层保留 via，避免将参数列表误读成普通列表后再回溯。 -/
def valueTerm := Lean.Parser.withForbidden "via" Lean.Parser.termParser

syntax (name := unpackSyntax) "haveₛ" "⟨" rcasesPatLo,+ "⟩" " := " valueTerm
  (&" via " "[" term,* "]")? : tactic

private def unpackValue (rhs : Syntax) : Syntax := Id.run do
  unless rhs.isOfKind ``Lean.Parser.Term.app do return rhs
  let args := rhs[1].getArgs
  if args.size < 2 then return rhs
  let mark := args[0]!
  let token := mkAtomFrom rhs[0] "fillₛ"
  if mark.isOfKind ``Lean.Parser.Term.ellipsis then
    return mkNode ``fillTail #[token,rhs[0],mark[0],mkNullNode (args.extract 1 args.size)]
  return rhs

@[tactic unpackSyntax]
def unpack : Tactic.Tactic := fun s => do
  let tuple := mkNode ``rcasesPat.tuple #[s[1],s[2],s[3]]
  let p := mkNode ``rcasesPatMed #[mkNullNode #[tuple]]
  let rhs := if s[6].isNone then unpackValue s[5] else
    mkNode ``fillUsing (#[mkAtomFrom s[4] "fillₛ",s[5]] ++ s[6].getArgs)
  let vs := mkNullNode #[s[4],mkNullNode #[rhs]]
  evalObtainDep <| mkNode ``obtainDep #[mkAtomFrom s[0] "obtain_dep",mkNullNode #[p],mkNullNode,vs]

end

/-! ## 由原始调用推荐简写

只接受重新展开后与原应用项相同的写法。参数相同须逐项比较，证明无关性不足以判定
调用相同。推荐过程中的元变量和局部信息不会留在实际证明内。 -/

private def textOf (s : Syntax) : TermElabM String := do
  let some r := s.getRange? | return ""
  return String.Pos.Raw.extract (← getFileMap).source r.start r.stop

private def replay (e : Expr) (proposed : TermElabM Expr) : TermElabM Bool := do
  let saved ← Term.saveState
  try
    let other ← Term.withoutErrToSorry <| Term.withSynthesize proposed
    return (← instantiateMVars other).consumeMData == e
  catch ex =>
    if ex.isInterrupt || ex.isMaxHeartbeat || ex.isMaxRecDepth then throw ex
    return false
  finally saved.restore true

/-- 通过原应用的显式实参辨认点记号中的接收者。接收者未必是首个显式参数。 -/
private def domains (fn : Syntax) (e : Expr) (n : Nat) : MetaM (Array Expr × Array Nat) := do
  let mut t ← inferType e.getAppFn
  let mut ds := #[]
  let mut is := #[]
  for i in [:e.getAppNumArgs] do
    unless t.isForall do return (#[],#[])
    ds := ds.push t.bindingDomain!
    if t.binderInfo.isExplicit then is := is.push i
    t := t.bindingBody!
  if is.size == n+1 then
    let owner := fn.getId.getPrefix
    if !owner.isAnonymous then
      let ps := e.getAppArgs
      for k in is, i in [:is.size] do
        let v := ps[k]!.consumeMData
        if v.isFVar then
          if (← v.fvarId!.getUserName) == owner then return (ds,is.eraseIdx! i)
  return (ds,is.extract (is.size - n) is.size)

/-- 一次收集各实参在后续参数类型中的出现，先试无搜索的后缀。若仍有
可省略的局部证明，依次选择能够确定最多新对象的证据，控制建议数。 -/
private def layouts (e : Expr) (ds : Array Expr) (ix : Array Nat) (text : Array String) :
    MetaM (Nat × Array (Array Nat)) := do
  let values := e.getAppArgs
  let needs := ix.map fun k => (ds[k]!.collectLooseBVars).toArray.map (fun b => k-b-1)
  let mut later : Std.HashSet Nat := {}
  for xs in needs do
    for i in xs do later := later.insert i
  let mut cut := ix.size
  let mut pins := #[]
  let mut choices := #[]
  let mut covered : Std.HashSet Nat := {}
  for k in ix, i in [:ix.size] do
    if later.contains k then continue
    cut := min cut i
    let v := values[k]!
    if v.isFVar && (← isProof v) then
      choices := choices.push i
    else
      pins := pins.push i
      for x in needs[i]! do covered := covered.insert x
  let mut plans := #[pins]
  for _ in [:min 3 choices.size] do
    let mut winner := 0
    let mut top := 0
    for i in choices, j in [:choices.size] do
      let score := needs[i]!.foldl (fun w x => if covered.contains x then w else w+1) 0
      if score > top || (score == top && text[i]!.length < text[choices[winner]!]!.length) then
        winner := j
        top := score
    let a := choices[winner]!
    choices := choices.eraseIdx! winner
    if pins.size == plans[0]!.size then
      for i in choices.extract 0 2 do plans := plans.push (pins.push i)
    for x in needs[a]! do covered := covered.insert x
    pins := pins.push a
    plans := plans.push pins
  return (cut,plans)

/-- 仅在建议模式使用。每一个候选都必须能在当前上下文中还原完整原项。 -/
def shortApp? (original : Term) (value : Expr) (expected : Option Expr := none) :
    TermElabM (Option String) := do
  if !original.raw.isOfKind ``Parser.Term.app then return none
  let (fn,named,raw,dots) ← Term.expandApp original
  if !fn.isIdent || dots || !named.isEmpty || raw.size < 2 then return none
  let mut args : Array Term := #[]
  for a in raw do
    let .stx x := a | return none
    args := args.push ⟨x⟩
  let e := (← instantiateMVars value).consumeMData
  if e.hasExprMVar || e.hasSorry then return none
  let orig ← textOf original
  if orig.contains "--" || orig.contains "/-" then return none
  let (ds,ix) ← domains fn e args.size
  if ix.size != args.size then return none
  let head ← textOf fn
  let written ← args.mapM fun a => textOf a
  if head.isEmpty || written.any String.isEmpty then return none
  let mut shortest := orig
  let (cut,plans) ← layouts e ds ix written
  if cut > 0 && cut < ix.size then
    let s := head ++ " .. " ++ String.intercalate " " (written.toList.drop cut)
    if s.length < shortest.length then
      if ← replay e (suffixApp fn (args.extract cut args.size) expected) then shortest := s
  if head.length + 7 < shortest.length then
    let mut offers := #[]
    for ks in plans do
      let js := ks.qsort (· < ·)
      let s := head ++ " via [" ++ String.intercalate ", " (js.toList.map fun i => written[i]!) ++ "]"
      if s.length < shortest.length then offers := offers.push (s,js)
    for (s,ks) in offers.qsort (fun a b => a.1.length < b.1.length) do
      if ← replay e (Prod.fst <$> anchoredApp fn (ks.map fun i => args[i]!) none expected) then
        shortest := s
        break
  return if shortest == orig then none else some shortest

private def advise (ref : Syntax) (original : Term) (expected : Option Expr)
    (start : String) (cost : Nat) : TermElabM Expr := do
  let known := expected.filter (!·.hasExprMVar)
  let v ← Term.elabTermAndSynthesize original expected
  if let some text ← shortApp? original v known then
    if text.length + cost < (← textOf original).length then
      Meta.Tactic.TryThis.addSuggestion ref (start ++ text) (header := "可保持原应用项的简写")
  return v

syntax (name := suggestHave) "haveₛ? " ident (" : " term)? " := " term : tactic

@[tactic suggestHave] def evalSuggestion : Tactic.Tactic := fun stx =>
  Tactic.withoutRecover <| Tactic.withMainContext do
    let `(tactic| haveₛ? $h:ident $[: $ty]? := $orig:term) := stx | throwUnsupportedSyntax
    discard <| introduce h ty fun expected => do
      let title ← match h.raw.getPos?, orig.raw.getPos? with
        | some i, some j => pure ("haveₛ " ++ String.Pos.Raw.extract (← getFileMap).source i j)
        | _,_ => pure ""
      if title.isEmpty then return (← Term.elabTermAndSynthesize orig expected,none)
      return (← advise stx orig expected title 1,none)

syntax (name := suggestFill) "fillₛ? " term : term
@[term_elab suggestFill] def evalSuggestFill : TermElab := fun stx expected => do
  if expected.isSome then tryPostponeIfNoneOrMVar expected
  let `(fillₛ? $orig:term) := stx | throwUnsupportedSyntax
  advise stx orig expected "fillₛ " "fillₛ ".length

end YesMetaZFC.Tactic.Forward
