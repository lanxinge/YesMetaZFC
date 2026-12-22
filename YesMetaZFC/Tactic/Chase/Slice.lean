import YesMetaZFC.Tactic.Chase.Book

/-! # 点层连通分量

只有全定义、单值、单射及定义域、陪域事实时，新像至多附着在一个已有分量上。
先沿已有点边和等式求目标分量。遇到任意局部规则或可开结构时只采用优先级，
不能因为一条边不在有向最短路上而丢弃它。
-/
namespace YesMetaZFC.Tactic.Chase
open Lean Meta

structure Focus where
  points : ExprSet := {}
  maps : ExprSet := {}
  sliced : Bool := false
  spans : Array Name := #[]
  deriving Inhabited

def Focus.point (c : Focus) (x : Expr) : Focus :=
  if x.hasLooseBVars then c else {c with points := c.points.insert x}

partial def Focus.mark (c : Focus) (t : Expr) : Focus := Id.run do
  let t := normAtom t
  if t.isAppOfArity ``Exists 2 && t.appArg!.isLambda then return c.mark t.appArg!.bindingBody!
  if t.isAppOfArity ``And 2 then return (c.mark t.appFn!.appArg!).mark t.appArg!
  if isEdge t then
    let c := (c.point t.appFn!.appFn!.appArg!).point t.appFn!.appArg!
    if t.appArg!.hasLooseBVars then return c
    return {c with maps := c.maps.insert t.appArg!}
  if t.isAppOfArity member 3 then return c.point t.appFn!.appArg!
  if let some (_,x,y) := t.eq? then return (c.point x).point y
  return c

def simpleGraph? (t : Expr) : Option Expr := Id.run do
  let n := nm t
  if n == funN || n == injN || n == bijN || n == ontoN then return some t.appFn!.appFn!.appArg!
  if n == relN || n == (structN ++ `IsSetInjective) then return some t.appArg!
  return none

initialize familyTag : LabelExtension ← registerLabelAttr `chase_diagram "仅通过同一图表上的指标和点边连接的交换图"
initialize spanTag : LabelExtension ← registerLabelAttr `chase_span "末三列为源指标、目标指标和映射的图表行"

abbrev Neighbors := Std.HashMap Expr (List Expr)

private def adjacency (c : Focus) (edges : Array Expr) (spans : Array Name) (extra : Neighbors) : Focus := Id.run do
  let mut neighbors := extra
  for t in edges do
    let span := spans.contains (nm t)
    let b := if isEdge t || span then t.appFn! else t
    let a := b.appFn!.appArg!
    let b := b.appArg!
    neighbors := neighbors.alter a fun l => some (b::l.getD [])
    neighbors := neighbors.alter b fun l => some (a::l.getD [])
    -- 一个点可指定相关图。反过来，同图上的所有点不必彼此相关。
    if isEdge t || span then
      let g := t.appArg!
      neighbors := neighbors.alter a fun l => some (g::l.getD [])
      if span then neighbors := neighbors.alter g fun l => some (a::l.getD [])
  let mut todo := c.points.toList ++ c.maps.toList
  let mut pts := c.points
  for g in c.maps do pts := pts.insert g
  while let x::xs := todo do
    todo := xs
    for y in neighbors.getD x [] do
      if !pts.contains y then
        pts := pts.insert y
        todo := y :: todo
  return {points := pts, maps := pts, sliced := true, spans}

/-- 每个未知点都必须沿某条图边接到已知点，才可按点裁剪输入。
像集非空一类不含锚点的查询保留整个上下文。 -/
private def anchored (p : Plan) : Bool := Id.run do
  if p.arity == 0 then return p.needs.all fun t => isEdge t || t.isAppOf member
  let mut seen := Array.replicate p.arity false
  for _ in [:p.arity] do
    for a in p.needs do
      if a.isAppOf member then
        if a.appArg!.hasLooseBVars then return false
        continue
      unless isEdge a && !a.appArg!.hasLooseBVars do return false
      let x := a.appFn!.appFn!.appArg!
      let y := a.appFn!.appArg!
      let active (z : Expr) := !z.hasLooseBVars || (z.isBVar && seen[z.bvarIdx!]!)
      if active x && y.isBVar then seen := seen.set! y.bvarIdx! true
      if active y && x.isBVar then seen := seen.set! x.bvarIdx! true
  return seen.all id

private def family (t : Expr) : Bool :=
  t.isForall && !t.bindingBody!.isForall && t.bindingBody!.hasLooseBVar 0 &&
    !t.bindingBody!.isAppOf ``Iff && !t.bindingBody!.isAppOf ``And

def focus (p : Flow.Pool) (hints : Array Flow.Fact) (goal : Expr) : MetaM Focus := do
  let c := Focus.mark {} goal
  if goal.isAppOf ``Eq || c.points.isEmpty then return c
  let env ← getEnv
  let diagrams := familyTag.getState env
  let spans := spanTag.getState env
  if hints.any fun h => !(diagrams.contains (nm h.type)) then return c
  if goal.isAppOf ``Exists then
    if !(anchored (← queryOf goal)) then return c
  let laws := keyBook.getState env
  let mut extra : Neighbors := {}
  let mut edges := #[]
  for a in p.rows do
    let t := normAtom a.type
    if t.isForall && !(← isProp t) then continue
    if isEdge t || t.isAppOf ``Eq || spans.contains (nm t) then edges := edges.push t
    else if let some k := laws.find? (nm t) then
      -- 即使两行尚未被识别，同一编码可能使它们的输出相等。
      let args := t.getAppArgs
      let some pivot := args[k.cols.back!]? | return c
      for x in args, i in [:args.size] do
        if k.cols.contains i then continue
        extra := extra.alter pivot (fun l => some (x::l.getD []))
        extra := extra.alter x (fun l => some (pivot::l.getD []))
    else if (simpleGraph? t).isSome || t.isAppOf member || family t then continue
    else if t.isAppOf (inner ++ `Fn0_d) || t.isForall || t.isAppOf ``Iff || t.isAppOf ``Exists || t.isAppOf ``And ||
        (openTag.getState env).contains (nm t) || (projectTag.getState env).contains (nm t) then
      return c
  return adjacency c edges spans extra

def Focus.admit (c : Focus) (raw : Expr) : Bool := Id.run do
  if !c.sliced then return true
  let t := normAtom raw
  if isEdge t || t.isAppOfArity member 3 then return c.points.contains t.appFn!.appArg!
  if c.spans.contains (nm t) then return c.maps.contains t.appArg!
  if let some g := simpleGraph? t then return c.maps.contains g
  return true

/-- 只对显式给出的目标列排序；未知交点和反向交换方块仍可稍后被追踪。 -/
partial def Focus.prefer (c : Focus) (raw : Expr) : Bool := Id.run do
  let t := normAtom raw
  if t.isAppOfArity ``Exists 2 && t.appArg!.isLambda then return c.prefer t.appArg!.bindingBody!
  if t.isAppOfArity ``And 2 then return c.prefer t.appFn!.appArg! || c.prefer t.appArg!
  if isEdge t then
    return (c.maps.isEmpty || c.maps.contains t.appArg!) &&
      (c.points.isEmpty || c.points.contains t.appFn!.appArg! || c.points.contains t.appFn!.appFn!.appArg!)
  return false

/-! ## 固定图上的需求传播

对一个点关系，分别记录左列和右列是否被固定。不同需求合并时只保留共同的
固定值。一个图最多经历首次登记、左列放宽、右列放宽三次入队。即使有递归，
分析也在规则表大小的线性时间内终止。存在生成、等词等更一般的情况回到完整连接。
-/
private structure Demand where
  x : Option Expr
  y : Option Expr
  deriving BEq, Inhabited

private def ground (a : Expr) : Option Expr :=
  if a.hasLooseBVars then none else some a

private def Demand.of (t : Expr) : Demand :=
  ⟨ground t.appFn!.appFn!.appArg!,ground t.appFn!.appArg!⟩

private def Demand.widen (p q : Demand) : Demand :=
  ⟨if p.x == q.x then p.x else none, if p.y == q.y then p.y else none⟩

private def narrow (r : Plan) (d : Demand) : Option Plan := do
  let mut xs := r.init
  if let some x := d.x then xs ← Flow.fit r.dst.appFn!.appFn!.appArg! x 0 xs
  if let some y := d.y then xs ← Flow.fit r.dst.appFn!.appArg! y 0 xs
  return {r with needs := r.needs.map (filled xs), seed := xs}

private def fixed (t : Expr) := isEdge t && !t.appArg!.hasLooseBVars

/-- 目标中出现的每个图都是起点。只有所有规则都保持这个片段，才丢弃无关规则。 -/
def restrictPlans (rs : Array Plan) : Array Plan := Id.run do
  let mut byGraph : Std.HashMap Expr (List Plan) := {}
  let mut pending := []
  for r in rs do
    if r.query then
      for a in r.needs do
        if !fixed a then return rs
        pending := (a.appArg!, Demand.of a) :: pending
    else
      if !fixed r.dst || r.needs.any (fun a => isEdge a && !fixed a) then return rs
      byGraph := byGraph.alter r.dst.appArg! fun l => some (r :: l.getD [])
  if pending.isEmpty || byGraph.isEmpty then return rs
  let mut ds : Std.HashMap Expr Demand := {}
  while let (g,q)::todo := pending do
    pending := todo
    let old := ds[g]?
    let d := old.elim q (·.widen q)
    if old == some d then continue
    ds := ds.insert g d
    for r in byGraph.getD g [] do
      let some s := narrow r d | continue
      for a in s.needs do
        if fixed a then pending := (a.appArg!, Demand.of a)::pending
  let mut out := #[]
  for r in rs do
    if r.query then out := out.push r
    else if let some d := ds[r.dst.appArg!]? then
      if let some s := narrow r d then out := out.push s
  return out

end YesMetaZFC.Tactic.Chase
