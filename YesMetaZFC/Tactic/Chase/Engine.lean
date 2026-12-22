import YesMetaZFC.Tactic.Chase.Arrow

/-! # 局部追图

一行或一条新规则只唤醒与它相交的连接。按时间戳让最后到达的前提负责
触发，避免反复扫描旧事实。普通推导结束后才考虑打开确实缺少的见证。
-/
namespace YesMetaZFC.Tactic.Chase
open Lean Meta

private structure Pick where
  pos : Nat
  pat : Expr
  bag : Flow.Bucket Hit

private def choose (s : DB) (r : Plan) (xs : Bindings) (used : Array (Option Row)) : Option Pick := Id.run do
  -- 每次选列只生成一份代入向量，所有剩余原子共享它。
  let vs := xs.mapIdx fun i v => v.getD (mkBVar i)
  let mut best := none
  let mut width := 1000000000
  for k in [:r.needs.size] do
    -- 长复合的见证通常从源端逐个到达，先检查尚未到达的远端。
    let i := if r.query && r.needs.size ≥ 8 then r.needs.size-1-k else k
    if used[i]!.isSome then continue
    let t := r.needs[i]!
    let a := s.uf.key (t.instantiate vs)
    if let some (_,x,y) := a.eq? then
      if (!x.hasLooseBVars && (!y.hasLooseBVars || y.isBVar)) ||
          (!y.hasLooseBVars && x.isBVar) then return some ⟨i,a,{}⟩
      continue
    let b := if a.hasLooseBVars then s.best a else
      match s.known.find? a with
      | some h => ({} : Flow.Bucket Hit).put h
      | none => {}
    if b.len < width then
      best := some ⟨i,a,b⟩
      width := b.len
      if width == 0 then break
  return best

private def emit (r : Plan) (xs : Bindings) (used : Array (Option Row))
    (probe : Bool) : Engine Bool := do
  let some vals := xs.reverse.mapM id | return false
  let t := r.dst.instantiateRev vals
  let s ← get
  if probe then return true
  if !r.query then
    if s.known.contains (s.uf.key t) then return false
    if let some (_,x,y) := t.eq? then
      if s.uf.root x == s.uf.root y then return false
  let mut hs := #[]
  let mut depth := 0
  for p in r.needs, h in used do
    let some h := h | return false
    let expect := p.instantiateRev vals
    hs := hs.push (← s.uf.move h.t expect h.e)
    depth := max depth h.depth
  let pr := r.proof.instantiateRev (vals ++ hs)
  modify fun s => {s with stat := {s.stat with joined := s.stat.joined+1}}
  if r.query then
    modify fun s => {s with result := some pr}
    return true
  if s.terminal && !s.target.isForall && (t == s.target ||
      (pairQuery s.target && t.isAppOf ``Exists && (← isDefEqGuarded t s.target))) then
    modify fun d => {d with result := some pr}
    return true
  give t pr (if t.isAppOf ``Exists then depth+1 else depth)
  return false

/-- 只沿最短的已绑定列继续连接。新事实可获更大的时间戳，由自己的事件触发。 -/
private partial def join (r : Plan) (cut : Nat) (xs : Bindings)
    (picked : Array (Option Row)) (probe : Bool) (anchor := 0) : Engine Bool := do
  let s ← get
  if s.result.isSome then return false
  let some q := choose s r xs picked | return ← emit r xs picked probe
  if let some (_,x,y) := q.pat.eq? then
    if !(← tick) then return false
    let v := if x.isBVar then y else x
    let pat := if x.isBVar then x else y
    let some ys := Flow.fit pat v 0 xs | return false
    let row : Row := ⟨← mkEq v v, ← mkEqRefl v, 0⟩
    return ← join r cut ys (picked.set! q.pos (some row)) probe anchor
  if q.bag.len == 0 then
    if !probe then
      let evidence := picked.foldl (fun n a => if a.isSome then n+1 else n) 0
      let structural := (catalog.getState (← getEnv)).slot.contains (nm r.dst)
      let score := (if structural then 100 else if r.query then 1 else 5) + evidence * 4
      if score > s.progress then
        modify fun d => {d with missing := some q.pat, progress := score}
    return false
  for h in q.bag.rev do
    -- 上一条匹配可能已经合并了整个桶，以当前等价类为准。
    if h.id > cut || (h.id == cut && q.pos < anchor) || !(← get).valid h then continue
    if r.skipSelf && picked[1-q.pos]!.any (·.t == h.row.t) then continue
    if !(← tick) then return false
    let some ys := Flow.fit q.pat h.key 0 xs | continue
    if ← join r cut ys (picked.set! q.pos (some h.row)) probe anchor then return true
  return false

private def start (r : Plan) (cut : Nat) (probe := false) : Engine Bool :=
  join r cut r.init (Array.replicate r.needs.size none) probe

private def wake (h : Hit) : Engine Unit := do
  let s ← get
  if !s.valid h then return
  for b in (s.exactWatch.find? h.key).toList ++ s.watch.hits h.key do
    for w in b.rev do
      if w.id >= h.id || (← get).retired.contains w.id then continue
      unless (← get).valid h do return
      if !(← tick) then return
      let p := s.uf.key w.rule.needs[w.pos]!
      let some xs := Flow.fit p h.key 0 w.rule.init | continue
      let a := (Array.replicate w.rule.needs.size none).set! w.pos (some h.row)
      if ← join w.rule h.id xs a false w.pos then return

/-- 两个事实同键时只与首行比较。若原定理还要求模型或图表，则照常从上下文填入。 -/
private def identify (k : KeyLaw) (a b : Hit) : Engine Unit := do
  let s ← get
  unless s.valid a && s.valid b && (← tick) do return
  let pool := if s.indexed then s.source else s.source.indexColumns
  unless s.indexed do modify fun d => {d with source := pool, indexed := true}
  let pr ← Transfer.probe do
    let app ← Transfer.App.named k.name
    for i in #[k.left,k.right], row in #[a,b] do
      let x := app.xs[i]!
      Transfer.unify (← inferType x) row.key
      x.mvarId!.assign (← s.uf.move row.row.t row.key row.row.e)
    if (← app.term).hasExprMVar then
      let c : Transfer.Ctx := {pool}
      c.fill app
    app.check
  if let some e := pr then
    trace[chase.detail] "同键识别 {k.name}"
    give (← inferType e) e (max a.row.depth b.row.depth)

def saturate : Engine Unit := do
  launch
  while !(← exhausted) do
    let ev::rest := (← get).todo | break
    modify fun s => {s with todo := rest}
    match ev with
    | .identify k a b => identify k a b
    | .fact h => wake h
    | .rule r i =>
      if !(← get).retired.contains i then discard <| start r i

/-- 按图和源点检查已知的像。只有值域证据和实际图边均命中时才省略开点。 -/
private def hasImage (s : DB) (p : Expr) : Bool := Id.run do
  if !p.isAppOfArity ``And 2 || !p.appFn!.appArg!.isAppOf member then return false
  let a := normAtom p.appArg!
  if !isEdge a || a.appFn!.appArg! != mkBVar 0 || a.appArg!.hasLooseBVars then return false
  let x := a.appFn!.appFn!.appArg!
  if x.hasLooseBVars then return false
  let some y := s.point? (s.uf.root a.appArg!,s.uf.root x,false) | return false
  return s.known.contains (s.uf.key (a.instantiate1 y)) &&
    s.known.contains (s.uf.key (normAtom (p.appFn!.appArg!.instantiate1 y)))

private def pending : Engine (Option Row) := do
  while !(← exhausted) do
    if (← get).ready.isEmpty && !(← get).urgent.isEmpty then
      modify fun s => {s with ready := s.urgent.reverse ++ s.ready, urgent := []}
    if (← get).ready.isEmpty then
      if !(← get).wait.isEmpty then
        modify fun s => {s with ready := s.wait.reverse, wait := []}
      else if !(← get).delayed.isEmpty then
        modify fun s => {s with ready := s.delayed.reverse, delayed := []}
      else break
    let h::rest := (← get).ready | break
    modify fun s => {s with ready := rest}
    if h.depth > (← get).cfg.maxDepth then
      modify fun s => {s with stat := {s.stat with clipped := s.stat.clipped+1}}
      continue
    -- 已知第一条边都不存在时，整个尾段一定没有匹配，毋须重新编译整条存在链。
    if h.t.appArg!.isLambda then
      let q := h.t.appArg!.bindingBody!
      if q.isAppOf ``Exists && h.depth == 0 then return some h
      if q.isAppOfArity ``And 2 then
        let a := normAtom q.appFn!.appArg!
        let d ← get
        if hasImage d q then
          modify fun v => {v with stat := {v.stat with skipped := v.stat.skipped+1}}
          continue
        if (isEdge a || a.isAppOf member) && (d.best (d.uf.key a)).len == 0 then return some h
    -- 已经给出的存在证据即使不用其值，也可直接消去取得正文。
    let some q ← query? h.t | return some h
    if ← start q (← get).clock true then
      modify fun s => {s with stat := {s.stat with skipped := s.stat.skipped+1}}
      continue
    return some h
  return none

/-- 名字只在存在消去的分支中有效。不依赖该名字的证明直接返回。 -/
def withWitness (w : Row) (next : Expr → Expr → Engine (Option Expr)) : Engine (Option Expr) := do
  let s ← get
  if w.depth > s.cfg.maxDepth || s.stat.opened >= s.cfg.maxPoints then return none
  let ty := w.t.appFn!.appArg!
  let pred := w.t.appArg!
  trace[chase.detail] "取像 {w.t}，深度 {w.depth}"
  modify fun d => {d with stat := {d.stat with opened := d.stat.opened+1, depth := max d.stat.depth w.depth}}
  withLocalDeclD `y ty fun y => withLocalDeclD `hy (pred.beta #[y]) fun hy => do
    modify fun s => {s with focus := s.focus.point y}
    give (pred.beta #[y]) hy w.depth
    let some v ← next y hy | return none
    if !v.containsFVar y.fvarId! && !v.containsFVar hy.fvarId! then return some v
    let k ← mkLambdaFVars #[y,hy] v
    return some (mkApp5 (mkConst ``Exists.elim w.t.getAppFn.constLevels!) ty pred (s.motive.getD s.target) w.e k)

/-- 同一载体上的一段连续见证只抽象一次尾部谓词。与逐个消去的作用域相同。 -/
private theorem unpack₈ {α : Sort u} {P : α → α → α → α → α → α → α → α → Prop} {T : Prop}
    (p : ∃ a b c d e f g h, P a b c d e f g h)
    (k : ∀ a b c d e f g h, P a b c d e f g h → T) : T := by
  obtain ⟨a,b,c,d,e,f,g,h,v⟩ := p
  exact k a b c d e f g h v

private def longBlock (t : Expr) : Bool := Id.run do
  let ty := t.appFn!.appArg!
  let mut b := t
  for _ in [:8] do
    if !b.isAppOfArity ``Exists 2 || b.appFn!.appArg! != ty || !b.appArg!.isLambda then return false
    b := b.appArg!.bindingBody!
  return true

private def withBlock (w : Row) (next : Engine (Option Expr)) : Engine (Option Expr) := do
  let ty := w.t.appFn!.appArg!
  let rec go (n : Nat) (t : Expr) (xs : Array Expr) : Engine (Option Expr) := do
    match n with
    | n+1 => withLocalDeclD `y ty fun y => do
      modify fun d => {d with focus := d.focus.point y}
      go n (t.appArg!.beta #[y]) (xs.push y)
    | 0 => withLocalDeclD `h t fun h => do
      give t h w.depth
      let some v ← next | return none
      if !v.containsFVar h.fvarId! && !xs.any (fun x => v.containsFVar x.fvarId!) then return some v
      let k ← mkLambdaFVars (xs.push h) v
      let pred ← mkLambdaFVars xs t
      return some (mkApp5 (mkConst ``unpack₈ w.t.getAppFn.constLevels!) ty pred ((← get).motive.getD (← get).target) w.e k)
  modify fun d => {d with stat := {d.stat with opened := d.stat.opened+8, depth := max d.stat.depth w.depth}}
  go 8 w.t #[]

/-- 新点始终活在 Exists.elim 的局部分支内。不依赖它的结论省去整个消去。 -/
partial def solve : Engine (Option Expr) := do
  saturate
  let s ← get
  if let some p := s.result then return some p
  let next ← if s.stat.opened >= s.cfg.maxPoints then pure none else pending
  let some w := next | do
    if s.later.isEmpty || (← exhausted) then return none
    modify fun a => {a with later := #[]}
    listen s.later
    return ← solve
  if s.stat.opened + 8 ≤ s.cfg.maxPoints && longBlock w.t then return ← withBlock w solve
  withWitness w (fun _ _ => solve)

end YesMetaZFC.Tactic.Chase
