import YesMetaZFC.Tactic.Flow.Index

/-! # 按需求合成证明，必要时在局部消去存在量词 -/
namespace YesMetaZFC.Tactic.Flow
open Lean Meta Elab Tactic

/-- 前向激活、逆向候选和连接行分别计数。定义等价重试至多一次。 -/
structure Run where
  fuel : Nat := 512
  fired : Nat := 0
  expose : Bool := false
  visits : Nat := 0
  joined : Nat := 0
  emitted : Nat := 0
  opened : Nat := 0
  native : Nat := 0
  cache : Std.HashMap Expr Expr := {}
  busy : Std.HashSet Expr := {}
  used : Std.HashSet Expr := {}
  openedBy : Std.HashSet Expr := {}
  checks : Nat := 0

abbrev Search := StateRefT Run TacticM

def tick : Search Bool := do
  let s ← get
  if s.fuel == 0 then return false
  set {s with fuel := s.fuel - 1, visits := s.visits + 1}
  return true

/-- 进入量词或存在消去的内部时，局部解只在当前作用域有效。 -/
def branch (k : Search (Option Expr)) : Search (Option Expr) := do
  let s ← get
  modify fun z => {z with busy := {}}
  try k
  finally modify fun z => {z with cache := s.cache, busy := s.busy, used := s.used, openedBy := s.openedBy}

private def build (r : Rule) (xs : Array Expr) (read : Expr → Search (Option Expr)) :
    Search (Option Expr) := do
  let mut i := 0
  let mut f := r.proof
  for a in r.args do
    match a with
    | .data =>
      f := mkApp f xs[i]!
      i := i+1
    | .need t =>
      let some v ← read (front (t.instantiateRev xs)) | return none
      f := mkApp f v
  f := f.headBeta
  if let some src := r.src? then
    let a := front (src.instantiateRev xs)
    let b := front (r.dst.instantiateRev xs)
    let some h ← read a | return none
    f := if r.side == .mp then mkApp4 (mkConst ``Iff.mp) a b f h
      else mkApp4 (mkConst ``Iff.mpr) b a f h
  return some f

/-- 在一个分支内，从候选最少的参数位置入手。前提齐全时才构造结论。 -/
def advance (p : Pool) : Search Pool := do
  if p.forward.isEmpty || (← get).fired >= 256 then return p
  let mut p := p
  let rules := p.forward.reverse
  for _ in [:3] do
    let n := p.size
    for (pat,r) in rules do
      if (← get).openedBy.contains r.proof then continue
      let bucket := p.facts.best pat
      for f in (bucket.rev.take 12).reverse do
        if (← get).fired >= 256 then return p
        modify fun s => {s with fired := s.fired + 1}
        let some xs := matchArgs r.arity pat f.type | continue
        let t := front (r.dst.instantiateRev xs)
        if p.known.contains t then continue
        let some h ← build r xs (fun a => pure (p.direct a)) | continue
        trace[balance.flow.detail] "推出 {t}"
        p := p.add t h true true (some r.proof)
        if (← get).expose then p := p.expose (← getEnv) t h (some r.proof)
        if r.side == .mp && !t.isAppOf ``And && !t.isAppOf ``Exists && !t.isForall then
          if let some u ← unfoldDefinition? t then
            let u := front u
            if u.isAppOf ``Exists || u.isAppOf ``And then
              let u := p.key u
              if !p.known.contains u then p := p.add u h true true (some r.proof)
            else if (← get).expose then
              let a ← whnf u
              if a.isAppOf ``Exists || a.isAppOf ``And then p := p.add (p.key a) h true true (some r.proof)
        modify fun s => {s with emitted := s.emitted + 1}
    if n == p.size then break
  return p

/-- 数学库提供原配平器与打包器的语法。检索代码只依赖 Lean 本身。 -/
structure Builders where
  balance : Array Term → TacticM Syntax
  pack : Array Term → TacticM Term

/-- 独立的证明引擎只处理点名的定理。把已拆出的投影按表达式传给原配平器，
不把中间项打印成文本再精化，也不引入一串临时局部假设。 -/
private def nativeProof (ops : Builders) (start : Nat) (ts : Array Term) (fs : List Fact) (t : Expr) :
    TacticM (Option Expr) := do
  -- 内层由求解器引入的变量不能遮蔽调用处点名的引理。
  let mut ctx ← getLCtx
  for i in [start:ctx.numIndices] do
    let some v := ctx.getAt? i | continue
    ctx := ctx.setUserName v.fvarId (← mkFreshUserName v.userName)
  withLCtx ctx (← getLocalInstances) <| observing? <| withoutRecover do
    let g ← mkFreshExprSyntheticOpaqueMVar t
    let mut args := ts
    for f in fs.take 24 do
      if !f.type.isForall && !f.type.isAppOf ``Exists && !f.type.isAppOf ``And then
        args := args.push (← Term.exprToSyntax f.proof)
    let tac ← ops.balance args
    let gs ← evalTacticAt tac g.mvarId!
    unless gs.isEmpty do failure
    let v ← instantiateMVars g
    if v.hasExprMVar then failure
    return v

private structure Probe where
  pat : Expr
  inner : Nat
  bag : Bucket Fact
  eqSide? : Option Expr := none

private def Probe.rank (p : Probe) : Nat := if p.eqSide?.isSome then 1 else p.bag.len

/-- 只从当前目标的原子位置收集见证。允许被选对象出现在下一层存在式中。 -/
private partial def probes (env : Option Environment) (p : Pool) (t : Expr) (n : Nat) (acc : List Probe) :
    List Probe := Id.run do
  let t := front t
  if !t.hasLooseBVar n then return acc
  let mut acc := acc
  if t.isAppOfArity ``Eq 3 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    if !b.hasLooseBVars && a.hasLooseBVar n then
      acc := ⟨a,n,{},some b⟩::acc
    if !a.hasLooseBVars && b.hasLooseBVar n then
      acc := ⟨b,n,{},some a⟩::acc
  if t.isAppOfArity ``And 2 then
    let a := probes env p t.appFn!.appArg! n acc
    return probes env p t.appArg! n a
  if t.isAppOfArity ``Exists 2 && t.appArg!.isLambda then
    return probes env p t.appArg!.bindingBody! (n+1) acc
  let b := p.facts.best t
  if b.len > 0 then return ⟨t,n,b,none⟩::acc
  if let some g := env then
    if let some a := shape? g t then return probes none p (p.key a) n acc
    if let some (_,fields) := record? g t then
      return fields.foldl (fun bs a => probes none p (p.key a) n bs) acc
  return acc

/-- 候选行能确定全部参数时，先扫描较小的桶，对其它原子做整键查询。
返回上限作用于筛选后的解，不会把排在桶尾的唯一共同见证提前丢弃。 -/
private def supported (p : Pool) (pat : Expr) (b : Bucket Fact)
    (slots : Array (Option Expr)) (guards : Array Expr) : Search (Array (Array Expr)) := do
  let n := (← get).joined + b.len
  if n > 4*p.size + 32 then return #[]
  modify fun s => {s with joined := n}
  let mut out := #[]
  for f in b.rev do
    let some row := fit pat f.type 0 slots | continue
    let some args := row.reverse.mapM id | continue
    unless guards.all (fun t => p.known.contains (front (t.instantiateRev args))) do continue
    if !out.contains args then out := out.push args
    if out.size == 8 then break
  return out

def choose (p : Pool) (pred : Expr) : Search (Array Expr) := do
  let body := if pred.isLambda then pred.bindingBody! else mkApp pred (mkBVar 0)
  let env ← if (← get).expose then pure (some (← getEnv)) else pure none
  let ps := probes env p body 0 []
  let mut out := #[]
  let mut small : Option Probe := none
  for q in ps do
    if q.inner == 0 && q.eqSide?.isNone && small.all (·.rank > q.rank) then small := some q
  if let some s := small then
    if s.rank > 8 then
      let mut gs := #[]
      for q in ps do
        if q.inner == 0 && q.eqSide?.isNone && q.pat != s.pat then gs := gs.push q.pat
        if gs.size == 6 then break
      if !gs.isEmpty then
        let xs ← supported p s.pat s.bag #[none] gs
        out := xs.map (·[0]!)
        if out.size == 8 then return out
  -- 只优先访问最小的非空桶，其余保持书写顺序，不对原子表排序。
  let mut best := 0
  for q in ps do if best == 0 || q.rank < best then best := q.rank
  for q in ps.filter (·.rank == best) ++ ps.filter (·.rank != best) do
    if let some a := q.eqSide? then
      if let some x := matchOuter q.inner q.pat a then
        if !out.contains x then out := out.push x
        if out.size == 8 then return out
    for f in q.bag.rev.take 32 do
      unless ← tick do return out
      let some x := matchOuter q.inner q.pat f.type | continue
      if !out.contains x then out := out.push x
      if out.size == 8 then return out
  return out

/-- 构造数据结构时只从字段约束中读出对象。每个投影若仍有歧义，
先让其它约束收紧它，不尝试各字段候选的笛卡尔积。 -/
private def assembleFields (p : Pool) (ctor : Expr) (xs : Array Expr) :
    Search (Option Expr) := do
  let mut objects := #[]
  let mut fields := #[]
  for x in xs do
    let t ← inferType x
    let proof ← isProp t
    fields := fields.push (proof,t)
    if !proof then objects := objects.push x
  if objects.isEmpty || objects.size == fields.size then return none
  let mut guards := #[]
  for (proof,t) in fields do
    if !proof then continue
    let a := (p.key (front t)).abstract objects
    if a.hasLooseBVars then guards := guards.push a
  let mut slots := Array.replicate objects.size (none : Option Expr)
  for _ in [:2] do
    for a in guards do
      let pat := a.instantiate (slots.mapIdx fun i v => v.getD (mkBVar i))
      if !pat.hasLooseBVars then continue
      let b := p.facts.best pat
      if b.len > 32 then continue
      let mut one := none
      for f in b.rev do
        unless ← tick do return none
        let some row := fit a f.type 0 slots | continue
        if one.isSome && one != some row then
          one := none
          break
        one := some row
      if let some row := one then slots := row
  let some args := slots.reverse.mapM id | return none
  let mut i := 0
  let mut out := ctor
  for (proof,t) in fields do
    let a := p.key ((t.abstract objects).instantiateRev args)
    if proof then
      let some h := p.direct a | return none
      out := mkApp out h
    else
      let x := args[i]!
      unless ← isDefEq (← inferType x) a do return none
      out := mkApp out x
      i := i+1
  return some out

private def dataWitness (p : Pool) (α : Expr) : Search (Option Expr) := do
  let .const n us := α.getAppFn | return none
  let env ← getEnv
  unless isStructure env n do return none
  let some (.inductInfo d) := env.find? n | return none
  if d.isRec || d.numIndices != 0 || d.type.getForallBody.isProp ||
      d.numParams != α.getAppNumArgs then return none
  let c := getStructureCtor env n
  let ctor := mkAppN (mkConst c.name us) α.getAppArgs
  forallTelescope (← inferType ctor) fun xs _ => assembleFields p ctor xs

/-- 仅计算刚装配的记录的投影，保持其它参数原样。 -/
private def reduceFields (env : Environment) (x t : Expr) : Expr :=
  let args := x.getAppArgs
  let ctor := x.getAppFn.constName!
  t.replace fun u => do
    if !u.isApp || u.appArg! != x then none
    else
      let info ← env.getProjectionFnInfo? (← u.getAppFn.constName?)
      guard (info.ctorName == ctor && u.getAppNumArgs == info.numParams + 1)
      args[info.numParams + info.i]?

/-- 用两个索引桶作半连接。同一键保留一个左端证据，右端只扫描一遍，
每次返回的候选数有固定上界，不产生笛卡尔积。 -/
private def paired (p : Pool) (j : Join) (xs : Array (Option Expr)) (vals : Array Expr) :
    Search (Array (Array Expr)) := do
  let l := p.facts.best (j.left.instantiate vals)
  let r := p.facts.best (j.right.instantiate vals)
  if l.len == 0 || r.len == 0 then return #[]
  let (a,b,u,v) := if l.len <= r.len then (l,r,j.left,j.right) else (r,l,j.right,j.left)
  let mut complete := true
  for i in [:xs.size] do
    if xs[i]!.isNone && !u.hasLooseBVar i then complete := false
  if complete then return ← supported p u a xs #[v]
  let n := (← get).joined + l.len + r.len
  if n > 4*p.size + 32 then return #[]
  modify fun s => {s with joined := n}
  let key := fun (row : Array (Option Expr)) => j.cols.map fun i => row[i]!.get!
  let mut rows : PersistentHashMap (Array Expr) (Array (Option Expr)) := {}
  for f in a.rev do
    let some row := fit u f.type 0 xs | continue
    rows := rows.insert (key row) row
  let mut out := #[]
  for f in b.rev do
    let some row := fit v f.type 0 xs | continue
    let some left := rows.find? (key row) | continue
    let some full := fit v f.type 0 left | continue
    let some args := full.reverse.mapM id | continue
    out := out.push args
    if out.size == 8 then break
  return out

/-- 路径按由少到多的隐藏参数分成直接匹配、单前提补齐和双前提半连接。 -/
def bindings (p : Pool) (w : Route) (t : Expr) : Search (Array (Array Expr)) := do
  if w.anchors.isEmpty && w.join?.isNone then
    return (matchArgs w.rule.arity w.pat t).toArray
  let some partials := fit w.pat t 0 (Array.replicate w.rule.arity none) | return #[]
  let vals := partials.mapIdx fun i x => x.getD (mkBVar i)
  if let some j := w.join? then
    if w.anchors.isEmpty || (p.facts.best (j.left.instantiate vals)).len > 16 then
      let xs ← paired p j partials vals
      if !xs.isEmpty || w.anchors.isEmpty then return xs
  let mut best : Option (Expr × Bucket Fact) := none
  for a in w.anchors do
    let b := p.facts.best (a.instantiate vals)
    if b.len > 0 && best.all (fun (_,c) => b.len < c.len) then best := some (a,b)
  let some (a,b) := best | return #[]
  let mut out := #[]
  for f in b.rev.take 24 do
    unless ← tick do break
    let some xs := fit a f.type 0 partials | continue
    let some args := xs.reverse.mapM id | continue
    out := out.push args
  return out

/-- 在存在式内部只取所需分量时，直接合成 Exists.imp，保留原见证。 -/
private def project (w : Route) (xs : Array Expr) (t v : Expr) : Expr := Id.run do
  if w.path.isEmpty then return v
  let under := w.rule.dst.isAppOf ``Exists
  let mut e := if under then mkBVar 0 else v
  for i in w.path.reverse do e := mkProj ``And i e
  if !under then return e
  let src := w.rule.dst.instantiateRev xs
  let pred := src.appArg!
  let α := src.appFn!.appArg!
  let k := mkLambda `x .default α (mkLambda `h .default (pred.beta #[mkBVar 0]) e)
  return mkApp5 (mkConst ``Exists.imp src.getAppFn.constLevels!) α pred t.appArg! k v

/-- 只给已经定形的目标做常数次定义等价比较，不向目标写入元变量。 -/
private def nearby (p : Pool) (t : Expr) : Search (Option Expr) := do
  if t.isForall && !t.hasMVar then
    for f in (p.quantified.findD t.getForallArity []).take 6 do
      if (← get).checks >= 12 then break
      modify fun s => {s with checks := s.checks+1}
      if ← withNewMCtxDepth <| isDefEq f.type t then return some f.proof
    return none
  if t.hasMVar || !t.isApp || t.isAppOf ``Exists || t.isAppOf ``And || t.isAppOf ``Iff then return none
  if (← get).checks >= 12 then return none
  let a ← whnf t
  if let some e := p.known.find? (p.key a) then return some e
  if t.isAppOfArity ``Eq 3 then
    let x ← whnf t.appFn!.appArg!
    let y ← whnf t.appArg!
    if x == y then return some (← mkEqRefl x)
    if x.isApp && y.isApp && x.appFn! == y.appFn! then
      let u ← mkEq x.appArg! y.appArg!
      if let some h := p.known.find? u then return some (← mkCongrArg x.appFn! h)
    let u ← mkEq t.appArg! t.appFn!.appArg!
    if let some h := p.known.find? u then return some (← mkEqSymm h)
  let b := p.facts.all.findD (head t) {}
  for f in b.rev.take 4 do
    if (← get).checks >= 12 then break
    modify fun s => {s with checks := s.checks+1}
    if ← withNewMCtxDepth <| isDefEq f.type t then return some f.proof
  return none

/-- 只读取显式引理的结论头。首轮不把合取等中间目标交给只会给出等式的引理。
读不出常量头时保留原配平器的通用行为。 -/
private def resultHeads (ts : Array Term) : TacticM (Array Name) := do
  let mut ns := #[]
  for s in ts do
    let h := if s.raw.isOfKind ``Parser.Term.app then s.raw[0] else s.raw
    if !h.isIdent then return #[]
    let some f ← Term.resolveId? h (withInfo := false) | return #[]
    let t ← instantiateMVars (← inferType f)
    let some n := (front t.getForallBody).getAppFn.constName? | return #[]
    ns := ns.push n
  return ns

structure Config where
  ops : Builders
  lemmas : Array Term
  start : Nat := 0
  heads : Array Name := #[]
  depth : Nat := 22
  calls : Nat := 4

/-- 利用仓库的依赖参数打包器。只在根部或量词边界处理完整构造链，
把已经推得的表达式直接传给精化器，避免重复对每一层操作。 -/
private def packResult (ops : Builders) (t e : Expr) : TacticM Expr := do
  let mut args := #[]
  let mut ex := 0
  let mut v := e
  while v.isAppOfArity ``Exists.intro 4 || v.isAppOfArity ``And.intro 4 do
    if v.isAppOf ``Exists.intro then ex := ex + 1
    args := args.push v.appFn!.appArg!
    v := v.appArg!
  if ex < 2 && args.size < 4 then return e
  let q ← observing? <| withoutRecover do
    let us ← (args.push v).mapM fun a => Term.exprToSyntax a
    let h ← elabTermEnsuringType (← ops.pack us) t
    let h ← instantiateMVars h
    if h.hasExprMVar || h.hasSorry then failure
    return h
  return q.getD e

/-- 连续存在消去的目标在抽象外层变量之后会反复移位。
在抽象外层变量之前绑定共同目标，消去次数不改变该命题的表示大小。 -/
private def shareResult (e : Expr) : MetaM Expr := do
  unless e.isAppOfArity ``Exists.elim 5 do return e
  let t := e.appFn!.appFn!.appArg!
  unless t.hasFVar && t.isApp do return e
  let inner := e.appArg!.getLambdaBody
  unless inner.isAppOfArity ``Exists.elim 5 && inner.appFn!.appFn!.appArg! == t do return e
  withLetDecl `T (mkSort .zero) t fun x => do
    let body := e.replace fun u => if u == t then some x else none
    mkLetFVars #[x] body

/-- 原子先沿结论查表。构造见证、合取、使用显式引理或再次尝试时才做前向推理。 -/
private def prepare (c : Config) (p : Pool) (t : Expr) : Search Pool := do
  if t.isForall || p.known.contains t then return p
  if c.lemmas.isEmpty && !t.isAppOf ``Exists && !t.isAppOf ``And then
    let s ← get
    if !s.expose || p.inputs.any (fun f => !s.used.contains f.type) then return p
  advance p

/-- 逐点目标的末项要求比较所有候选。若同一组引理已经能给出带界的值，
让原配平器先取这对证据，再在所选值的局部作用域里证明末项。 -/
private def bounded? (t : Expr) : Option Expr := do
  guard (t.isAppOfArity ``Exists 2 && t.appArg!.isLambda)
  let b := front t.appArg!.bindingBody!
  guard (b.isAppOfArity ``And 2)
  let c := front b.appArg!
  guard (c.isAppOfArity ``And 2 && c.appArg!.isForall)
  let a := mkApp2 (mkConst ``And) b.appFn!.appArg! (front c.appFn!.appArg!)
  return mkApp t.appFn! (mkLambda t.appArg!.bindingName! .default t.appFn!.appArg! a)

/-- 仅凭合取和存在消去，不能凭空得到相等。无等式结论规则时检查证据的
正位置，跳过无关的拆取；函数与否定中的等号不能当作现成等式。 -/
private partial def mayGiveEq (env : Environment) (t : Expr) (n : Nat) : Bool := Id.run do
  let t := front t
  if t.isAppOf ``Eq then return true
  if t.isAppOfArity ``And 2 then
    return mayGiveEq env t.appFn!.appArg! n || mayGiveEq env t.appArg! n
  if t.isAppOfArity ``Exists 2 && t.appArg!.isLambda then
    return mayGiveEq env t.appArg!.bindingBody! n
  if n == 0 || t.isForall then return false
  if let some u := shape? env t then return mayGiveEq env u (n-1)
  return t.getAppFn.isBVar

mutual
  partial def solve (c : Config) (p : Pool) (t : Expr) (d : Nat) : Search (Option Expr) := do
    let t := front t
    if let some e := p.known.find? t then return some e
    let s ← get
    if let some e := s.cache[t]? then return some e
    if d == 0 || s.busy.contains t || !(← tick) then return none
    modify fun z => {z with busy := z.busy.insert t}
    trace[balance.flow.detail] "请求 {d} {t}"
    let answer ← plan c p t (d-1)
    modify fun z => {z with
      busy := z.busy.erase t
      cache := match answer with | none => z.cache | some e => z.cache.insert t e}
    return answer

  partial def plan (c : Config) (p : Pool) (t : Expr) (d : Nat) : Search (Option Expr) := do
    if t.isAppOfArity ``Eq 3 && t.appArg! == t.appFn!.appArg! then
      return some (← mkEqRefl t.appArg!)
    if t.isForall then
      let v ← forallTelescope t fun xs b => branch do
        let mut q := p
        for x in xs do
          let a ← inferType x
          q := q.add a x true
          if (← get).expose && !a.isForall then q := q.expose (← getEnv) a x none
        let some e ← solve c (← prepare c q b) b d | return none
        return some (← mkLambdaFVars xs (← shareResult (← packResult c.ops b e)) (etaReduce := true))
      if v.isSome then return v
    -- 先以已有证据试配。若要拆开旧的存在证据，在共同父目标处只拆一次，
    -- 不让一次错误的见证猜测耗尽全部预算。
    let fixed := {p with inputs := []}
    for bs in p.routes.hits t do
      for w in bs.rev do
        unless ← tick do return none
        for xs in ← bindings p w t do
          let some v ← build w.rule xs (fun a => solve c fixed a d) | continue
          return some (project w xs t v)
    if t.isAppOfArity ``And 2 || t.isAppOfArity ``Iff 2 then
      let a := t.appFn!.appArg!
      let b := t.appArg!
      let conj := t.isAppOf ``And
      let lhs := if conj then a else mkForall `h .default a b
      let rhs := if conj then b else mkForall `h .default b a
      if let some l ← solve c fixed lhs d then
        if let some r ← solve c fixed rhs d then
          return some (mkApp4 (mkConst (if conj then ``And.intro else ``Iff.intro)) a b l r)
    else if t.isAppOfArity ``Exists 2 then
      let pred := t.appArg!
      let α := t.appFn!.appArg!
      if c.heads.contains ``Exists && (← get).native < c.calls then
        if let some b := bounded? t then
          modify fun s => {s with native := s.native + 1}
          if let some h ← nativeProof c.ops c.start c.lemmas p.extra b then
            trace[balance.flow.detail] "配平给出带界的值 {h}"
            let v ← branch do
              withLocalDeclD `y α fun x => withLocalDeclD `hy (b.appArg!.beta #[x]) fun hx => do
                let q := p.add (← inferType hx) hx true
                let some a ← solve c q (pred.beta #[x]) d | return none
                let k ← mkLambdaFVars #[x,hx] a (etaReduce := true)
                return some (mkApp5 (mkConst ``Exists.imp t.getAppFn.constLevels!) α b.appArg! pred k h)
            if v.isSome then return v
      for x in ← choose p pred do
        if let some v ← solve c fixed (pred.beta #[x]) d then
          return some (mkApp4 (mkConst ``Exists.intro t.getAppFn.constLevels!) α pred x v)
      if (← get).expose then
        if let some x ← dataWitness p α then
          let env ← getEnv
          let a := front (pred.beta #[x])
          let b := reduceFields env x ((namedBody? env a).getD a)
          trace[balance.flow.detail] "按字段构造 {x}，核对 {b}"
          if let some v ← solve c fixed (p.key b) d then
            return some (mkApp4 (mkConst ``Exists.intro t.getAppFn.constLevels!) α pred x v)
    if (← get).expose then
      if let some v ← nearby p t then return some v
      if let some u := shape? (← getEnv) t then
        if let some v ← solve c fixed (p.key u) d then return some v
      if let some (ctor,fields) := record? (← getEnv) t then
        let mut args := #[]
        for a in fields do
          unless ← isProp a do break
          let some v ← solve c fixed (p.key a) d | break
          args := args.push v
        if args.size == fields.size then return some (mkAppN ctor args)
    if !c.lemmas.isEmpty && (← get).native < c.calls &&
        (c.heads.isEmpty || t.getAppFn.constName?.any c.heads.contains || (← get).expose) then
      trace[balance.flow.detail] "交给原配平器 {t}"
      modify fun s => {s with native := s.native + 1}
      if let some h ← nativeProof c.ops c.start c.lemmas p.extra t then return some h
    let eqOnly := t.isAppOf ``Eq && c.lemmas.isEmpty && (p.routes.hits t).isEmpty
    for f in p.inputs do
      if (← get).used.contains f.type then continue
      if eqOnly && !mayGiveEq (← getEnv) f.type 2 then continue
      unless ← tick do return none
      let v ← branch do
        modify fun s => {s with
          used := s.used.insert f.type
          opened := s.opened + 1
          openedBy := if let some a := f.origin? then s.openedBy.insert a else s.openedBy}
        let pred := f.type.appArg!
        let α := f.type.appFn!.appArg!
        let name := if pred.isLambda then pred.bindingName! else `x
        withLocalDeclD name α fun x => withLocalDeclD `hx (pred.beta #[x]) fun hx => do
          trace[balance.flow.detail] "引入 {x} 与 {← inferType hx}"
          let a ← inferType hx
          let mut q := p.add a hx true
          if (← get).expose then q := q.expose (← getEnv) a hx none
          if a.isApp && !a.isAppOf ``And && !a.isAppOf ``Exists && !a.isAppOf ``Eq then
            if let some b ← unfoldDefinition? a then
              let b := front b
              if (b.isAppOf ``And || b.isAppOf ``Exists) && !q.known.contains (q.key b) then
                q := q.add (q.key b) hx true
          let some ans ← solve c (← prepare c q t) t d | return none
          if !ans.containsFVar x.fvarId! && !ans.containsFVar hx.fvarId! then return some ans
          -- 见证原封不动地返回时直接映射其性质，省去一次消去再重建。
          if ans.isAppOfArity ``Exists.intro 4 && ans.appFn!.appArg! == x then
            let out := ans.appFn!.appFn!.appArg!
            if !out.containsFVar x.fvarId! && !out.containsFVar hx.fvarId! then
              let k ← mkLambdaFVars #[x,hx] ans.appArg! (etaReduce := true)
              return some (mkApp5 (mkConst ``Exists.imp f.type.getAppFn.constLevels!) α pred out k f.proof)
          let k ← mkLambdaFVars #[x,hx] (← packResult c.ops t ans) (etaReduce := true)
          return some (mkApp5 (mkConst ``Exists.elim f.type.getAppFn.constLevels!) α pred t f.proof k)
      if v.isSome then return v
    return none
end

private def attempt (c : Config) (p : Pool) (t : Expr) (expose := false) :
    TacticM (Option Expr × Run) := do
  let t := p.key t
  let job : Search (Option Expr) := do solve c (← prepare c p t) t c.depth
  let (ans,r) ← job.run {expose}
  let some e := ans | return (none,r)
  let e ← shareResult (← packResult c.ops t e)
  -- 搜索时展开过的环境和集合别名在最终证明里折回局部变量。
  let e := if p.hasNames then e.replace fun u =>
    if u.isApp && !u.hasLooseBVars then p.aliases.find? u else none
    else e
  trace[balance.flow.detail] "给出 {e}"
  return (some e,r)

/-- 首次只按原式求解。再试时增加已经核对的定义等价和有限层命名性质。
两轮分别限制前向激活和逆向搜索，避免大量无关蕴含耗尽目标的候选数。 -/
def searchWith (ops : Builders) (p : Pool) (ts : Array Term) (t : Expr) : TacticM (Option Expr × Run) := withNewMCtxDepth do
  let c : Config := {ops, lemmas := ts, start := (← getLCtx).numIndices, heads := ← resultHeads ts}
  let (ans,r) ← attempt c p t
  if ans.isSome then return (ans,r)
  let mut q := (← p.aligned? t).getD p
  let env ← getEnv
  q := q.namedForalls env
  for f in p.sources do q := q.expose env (q.key f.type) f.proof none
  let (ans,s) ← attempt {c with calls := c.calls - r.native} q t true
  return (ans,{s with
    fired := r.fired + s.fired
    visits := r.visits + s.visits
    joined := r.joined + s.joined
    emitted := r.emitted + s.emitted
    opened := r.opened + s.opened
    native := r.native + s.native})

end YesMetaZFC.Tactic.Flow
