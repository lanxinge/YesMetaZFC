import Lean.Elab.Tactic.ElabTerm
import Lean.Elab.App
import Lean.Meta.AbstractMVars
import Lean.Meta.Tactic.TryThis

/-! # 局部证据的双向索引

事实按谓词和固定参数建表。结论可以直接确定对象，也可以借助一条前提或两条前提的公共列。
遇到未定参数不枚举其笛卡尔积。所有索引的寿命止于当前证明分支。 -/

namespace YesMetaZFC.Tactic.Flow
open Lean Meta Elab Tactic

initialize registerTraceClass `balance.flow
initialize registerTraceClass `balance.flow.detail

def front (t : Expr) : Expr :=
  let t := t.consumeMData
  if t.getAppFn.isLet then t.getAppFn.betaRev t.getAppRevArgs (useZeta := true)
  else t.headBeta.consumeMData

/-- 一次匹配中的槽按反向 de Bruijn 下标保存。穿越量词时不许捕获内层变量。 -/
partial def fit (p a : Expr) (d : Nat) (xs : Array (Option Expr)) :
    Option (Array (Option Expr)) := do
  let p := p.consumeMData
  let a := a.consumeMData
  if !p.hasLooseBVars then
    guard (p == a)
    return xs
  match p,a with
  | .bvar i, _ =>
    if i < d then
      guard (p == a)
      return xs
    let i := i - d
    guard (i < xs.size)
    if a.hasLooseBVars then
      for j in [:d] do guard (!a.hasLooseBVar j)
    let v := a.lowerLooseBVars d d
    if let some e := xs[i]! then
      guard (e == v)
      return xs
    return xs.set! i (some v)
  | .app f x, .app g y => fit x y d (← fit f g d xs)
  | .proj s i x, .proj t j y =>
    guard (s == t && i == j)
    fit x y d xs
  | .lam _ t b _, .lam _ u c _ | .forallE _ t b _, .forallE _ u c _ =>
    fit b c (d+1) (← fit t u d xs)
  | _,_ => none

def matchArgs (n : Nat) (p a : Expr) : Option (Array Expr) := do
  let xs ← fit p a 0 (Array.replicate n none)
  xs.reverse.mapM id

def matchOuter (n : Nat) (p a : Expr) : Option Expr := do
  let xs ← fit p a 0 (Array.replicate (n+1) none)
  xs[n]!

structure Fact where
  type : Expr
  proof : Expr
  origin? : Option Expr := none
  deriving Inhabited

/-- `args` 中的对象位置按原定理的顺序取用，证明位置由需求驱动。 -/
inductive Slot where
  | data
  | need (type : Expr)
  deriving Inhabited

inductive Dir where
  | use | mp | mpr
  deriving BEq, Inhabited

structure Rule where
  proof : Expr
  args : Array Slot
  arity : Nat
  side : Dir
  src? : Option Expr
  dst : Expr
  deriving Inhabited

structure Join where
  left : Expr
  right : Expr
  cols : Array Nat
  deriving Inhabited

structure Route where
  rule : Rule
  pat : Expr
  path : List Nat
  anchors : Array Expr
  join? : Option Join := none
  deriving Inhabited

abbrev Head := Expr × Nat
abbrev Key := Head × Nat × Expr

def head (t : Expr) : Head :=
  let h := t.getAppFn.consumeMData
  (if h.isForall then mkSort .zero else h, t.getAppNumArgs)

structure Bucket (α : Type) where
  len : Nat := 0
  rev : List α := []

def Bucket.put (b : Bucket α) (v : α) : Bucket α := ⟨b.len+1, v::b.rev⟩

structure Table (α : Type) where
  all : PersistentHashMap Head (Bucket α) := {}
  atArg : PersistentHashMap Key (Bucket α) := {}

/-- 事实在所有实参位置登记，规则只在最靠后的固定参数处登记。
这样同一关系的不同编码或图对象不必两两比较。 -/
def Table.add (m : Table α) (t : Expr) (v : α) (single := false) : Table α := Id.run do
  let k := head t
  let mut pos := m.atArg
  let mut i := 0
  let mut u := t
  while u.isApp do
    let a := u.appArg!.consumeMData
    if !a.hasLooseBVars then
      pos := pos.alter (k,i,a) fun b => some ((b.getD {}).put v)
      if single then return {m with atArg := pos}
    i := i+1
    u := u.appFn!
  return ⟨m.all.alter k (fun b => some ((b.getD {}).put v)),pos⟩

def Table.best (m : Table α) (pat : Expr) : Bucket α := Id.run do
  let k := head pat
  let mut b := (m.all.find? k).getD {}
  let mut u := pat
  let mut i := 0
  while u.isApp && b.len != 0 do
    let a := u.appArg!.consumeMData
    if !a.hasLooseBVars && !a.hasMVar then
      let c := (m.atArg.find? (k,i,a)).getD {}
      if c.len < b.len then b := c
    i := i+1
    u := u.appFn!
  return b

def Table.hits (m : Table α) (t : Expr) : List (Bucket α) := Id.run do
  let k := head t
  let mut bs := (m.all.find? k).toList
  let mut u := t
  let mut i := 0
  while u.isApp do
    if let some b := m.atArg.find? (k,i,u.appArg!.consumeMData) then bs := b::bs
    i := i+1
    u := u.appFn!
  return bs

structure Pool where
  known : PersistentHashMap Expr Expr := {}
  names : PersistentHashMap FVarId Expr := {}
  aliases : PersistentHashMap Expr Expr := {}
  hasNames : Bool := false
  links : PersistentHashMap Expr Expr := {}
  linked : Bool := false
  sources : Array Fact := #[]
  rows : List Fact := []
  quantified : PersistentHashMap Nat (List Fact) := {}
  facts : Table Fact := {}
  routes : Table Route := {}
  forward : List (Expr × Rule) := []
  inputs : List Fact := []
  extra : List Fact := []
  size : Nat := 0

private def representative (links : PersistentHashMap Expr Expr) (a : Expr) : Expr := Id.run do
  let mut v := a
  for _ in [:16] do
    let some b := links.find? v | break
    v := b
  return v

/-- 仅压缩可定义的局部别名，按实际局部变量标识符查找，不按字符串猜测。 -/
def Pool.key (p : Pool) (t : Expr) : Expr :=
  let t := if !p.hasNames || !t.hasFVar then t else
    t.replace fun x => if x.isFVar then p.names.find? x.fvarId! else none
  if !p.linked then t else t.replace fun x => if x.isApp && p.links.contains x then some (representative p.links x) else none

private def Pool.registerFact (p : Pool) (f : Fact) : Pool :=
  { p with known := p.known.insert f.type f.proof, size := p.size + 1, rows := f::p.rows }

private def Pool.addColumns (p : Pool) (f : Fact) : Pool :=
  if f.type.isForall then
    { p with quantified := p.quantified.alter f.type.getForallArity fun fs => some (f::fs.getD []) }
  else { p with facts := p.facts.add f.type f }

/-- 若事先只建立完整命题表，就在第一次需要按参数查找时补齐列索引。 -/
def Pool.indexColumns (p : Pool) : Pool :=
  p.rows.reverse.foldl Pool.addColumns {p with facts := {}, quantified := {}}

/-- 所有局部命题都可以原样使用。只有指定的证据和当前分支新引入的假设可被消去。 -/
partial def Pool.add (p : Pool) (t e : Expr) (active := false) (expose := true)
    (origin? : Option Expr := none) : Pool := Id.run do
  let t := front t
  let fresh := !p.known.contains t
  if !fresh && !active then return p
  let f : Fact := ⟨t,e,origin?⟩
  let mut p := p
  if fresh then
    p := (p.registerFact f).addColumns f
    if !e.isFVar then p := {p with extra := f::p.extra}
  if active && t.isAppOfArity ``Exists 2 then p := {p with inputs := f::p.inputs}
  if expose && t.isAppOfArity ``And 2 then
    p := p.add t.appFn!.appArg! (mkProj ``And 0 e) active true origin?
    p := p.add t.appArg! (mkProj ``And 1 e) active true origin?
  return p

def determines (n : Nat) (t : Expr) : Bool := Id.run do
  for i in [:n] do if !t.hasLooseBVar i then return false
  return true

private partial def atoms (a : Expr) (ts : Array Expr) : Array Expr := Id.run do
  let a := front a
  if a.isAppOfArity ``And 2 then return atoms a.appArg! (atoms a.appFn!.appArg! ts)
  if a.isForall || a.getAppFn.hasLooseBVars then return ts
  return ts.push a

/-- 例如单值性 ∀ x y z, R x y → R x z → y = z，等式只确定两个输出。
把已知输出代回，再由一条边读出输入，无需枚举所有见证对。 -/
private def anchors (n : Nat) (t : Expr) (as : Array Expr) : Array Expr :=
  as.filter fun a => Id.run do
    for i in [:n] do
      if !t.hasLooseBVar i && !a.hasLooseBVar i then return false
    return true

/-- 结论之外的公共对象给出连接键。以最后两条含变量的前提为先，
只接受能够共同补齐剩余参数的一对，不递归枚举连接次序。 -/
private def joinPlan (n : Nat) (t : Expr) (as : Array Expr) : Option Join := Id.run do
  let scan := (as.toList.reverse.filter (·.hasLooseBVars)).take 6
  for a in scan, j in [:scan.length] do
    for b in scan.drop (j+1) do
      let mut cols := #[]
      let mut ok := true
      for i in [:n] do
        if t.hasLooseBVar i then continue
        let l := a.hasLooseBVar i
        let r := b.hasLooseBVar i
        if !l && !r then
          ok := false
          break
        if l && r then cols := cols.push i
      if ok && !cols.isEmpty then return some ⟨a,b,cols⟩
  return none

private partial def registerPath (t : Expr) (r : Rule) (as : Array Expr) (path : List Nat)
    (tbl : Table Route) : Table Route := Id.run do
  let t := front t
  let mut tbl := tbl
  if !t.getAppFn.hasLooseBVars then
    if determines r.arity t then tbl := tbl.add t ⟨r,t,path,#[],none⟩ true
    else
      let cs := anchors r.arity t as
      let pair := joinPlan r.arity t as
      if !cs.isEmpty || pair.isSome then tbl := tbl.add t ⟨r,t,path,cs,pair⟩ true
  if t.isAppOfArity ``Exists 2 && r.dst.isAppOf ``Exists && t.appArg!.isLambda then
    let pred := t.appArg!
    let body := front pred.bindingBody!
    if body.isAppOfArity ``And 2 then
      for a in [body.appFn!.appArg!,body.appArg!], i in [0:2] do
        let q := mkLambda pred.bindingName! .default pred.bindingDomain! a
        tbl := registerPath (mkApp t.appFn! q) r as (i::path) tbl
  if t.isAppOfArity ``And 2 then
    tbl := registerPath t.appFn!.appArg! r as (0::path) tbl
    tbl := registerPath t.appArg! r as (1::path) tbl
  return tbl

def Pool.rule (p : Pool) (r : Rule) : Pool := Id.run do
  let mut as := #[]
  if let some t := r.src? then as := atoms t as
  for a in r.args do if let .need t := a then as := atoms t as
  let p := {p with routes := registerPath r.dst r as [] p.routes}
  for a in as do
    if determines r.arity a then return {p with forward := (a,r)::p.forward}
  return p

/-- 不为复合前提提前构造所有可能的组合，只拼接当前已经确定的项。 -/
partial def Pool.direct (p : Pool) (t : Expr) : Option Expr := do
  let t := front t
  if let some v := p.known.find? t then return v
  guard (t.isAppOfArity ``And 2)
  let a := t.appFn!.appArg!
  let b := t.appArg!
  return mkApp4 (mkConst ``And.intro) a b (← p.direct a) (← p.direct b)

/-- 关系记号有时经由类型类的投影给出。只约化这一层记号，保留模型本身。 -/
private def notationView (t : Expr) : MetaM Expr := do
  let t := front t
  let some n := t.getAppFn.constName? | return t
  let env ← getEnv
  let some k := env.getProjectionStructureName? n | return t
  unless isClass env k do return t
  return front (← withReducibleAndInstances <| whnf t)

/-- 只有显式列出的函数才可调用。依赖证明参数的高阶接口交给原配平器。 -/
def Pool.compile (p : Pool) (e t : Expr) : MetaM Pool := do
  forallTelescopeReducing t fun xs b => do
    let mut data := #[]
    let mut raw := #[]
    for x in xs do
      let ty ← inferType x
      if ← isProp ty then raw := raw.push (Slot.need ty)
      else
        raw := raw.push .data
        data := data.push x
    let mut slots := #[]
    for s in raw do
      if let .need a := s then
        let a := (p.key (← notationView a)).abstract data
        if xs.any (a.containsFVar ·.fvarId!) then return p
        slots := slots.push (.need a)
      else slots := slots.push s
    let b := front b
    let b ← if b.isAppOfArity ``Iff 2 then do
        pure (mkApp2 (mkConst ``Iff) (← notationView b.appFn!.appArg!) (← notationView b.appArg!))
      else notationView b
    let b := (p.key b).abstract data
    if xs.any (b.containsFVar ·.fvarId!) then return p
    let r : Rule := ⟨e,slots,data.size,.use,none,b⟩
    let p := if xs.isEmpty then p else p.rule r
    if !b.isAppOfArity ``Iff 2 then return p
    let l := front b.appFn!.appArg!
    let h := front b.appArg!
    return (p.rule {r with side := .mp, src? := some l, dst := h}).rule
      {r with side := .mpr, src? := some h, dst := l}

/-- 只接受命题值、无索引、非递归的结构。字段间有依赖时不自行重排。 -/
def record? (env : Environment) (t : Expr) : Option (Expr × Array Expr) := do
  let .const n us := t.getAppFn | none
  guard (n != ``And && n != ``Iff && isStructure env n)
  let some (.inductInfo d) := env.find? n | none
  guard (!d.isRec && d.numIndices == 0 && d.type.getForallBody.isProp)
  let args := t.getAppArgs
  guard (args.size == d.numParams)
  let c := getStructureCtor env n
  let mut f := c.type.instantiateLevelParams c.levelParams us
  for _ in args do f := f.bindingBody!
  let mut vs := #[]
  for i in [:c.numFields] do
    let .forallE _ a b _ := f | none
    guard (!b.hasLooseBVar 0)
    vs := vs.push ((a.lowerLooseBVars i i).instantiateRev args)
    f := b
  return (mkAppN (mkConst c.name us) args,vs)

/-- 只在显式给定的读法处打开定义，不在整个局部上下文上做归约。 -/
def Pool.source (p : Pool) (e t : Expr) : MetaM Pool := do
  let t := front t
  let t := p.key t
  let mut p := p.add t e true
  if t.isForall || t.isAppOfArity ``Iff 2 then return ← p.compile e t
  if t.isAppOf ``And || t.isAppOf ``Exists || t.isAppOf ``Eq || t.isAppOf ``Or then return p
  if let some (_,fields) := record? (← getEnv) t then
    for a in fields, i in [:fields.size] do
      unless ← isProp a do continue
      let v := mkProj t.getAppFn.constName! i e
      p := p.add a v true
      if a.isForall || a.isAppOf ``Iff then p ← p.compile v a
    return p
  if let some u ← unfoldDefinition? t then
    let u := p.key (front u)
    if u.isForall || u.isAppOf ``Iff then
      p := (← (p.add u e true).compile e u)
    else if u.isAppOf ``And || u.isAppOf ``Exists then
      p := p.add u e true
  return p

/-- 在同一局部上下文中为正向实例化和目标配平建立索引。仅在本次调用内保留。 -/
def localIndex (keep : Expr → Bool := fun _ => true) (deferColumns := false) : MetaM Pool := do
  let mut p : Pool := {}
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if let some v := d.value? then
        let v := (← instantiateMVars v).consumeMData
        if (v.isFVar || v.isApp) && !v.hasExprMVar then
          let w := p.key v
          p := {p with names := p.names.insert d.fvarId w, hasNames := true}
          if w.isApp && !p.aliases.contains w then
            p := {p with aliases := p.aliases.insert w d.toExpr}
      let t ← instantiateMVars d.type
      if !t.hasExprMVar then
        let key := p.key t
        if keep key then
          if deferColumns then
            let u := front key
            unless p.known.contains u do p := p.registerFact ⟨u,d.toExpr,none⟩
          else p := p.add key d.toExpr false false
  return p

def index (via : Array Term) : TacticM Pool := do
  let mut p ← localIndex
  for s in via do
    let r ← withNewMCtxDepth do
      let e ← withoutRecover <| elabTermForApply s (mayPostpone := false)
      if e.isMVar || e.hasSorry then throwErrorAt s "需要已经给出的真实证据"
      abstractMVars e
    if !r.paramNames.isEmpty then throwErrorAt s "读法的宇宙未确定，请先给出模型或对象参数"
    let e := r.expr
    let t ← instantiateMVars (← inferType e)
    if t.hasExprMVar || e.hasExprMVar then
      throwErrorAt s "读法含未确定参数，请先将对象固定，或把待配平的引理放在 balance 的第一个方括号中"
    unless ← isProp t do throwErrorAt s "此处需要命题的证据或读法"
    trace[balance.flow.detail] "读入 {e} : {t}"
    p := {p with sources := p.sources.push ⟨t,e,none⟩}
    p ← p.source e t
  return p

/-- 查看定义最外层的存在式和合取，按需保留全称证书。对量词里的模板，不必为
一个试探性的见证分配元变量。不展开定理、递归方程或原子关系。 -/
def shape? (env : Environment) (t : Expr) (all := false) : Option Expr := do
  let .const n us := t.getAppFn | none
  let some (.defnInfo d) := env.find? n | none
  guard (d.levelParams.length == us.length)
  let body := d.value.getLambdaBody
  guard (body.isAppOfArity ``And 2 || body.isAppOfArity ``Exists 2 || (all && body.isForall))
  let v := front ((d.value.instantiateLevelParams d.levelParams us).beta t.getAppArgs)
  guard (v.isAppOfArity ``And 2 || v.isAppOfArity ``Exists 2 || (all && v.isForall))
  return v

/-- 允许命名性质再指向一层同义的命名定义，例如结构上的取值关系。 -/
def namedBody? (env : Environment) (t : Expr) : Option Expr := do
  if let some u := shape? env t then return u
  let .const n us := t.getAppFn | none
  let some (.defnInfo d) := env.find? n | none
  guard (d.value.getLambdaBody.isApp && d.levelParams.length == us.length)
  let u := front ((d.value.instantiateLevelParams d.levelParams us).beta t.getAppArgs)
  shape? env u

/-- 引入的性质允许再含一层命名合取。只有第一层能打开新的存在式。 -/
partial def Pool.expose (p : Pool) (env : Environment) (t e : Expr) (from? : Option Expr)
    (depth := 2) : Pool :=
  let t := front t
  if t.isAppOfArity ``And 2 then
    let q := p.expose env t.appFn!.appArg! (mkProj ``And 0 e) from? depth
    q.expose env t.appArg! (mkProj ``And 1 e) from? depth
  else if let some b := shape? env t true then
    let b := p.key b
    if depth < 2 && b.isAppOf ``Exists then p else
    let q := if p.known.contains b then p else p.add b e true true from?
    if depth > 1 && b.isAppOf ``And then q.expose env b e from? (depth-1) else q
  else p

/-- 局部已给出的全称证书可能使用命名谓词，而目标直接写其正文。
只增加完整类型查找，不自动调用这些全称证书。 -/
def Pool.namedForalls (p : Pool) (env : Environment) : Pool := Id.run do
  let mut q := p
  for f in p.rows do
    let .const n _ := f.type.getAppFn | continue
    let some (.defnInfo d) := env.find? n | continue
    if !d.value.getLambdaBody.isForall then continue
    if let some a := shape? env f.type true then q := q.add (p.key a) f.proof false false
  return q

/-- 提取显式读法和目标中的谓词，不进入任何数据项的内部。 -/
private partial def predicates (t : Expr) (ts : Array Expr) : Array Expr := Id.run do
  let t := front t
  if t.isForall then return predicates t.bindingBody! (predicates t.bindingDomain! ts)
  if t.isAppOfArity ``And 2 || t.isAppOfArity ``Iff 2 then
    return predicates t.appArg! (predicates t.appFn!.appArg! ts)
  if t.isAppOfArity ``Exists 2 && t.appArg!.isLambda then
    return predicates t.appArg!.bindingBody! ts
  if t.getAppNumArgs < 3 || t.getAppFn.hasLooseBVars then return ts
  return ts.push t

/-- 同时抽出末尾的同型参数。例如有序对的左、右坐标与函数图同属对象域。
按声明中的绑定深度比较类型，不需要写死任何模型或谓词名。 -/
private def columns (env : Environment) (t : Expr) : Nat := Id.run do
  let .const n _ := t.getAppFn | return 0
  let some d := env.find? n | return 0
  let mut a := d.type
  let mut last := mkSort .zero
  let mut k := 0
  for _ in [:t.getAppNumArgs] do
    let .forallE _ b u _ := a | return 0
    k := if k > 0 && last.liftLooseBVars 0 1 == b then k+1 else 1
    last := b
    a := u
  return k

private def marks (a t : Expr) (k : Nat) : Array Expr :=
  let args := a.getAppArgs.take 4
  let params := args.flatMap fun z => z.getAppArgs.take 3
  args ++ params ++ ((t.getBoundedAppArgs k).filter fun z => !z.hasLooseBVars)

/-- 仅在第一轮失败后比较谓词本身。同一固定参数与相同的尾部元数只负责召回，
整个偏应用的类型和值都通过定义等价后才可合并。无等价证明时不能跨模型搬运。 -/
def Pool.aligned? (p : Pool) (goal : Expr) : MetaM (Option Pool) := withNewMCtxDepth do
  let mut hot := predicates (p.key goal) #[]
  for f in p.sources do hot := predicates (p.key f.type) hot
  for (a,r) in p.forward do hot := predicates r.dst (predicates a hot)
  let env ← getEnv
  for t in hot do
    if let some body := namedBody? env t then hot := predicates (p.key body) hot
  let mut box : PersistentHashMap (Nat × Expr) (List Expr) := {}
  let mut seen : PersistentHashMap (Nat × Expr × Expr) Unit := {}
  for t in hot do
    let n := columns env t
    if n < 2 || n > 6 then continue
    let a := t.getBoundedAppFn n
    if a.hasLooseBVars || a.hasMVar then continue
    for z in marks a t n do
      if seen.contains (n,z,a) then continue
      seen := seen.insert (n,z,a) ()
      box := box.alter (n,z) fun b => some (a::b.getD [])
  let mut tested : Std.HashSet (Expr × Expr) := {}
  let mut links : PersistentHashMap Expr Expr := {}
  let mut found := false
  for f in p.rows do
    let t := f.type
    if t.isForall || t.getAppNumArgs < 3 || t.hasMVar then continue
    hot := hot.push t
  for t in hot do
    if tested.size >= 16 then break
    let n := columns env t
    if n < 2 || n > 6 then continue
    let a := t.getBoundedAppFn n
    if a.hasLooseBVars || a.hasMVar then continue
    for z in marks a t n do
      for b in (box.findD (n,z) []).take 6 do
        if a == b || tested.contains (a,b) ||
          tested.contains (b,a) || tested.size >= 16 then continue
        tested := tested.insert (a,b)
        unless ← isDefEq (← inferType a) (← inferType b) do continue
        unless ← isDefEq a b do continue
        let a := representative links a
        let b := representative links b
        if a == b then continue
        let (s,u) := if a.getAppNumArgs > b.getAppNumArgs then (a,b) else (b,a)
        trace[balance.flow.detail] "定义等价 {s} = {u}"
        links := links.insert s u
        found := true
  unless found do return none
  let mut q : Pool := {names := p.names, aliases := p.aliases, hasNames := p.hasNames, links, linked := true}
  for f in p.rows.reverse do q := q.add (q.key f.type) f.proof false false
  for f in p.sources do q ← q.source f.proof f.type
  return some q

end YesMetaZFC.Tactic.Flow
