import YesMetaZFC.Tactic.Witness.View

/-!
# 模型内部的见证构造

导入 `YesMetaZFC.Tactic.Witness` 后，在命题证明中使用下列写法。
```lean
obtainₛ D, hD := ⟪x ∈ X | x ∈ B⟫
obtainₛ D, hD := ⟪x ∈ 𝒫(X) | ∀ a ∈ x, a ∈ B⟫
obtainₛ R, hR, edge := ⟪x,y ∈ X | x ∈ y⟫ using I
obtainₛ F, hF, edge := ⟪x ∈ X ↦ y ∈ Y | P(x,y)⟫ using I
obtainₛ A, hA := ⟪x ∈ X ↦ y | P(x,y)⟫
obtainₛ S, hS := ⟪∀ x ∈ X, ∃ y ∈ S, P(x,y)⟫
obtainₛ S, hS, F, hF, edge := ⟪x ∈ X ↦ y | P(x,y)⟫ using I
```
集合名由局部作用域解析，复合对象写作 `⌜e x⌝ₛ`。谓词使用已登记的模型读法，
或由形如 `∀ x y, φ.denote ρ x y ↔ P x y` 的局部等价式提供完整条件。
有序对记号省略方括号时沿用 FlatPairing，`[_]` 允许从关系证据推断解释。
函数图与像集只留下尚未给出的 `total`、`unique`、`bound` 中适用的目标。
`via` 指定分离证据，`via₀` 要求有界性证书。`set_option trace.witness true` 显示选取的依据。
-/

namespace YesMetaZFC.SetTheory.Witness
open Lean Meta Elab Tactic Surface
open Definitional.Project

initialize registerTraceClass `witness

structure RowPart where (size value indexFn equation : Expr)
  deriving Inhabited

structure Rows where
  (size read : Expr)
  parts : Array RowPart
  deriving Inhabited

/-- 构造使用的模型及其对象域。 -/
structure Base where
  m : Expr
  u : Level
  (dom src : Expr)
  rows : Option Rows := none
  free? : Option Expr := none
def Base.app (b : Base) (n : Name) (args : Array Expr) : Expr :=
  mkAppN (mkConst n [b.u]) (#[b.m] ++ args)
def Base.mem (b : Base) (x y : Expr) : Expr :=
  mkApp3 (mkConst ``SetTheory.Structure.mem [b.u]) b.m x y
def Base.ex (b : Base) (x : Name) (p : Expr) : Expr :=
  mkApp2 (mkConst ``Exists [b.u.succ]) b.dom (mkLambda x .default b.dom p)

structure Fact where (val type : Expr)
structure Coding where (conv interp : Expr)

/-- 用关系对象和编码约定作联合索引。两份不同解释不能按声明顺序任选。 -/
structure Pick where
  fst : Coding
  other : Option Expr := none

/-- 同一关系下首次出现不同的约定时，再建立按约定查询的分表。 -/
structure Choices where
  any? : Option Pick := none
  byConv : Std.HashMap Expr Pick := {}
structure Pairs where
  all : Choices := {}
  byRel : Std.HashMap Expr Choices := {}

/-- 局部上下文只遍历一次。名字对应当前可见声明，let 别名按声明次序压缩。 -/
structure Index where
  names : Std.HashMap Name LocalDecl := {}
  roots : Std.HashMap FVarId Expr := {}
  (caps pairs anchors sets rules atomic : Array Fact := #[])

def Index.root (i : Index) (e : Expr) : Expr :=
  let t := e.consumeMData
  if t.isFVar then i.roots[t.fvarId!]?.getD t else t

private def Index.collect (i : Index) (v t : Expr) : Index :=
  match t.getAppFn.constName? with
  | some ``Sep_schema_d | some ``Sep0_schema_d | some ``SetTheory.Structure.Models
  | some ``SetTheory.Extensional => {i with caps := i.caps.push ⟨v,t⟩}
  | some ``OrderedPairConvention.Interpretation => {i with pairs := i.pairs.push ⟨v,t⟩}
  | some ``SetTheory.Structure.IsPowerSetOf | some ``SetTheory.Structure.IsUnionOf
  | some ``SetTheory.Structure.IsUnionOfTwo | some ``SetTheory.Structure.IsSingletonOf =>
    {i with sets := i.sets.push ⟨v,t⟩}
  | some ``SetTheory.Structure.IsFunctionSpace | some ``SetTheory.Structure.IsCartesianProduct =>
    {i with sets := i.sets.push ⟨v,t⟩, anchors := i.anchors.push ⟨v,t⟩}
  | some ``SetTheory.Structure.IsDomainOf | some ``SetTheory.Structure.IsRangeOf =>
    {i with sets := i.sets.push ⟨v,t⟩, anchors := i.anchors.push ⟨v,t⟩}
  | some ``SetTheory.Structure.IsSetFunctionFromTo | some ``SetTheory.Structure.IsSetFunction
  | some ``SetTheory.Structure.IsSetRelationOn | some ``SetTheory.Structure.IsSetRelation
  | some ``SetTheory.Structure.IsSetInjectionFromTo | some ``SetTheory.Structure.IsSetBijectionFromTo
  | some ``SetTheory.Structure.IsSetInjective | some ``SetTheory.Structure.IsSetSurjectiveOnto
  | some ``SetTheory.Structure.PairMember => {i with anchors := i.anchors.push ⟨v,t⟩}
  | some ``SetTheory.Structure.mem | some ``Eq => {i with atomic := i.atomic.push ⟨v,t⟩}
  | _ => if t.isForall then {i with rules := i.rules.push ⟨v,t⟩} else i

private partial def mentions (s : Syntax) (acc : Std.HashSet Name) : Std.HashSet Name :=
  match s with
  | .ident .. => acc.insert s.getId
  | .node _ _ xs => xs.foldl (fun a t => mentions t a) acc
  | _ => acc

/-- 只揭开 reducible 的外层缩写，保留模型和公理体系本身。 -/
partial def expose (t : Expr) : MetaM Expr := do
  let some hd := t.getAppFn.constName? | return t
  if hd == ``SetTheory.Structure.mem || hd == ``SetTheory.Structure.Domain ||
     hd == ``SetTheory.ZF || hd == ``SetTheory.KP || hd == ``SetTheory.ZFC then return t
  unless getReducibilityStatusCore (← getEnv) hd matches .reducible do return t
  let some z ← unfoldDefinition? t | return t
  expose z.consumeMData
def indexCtx (l : LocalContext) (stx : Syntax) : MetaM Index := do
  -- 输入短于声明表时，仅为语法中出现的名字建索引。
  let sparse := l.numIndices > 64 && stx.getRange?.any (fun r => r.stop.byteIdx - r.start.byteIdx < l.numIndices)
  let wanted := if sparse then mentions stx {} else {}
  let mut layer : Array Fact := #[]
  let mut i : Index := {names := Std.HashMap.emptyWithCapacity (if sparse then wanted.size else l.numIndices)}
  for d in l do
    if d.isImplementationDetail then continue
    let nm := d.userName
    let mut roots := i.roots
    if let some v := d.value? then roots := roots.insert d.fvarId (i.root (← instantiateMVars v))
    let names := if sparse && !wanted.contains nm then i.names else i.names.insert nm d
    i := {i with names, roots}
    let t ← if d.type.hasMVar then instantiateMVars d.type else pure d.type
    if t.hasExprMVar then continue
    let t ← expose (i.root t)
    if t.isAppOfArity ``And 2 then layer := layer.push ⟨d.toExpr,t⟩
    else i := i.collect d.toExpr t
  -- 合取按层展开。证明类型相同只取最短投影；解释属于数据，仍保留全部候选。
  let mut seen : Std.HashSet Expr := {}
  while !layer.isEmpty do
    let cur := layer
    layer := #[]
    for ⟨v,raw⟩ in cur do
      let t ← expose raw
      if seen.contains t then continue
      seen := seen.insert t
      if t.isAppOfArity ``And 2 then
        layer := layer.push ⟨mkProj ``And 0 v,i.root t.appFn!.appArg!⟩
        layer := layer.push ⟨mkProj ``And 1 v,i.root t.appArg!⟩
      else i := i.collect v t
  return i

/-- 对确定的对象比较定义相等，不给用户目标里的未定元变量赋值。 -/
def same (a b : Expr) : MetaM Bool := do
  if a == b then return true
  if a.isFVar && b.isFVar then return false
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  if a.hasExprMVar || b.hasExprMVar then return false
  withReducible <| withNewMCtxDepth <| isDefEq a b

def Index.agree (i : Index) (a b : Expr) : MetaM Bool :=
  if a == b then pure true else same (i.root a) (i.root b)
/-- 对显式指定的实参做最后一次定义相等检查。遍历上下文时仍只用快速比较。 -/
private def checkArgument (a b : Expr) : MetaM Bool := do
  if a == b then return true
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  if a.hasExprMVar || b.hasExprMVar then return false
  withNewMCtxDepth <| isDefEq a b

def Index.read (i : Index) (s : Syntax) (dom? : Option Expr := none) : TacticM Expr := do
  if s.isIdent then
    if let some d := i.names[s.getId]? then
      if let some t := dom? then
        if d.type != t then
          let ok ← if t.isAppOf ``SetTheory.Structure.Domain &&
              d.type.isAppOf ``SetTheory.Structure.Domain then
              checkArgument d.type.appArg! t.appArg!
            else withNewMCtxDepth <| isDefEq d.type t
          unless ok do throwErrorAt s "该项的类型为 {d.type}，当前构造需要 {t}"
      Term.addTermInfo' s d.toExpr dom?
      return d.toExpr
  let e ← instantiateMVars (← Tactic.elabTermEnsuringType s dom?)
  if e.hasExprMVar then throwErrorAt s "该项仍有未确定的参数"
  return e
/-- 提升或商模型的对象在精化后可能只剩下底层类型。先找出现该对象的成员或图证据，
再与上下文中已给出理论依据的模型核对。不同模型均可用时必须由作者消歧。 -/
private def Index.recoverDomain (i : Index) (s : Syntax) (x type : Expr) : TacticM Expr := do
  let x := i.root x
  let mut found : Option Expr := none
  for (rows,start) in [(i.atomic,1),(i.anchors,3)] do
    for d in rows do
      if start == 1 && !d.type.isAppOf ``SetTheory.Structure.mem then continue
      let a := d.type.getAppArgs
      unless (a.extract start a.size).any (fun y => i.root y == x) do continue
      let m := a[0]!
      if let some model := found then
        unless ← i.agree m model do
          throwErrorAt s "对象见于模型 {model} 和 {m}，请标注为 (对象 : M.Domain)"
      else found := some m
  if found.isNone then
    let mut seen : Std.HashSet Expr := {}
    for d in i.caps do
      let t := d.type
      let m := i.root (if t.isAppOf ``SetTheory.Structure.Models then t.appFn!.appArg! else t.appArg!)
      if seen.contains m then continue
      seen := seen.insert m
      unless ← checkArgument type (← mkAppM ``SetTheory.Structure.Domain #[m]) do continue
      if let some model := found then
        unless ← checkArgument m model do
          throwErrorAt s "对象域同时符合模型 {model} 和 {m}，请标注为 (对象 : M.Domain)"
      else found := some m
  let some m := found | throwErrorAt s "无法由类型 {type} 确定模型，请标注为 (对象 : M.Domain)"
  let dom ← mkAppM ``SetTheory.Structure.Domain #[m]
  unless ← withNewMCtxDepth <| isDefEq type dom do throwErrorAt s "对象类型与模型 {m} 不符"
  return dom

def Index.base (i : Index) (s : Syntax) : TacticM Base := do
  -- 先读显式注记，避免构造子或投影的推断类型抹掉模型身份。
  let hint ← match s with
    | `(($e:term : $T:term)) => do
      let tp ← instantiateMVars (← Term.elabType T)
      pure (some (e.raw,tp))
    | _ => pure none
  let src ← match hint with
    | some (x,t) => i.read x t
    | none => i.read s
  let t ← instantiateMVars (← inferType src)
  let ty ← expose (i.root ((hint.map Prod.snd).getD t))
  let dom ← if ty.isAppOfArity ``SetTheory.Structure.Domain 1 then pure ty
    else i.recoverDomain s src t
  if dom.hasExprMVar then throwErrorAt s "源集合所属的模型尚未确定"
  return ⟨dom.appArg!, dom.getAppFn.constLevels!.head!, dom, src, none, none⟩

structure Facts where (sep sep0 kp zf zfc ext : Option Expr := none)

def Facts.record (f : Facts) (p t : Expr) : Facts :=
  match t.getAppFn.constName? with
  | some ``Sep_schema_d => {f with sep := f.sep <|> some p}
  | some ``Sep0_schema_d => {f with sep0 := f.sep0 <|> some p}
  | some ``SetTheory.Extensional => {f with ext := f.ext <|> some p}
  | some ``SetTheory.Structure.Models =>
    match t.appArg!.constName? with
    | some ``SetTheory.KP => {f with kp := f.kp <|> some p}
    | some ``SetTheory.ZF => {f with zf := f.zf <|> some p}
    | some ``SetTheory.ZFC => {f with zfc := f.zfc <|> some p}
    | _ => f
  | _ => f
def Facts.getZF (f : Facts) (b : Base) : Option Expr :=
  f.zf <|> f.zfc.map (fun h => b.app ``ZFC.models_zf_l #[h])
def Facts.getKP (f : Facts) (b : Base) : Option Expr :=
  f.kp <|> (f.getZF b).map (fun h => b.app ``ZF.modelsKP #[h])
def Facts.getExt (f : Facts) : Option Expr :=
  f.ext <|> (f.kp <|> f.zf <|> f.zfc).map (mkProj ``And 0)
/-- 显式给出的理论证明只核验一次，投影所属的模型可以与局部模型定义相等。 -/
private def Index.fromModels (i : Index) (model v t : Expr) (ref : Syntax) : TacticM Facts := do
  unless t.isAppOfArity ``SetTheory.Structure.Models 2 do throwErrorAt ref "需要模型的理论证据"
  unless ← checkArgument model t.appFn!.appArg! do throwErrorAt ref "该证据所属的模型与 {model} 不符"
  return ({} : Facts).record v (mkApp t.appFn! (← expose (i.root t.appArg!)))

def Index.facts (i : Index) (model : Expr) (via? : Option Term := none) : TacticM Facts := do
  if let some arg := via? then
    let v ← i.read arg
    return ← i.fromModels model v (← expose (← instantiateMVars (← inferType v))) arg
  let m := i.root model
  let mut f : Facts := {}
  let mut cache : Std.HashMap Expr Bool := {}
  for d in i.caps do
    let t := d.type
    let mdl := t.isAppOf ``SetTheory.Structure.Models
    let a := i.root (if mdl then t.appFn!.appArg! else t.appArg!)
    if a != m then
      if a.isFVar && m.isFVar then continue
      if let some ok := cache[a]? then
        unless ok do continue
      else
        let ok ← same a m
        cache := cache.insert a ok
        unless ok do continue
    let t ← if mdl then pure (mkApp t.appFn! (← expose (i.root t.appArg!))) else pure t
    f := f.record d.val t
  return f
def Index.addCode (i : Index) (p : Choices) (c : Coding) : MetaM Choices := do
  let insert (a : Option Pick) : MetaM Pick := do
    let some z := a | return ⟨c,none⟩
    if z.other.isSome || (← i.agree z.fst.interp c.interp) then return z
    return {z with other := some c.interp}
  let cv := i.root c.conv
  let first ← insert p.any?
  if p.byConv.isEmpty && i.root first.fst.conv == cv then return {p with any? := some first}
  let mut map := p.byConv
  if map.isEmpty then
    let some old := p.any? | unreachable!
    map := map.insert (i.root old.fst.conv) old
  return ⟨some first,map.insert cv (← insert map[cv]?)⟩
def Choices.find? (i : Index) (p : Choices) (cv : Option Expr) : Option Pick := do
  let some c := cv | p.any?
  if !p.byConv.isEmpty then return ← p.byConv[c]?
  let z ← p.any?
  guard (i.root z.fst.conv == c)
  return z

def Index.codings (i : Index) (b : Base) : MetaM Pairs := do
  let mut all : Choices := {}
  for d in i.pairs do
    let t := d.type
    if ← i.agree t.appArg! b.m then all ← i.addCode all ⟨t.appFn!.appArg!,d.val⟩
  let mut seen : Std.HashSet Expr := {}
  let mut byRel : Std.HashMap Expr Choices := {}
  for d in i.anchors do
    let t := d.type
    if seen.contains t then continue
    seen := seen.insert t
    let a := t.getAppArgs
    unless ← i.agree a[0]! b.m do continue
    let rel := i.root (if t.isAppOf ``SetTheory.Structure.PairMember ||
        t.isAppOf ``SetTheory.Structure.IsDomainOf || t.isAppOf ``SetTheory.Structure.IsRangeOf
      then a.back! else a[3]!)
    let z := Coding.mk a[1]! a[2]!
    all ← i.addCode all z
    let prior := byRel.getD rel {}
    -- 先释放旧分表的引用，避免同一关系有多种约定时反复复制。
    if !prior.byConv.isEmpty then byRel := byRel.erase rel
    byRel := byRel.insert rel (← i.addCode prior z)
  return ⟨all,byRel⟩

def Index.coding (i : Index) (b : Base) (s : Syntax) : TacticM Coding := do
  let e ← i.read s
  let t ← expose (i.root (← instantiateMVars (← inferType e)))
  unless t.isAppOfArity ``OrderedPairConvention.Interpretation 2 do
    throwErrorAt s "需要有序对解释，此处得到 {t}"
  unless ← checkArgument t.appArg! b.m do
    throwErrorAt s "需要模型 {b.m} 上的有序对解释，此处得到 {t}"
  return ⟨t.appFn!.appArg!,e⟩

def Index.pick (i : Index) (b : Base) (cs : Pairs) (hint : Option Coding) (ref : Syntax)
    (cv rel : Option Expr) : TacticM Coding := do
  if let some a := hint then
    if let some c := cv then
      unless ← i.agree c a.conv do throwErrorAt ref "给出的解释采用 {a.conv}，公式要求 {c}"
    return a
  let c := cv.map i.root
  let r := rel.bind (fun t => if t.hasLooseBVars then none else some (i.root t))
  let key := r.bind fun v => cs.byRel[v]?.bind fun b => b.find? i c
  let some a := key <|> cs.all.find? i c |
    throwErrorAt ref "找不到模型 {b.m} 上匹配的有序对解释，请用 using 指出"
  if let some v := a.other then
    throwErrorAt ref "有序对解释不唯一，{a.fst.interp} 与 {v} 均可用，请用 using 指出"
  return a.fst

/-- 局部变量使用绝对层数，模式参数按首次出现顺序排入外层坐标。 -/
structure Scope where
  bound : Std.HashMap Name (Nat × Nat) := {}
  (depth height : Nat := 0)

def Scope.push (s : Scope) (n : Name) : Scope :=
  ⟨s.bound.insert n (s.depth, s.height), s.depth+1, s.height+1⟩

/-- 蕴含只在 Lean 语义一侧引入假设，公式一侧没有新增坐标。 -/
def Scope.assume (s : Scope) : Scope := {s with height := s.height+1}

structure Slot where
  idx : Nat
  arg : Expr
  row? : Option Expr := none
  deriving Inhabited

/-- 对具名谓词解析一次读法。公式与证据按深度和坐标抽象，语义按实参和自由赋值抽象。 -/
structure Leaf where
  (form closed test proof : Expr)
  cert : Option Expr
  prop : Expr
  deriving Inhabited

structure Params where
  values : Array Expr := #[]
  ids : Std.HashMap Expr Nat := {}
  pairs : Option Pairs := none
  leaves : Std.HashMap (Name × Option Expr × Array (Option Expr)) Leaf := {}
  rows : Array (Expr × Expr) := #[]
  rowIds : Std.HashMap Expr Nat := {}
  free? : Option Expr := none

structure Ctx where
  b : Base
  i : Index
  f : Facts
  hint : Option Coding := none
  fallback : Option Coding := none

abbrev Build := StateT Params TacticM

partial def slot (c : Ctx) (s : Scope) (t : Syntax) : Build Slot := do
  let a ← match t with
  | `(setTerm| ($x:setTerm)) => return ← slot c s x
  | `(setTerm| $x:ident) =>
    if let some (j,h) := s.bound[x.getId]? then
      return ⟨s.depth - j - 1, mkBVar (s.height - h - 1), none⟩
    c.i.read x c.b.dom
  | `(setTerm| ⌜$x:term⌝ₛ) => c.i.read x c.b.dom
  | _ => throwErrorAt t "需要集合变量或 ⌜集合项⌝ₛ"
  let st ← get
  let resolved := c.i.root a
  if let some k := st.ids[resolved]? then return ⟨s.depth + k, a, none⟩
  let k := st.values.size
  set ({st with values := st.values.push a, ids := st.ids.insert resolved k} : Params)
  return ⟨s.depth + k, a, none⟩

/-- 整行参数直接取自局部的有限函数，不按行长枚举元素。 -/
def argSlot (c : Ctx) (s : Scope) (t : Syntax) : Build Slot := do
  if let `(setTerm| $x:ident) := t then
    if !s.bound.contains x.getId then
      if let some d := c.i.names[x.getId]? then
        let a ← instantiateMVars d.type
        let st ← get
        let (m,v,free?) ← if a.isAppOfArity ``SetTheory.Env 2 then do
            unless ← c.i.agree a.appFn!.appArg! c.b.m do throwErrorAt t "赋值的模型不符"
            let m := a.appArg!
            let fr := c.b.app ``SetTheory.Env.free #[m,d.toExpr]
            if let some prev := st.free? then
              unless ← same fr prev do throwErrorAt t "同一公式中的多个环境必须共享自由赋值"
            pure (m,c.b.app ``SetTheory.Env.bound #[m,d.toExpr],some fr)
          else do
            unless a.isForall && !a.bindingBody!.hasLooseBVars && a.bindingDomain!.isAppOf ``Fin do
              return ← slot c s t
            unless ← c.i.agree a.bindingBody! c.b.dom do throwErrorAt t "参数行的对象域不符"
            pure (a.bindingDomain!.appArg!,d.toExpr,st.free?)
        Term.addTermInfo' x d.toExpr
        if let some j := st.rowIds[v]? then return ⟨j,v,some m⟩
        let j := st.rows.size
        set ({st with rows := st.rows.push (m,v),rowIds := st.rowIds.insert v j,free?} : Params)
        return ⟨j,v,some m⟩
  slot c s t

inductive Op where
  | conj | disj | imp | iff

inductive Body where
  | lit (trueVal : Bool)
  | mem (a b : Slot)
  | subset (a b : Slot)
  | eq (ext : Expr) (a b : Slot)
  | entry (I : Coding) (a b f : Slot)
  | leaf (r : Leaf) (xs : Array Slot)
  | neg (p : Body)
  | bin (o : Op) (p q : Body)
  | quant (all : Bool) (x : Name) (set? : Option Slot) (p : Body)
  deriving Inhabited

def Ctx.pair (c : Ctx) (ref : Syntax) (cv : Option Expr) (rel : Option Expr) : Build Coding := do
  if c.hint.isSome then return ← c.i.pick c.b {} c.hint ref cv rel
  let cs ← match (← get).pairs with
    | some cs => pure cs
    | none => do
      let cs ← c.i.codings c.b
      modify fun st => {st with pairs := some cs}
      pure cs
  -- 图上的原关系可以使用另一种编码。只有局部证据没有给出相应解释时，
  -- 才让输出端显式指定的解释（包括 local_alias）参与选择。
  if c.fallback.isSome && (cs.all.find? c.i (cv.map c.i.root)).isNone then
    return ← c.i.pick c.b cs c.fallback ref cv rel
  c.i.pick c.b cs none ref cv rel

/-! ## 具名谓词及公式语法 -/

partial def finiteRow (u : Level) (T : Expr) (xs : Array Expr) (lo hi : Nat) : Expr :=
  let n := mkRawNatLit xs.size
  if xs.isEmpty then mkApp (mkConst ``Fin.elim0 [u.succ]) T
  else if hi <= lo+1 then
    mkLambda .anonymous .default (mkApp (mkConst ``Fin) n) xs[lo]!
  else
    let mid := (lo+hi)/2
    mkApp5 (mkConst ``row_at [u]) T n (mkRawNatLit (mid-1))
      (finiteRow u T xs lo mid) (finiteRow u T xs mid hi)

/-- 复用 set_predicate 和 set_predicate_rule 的语义名，也可直接给满足性定理。 -/
private def resolveRead (id : Ident) : TacticM Name := do
  let key := mkIdentFrom id (id.getId.appendAfter "_sp_rule")
  try realizeGlobalConstNoOverloadWithInfo key catch _ =>
    let n ← realizeGlobalConstNoOverloadWithInfo id
    if let [r] := getAliases (← getEnv) (n.appendAfter "_sp_rule") false then return r
    return n

/-- 常见闭合性定理的前缀与公式构造子同型。直接代入有限坐标和闭合性，
遇到其他参数排列时交给结论匹配。 -/
private def directCert (info : ConstantInfo) (goal : Expr) : MetaM (Option Expr) := do
  let f := goal.appArg!
  if !info.levelParams.isEmpty || !f.getAppFn.isConst then return none
  let mut src := (← getConstInfo f.getAppFn.constName!).type
  let mut t := info.type
  let args := f.getAppArgs
  for _ in args do
    if !src.isForall || !t.isForall || src.bindingDomain! != t.bindingDomain! then return none
    src := src.bindingBody!
    t := t.bindingBody!
  let mut fn := mkAppN (mkConst info.name) args
  t := t.instantiateRev args
  while t.isForall do
    let some (ty,l,r) := t.bindingDomain!.eq? | return none
    if t.bindingBody!.hasLooseBVar 0 || !l.isAppOf ``Definitional.Term.freeSupport ||
        !l.appArg!.isAppOf ``Definitional.Term.bound || !r.isAppOf ``List.nil then return none
    fn := mkApp fn (mkApp2 (mkConst ``Eq.refl [.one]) ty r)
    t := t.bindingBody!
  if t == goal then return some fn
  return none

/-- 按定理结论核对公式，项闭合的剩余等式在有限坐标上由自反性给出。 -/
private def certificate (name : Name) (goal : Expr) : MetaM (Option Expr) := do
  let some info := (← getEnv).find? name | return none
  if let some fast ← directCert info goal then return some fast
  let c ← mkConstWithFreshMVarLevels name
  let (xs,_,ret) ← forallMetaTelescope (← inferType c)
  unless ← withReducible (isDefEq ret goal) do return none
  for x in xs do
    unless ← x.mvarId!.isAssigned do
      let t ← instantiateMVars (← inferType x)
      if t.isAppOf ``Definitional.Formula.FreeClosed && t.appArg!.isAppOf ``Definitional.ClosedFormula.erase then
        x.mvarId!.assign (← mkAppM ``Definitional.ClosedFormula.closed #[t.appArg!.appArg!])
        continue
      if t.isAppOf ``Definitional.TermVector.FreeClosed && t.appArg!.isAppOf ``Definitional.TermVector.ofFn then
        let f := t.appArg!.appArg!
        if f.isLambda && f.bindingBody!.isAppOf ``Definitional.Term.bound then
          let e := mkLambda `j .default f.bindingDomain! f.bindingBody!.appArg!
          x.mvarId!.assign (← mkAppM ``row_closed_l #[e])
          continue
      let some h ← forallTelescope t fun ys target => do
        if let some (_,l,r) := target.eq? then
          if ← isDefEq l r then return some (← mkLambdaFVars ys (← mkEqRefl r))
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          if d.type == t then return some d.toExpr
          -- 局部证书的深度可写成等值的有限序数表达式。只比较同类闭合证书。
          if t.isAppOf ``Definitional.Formula.FreeClosed && !t.hasExprMVar then
            let actual ← instantiateMVars d.type
            if actual.isAppOf ``Definitional.Formula.FreeClosed &&
                actual.appArg!.getAppFn == t.appArg!.getAppFn &&
                (← checkArgument actual t) then return some d.toExpr
        return none
        | return none
      x.mvarId!.assign h
  let p ← instantiateMVars (mkAppN c xs)
  return if p.hasMVar then none else some p

private def closedProof (goal : Expr) : MetaM (Option Expr) := do
  let some (.str ns last) := goal.appArg!.getAppFn.constName? | return none
  if let some e ← certificate (goal.appArg!.getAppFn.constName!.appendAfter "_freeClosed") goal then
    return some e
  if let some e ← certificate (ns.str ((last.dropSuffix "_m").toString ++ "_closed_l")) goal then
    return some e
  -- 已有公式也可能沿用所在领域的命名。按化简索引查找同一公式的闭合定理，
  -- 只取能直接给出所需结论的证明，避免运行全局化简或展开公式正文。
  let index ← getSimpTheorems
  let head := goal.appArg!.getAppFn.constName!
  for tree in #[index.post, index.pre] do
    for rule in ← tree.getMatch goal do
      let .decl n _ false := rule.origin | continue
      if index.erased.contains rule.origin then continue
      let some info := (← getEnv).find? n | continue
      let result := info.type.getForallBody
      unless result.isAppOf ``Definitional.Formula.FreeClosed && result.appArg!.isAppOf head do continue
      if let some e ← certificate n goal then return some e
  return none

private def Ctx.premise? (c : Ctx) (t : Expr) : TacticM (Option Expr) := do
  if t.isAppOf ``SetTheory.Extensional then
    if ← c.i.agree t.appArg! c.b.m then return c.f.getExt
  if t.isAppOfArity ``SetTheory.Structure.Models 2 then
    unless ← c.i.agree t.appFn!.appArg! c.b.m do return none
    if t.appArg!.isConstOf ``SetTheory.KP then return c.f.getKP c.b
    if t.appArg!.isConstOf ``SetTheory.ZF then return c.f.getZF c.b
    if t.appArg!.isConstOf ``SetTheory.ZFC then return c.f.zfc
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.type == t then return some d.toExpr
  if t.isAppOf ``Definitional.Formula.FreeClosed then return ← closedProof t
  return none

private def Ctx.complete (c : Ctx) (xs : Array Expr) (id : Ident)
    (extras : Array (TSyntax `term)) : Build Unit := do
  -- 方括号中的具名解释按绑定次序给出，其余项留给实际数据参数。
  let mut j := 0
  for x in xs do
    unless ← x.mvarId!.isAssigned do
      let t ← instantiateMVars (← inferType x)
      if t.isAppOf ``OrderedPairConvention.Interpretation then
        let cv := t.appFn!.appArg!
        let selected := extras[j]?.bind fun a =>
          if a.raw.isIdent then c.i.names[a.raw.getId]? else none
        let I ← if selected.any (fun d => d.type.isAppOf ``OrderedPairConvention.Interpretation) then do
            let v ← c.i.coding c.b extras[j]!.raw
            j := j+1
            pure v
          else c.pair id (if cv.isMVar then none else some cv) none
        unless ← isDefEq t (← inferType I.interp) do throwErrorAt id "解释和读法规则不匹配"
        x.mvarId!.assign I.interp
  for x in xs do
    unless ← x.mvarId!.isAssigned do
      let t ← instantiateMVars (← inferType x)
      if ← isProp t then
        let some h ← c.premise? t | throwErrorAt id "当前上下文不能提供读法所需的 {t}"
        x.mvarId!.assign h
      else
        let some a := extras[j]? | throwErrorAt id "需要用方括号给出类型为 {t} 的参数"
        x.mvarId!.assign (← c.i.read a.raw t)
        j := j+1
  if j != extras.size then throwErrorAt id "该读法只需要 {j} 个额外参数"

private def makeLeaf (c : Ctx) (id : Ident) (name : Name) (count : Nat)
    (extras : Array (TSyntax `term)) (d ρ : Expr) (is : Array Expr) : Build Leaf := do
  let rule ← mkConstWithFreshMVarLevels name
  let (xs,_,ty) ← forallMetaTelescope (← inferType rule)
  let some (lhs,rhs) := ty.iff? | throwErrorAt id "请使用已登记的集合谓词或项目满足性定理"
  unless lhs.isAppOfArity ``Formula.satisfies 4 do
    throwErrorAt id "读法左侧须为项目公式的满足关系"
  let env := lhs.appFn!.appArg!
  let et ← inferType env
  unless env.isMVar && et.isAppOfArity ``SetTheory.Env 2 do
    throwErrorAt id "读法必须对当前模型的任意赋值成立"
  let ts ← xs.filterM fun x => do
    let t ← inferType x
    let a := if t.isForall && !t.bindingBody!.hasLooseBVars then t.bindingBody! else t
    return a.isAppOf ``Definitional.Term || a.isAppOf ``Definitional.Project.Term || a.isAppOf ``Definitional.TermVector
  let packed ← if ts.isEmpty && is.size == 1 then pure (← inferType is[0]!).isForall else pure false
  let fixed := packed || !et.appArg!.hasExprMVar
  let map := if packed then is[0]! else if fixed then finiteRow .zero (mkApp (mkConst ``Fin) d) is 0 count else d
  let m ← if packed then pure (← inferType map).bindingDomain!.appArg! else pure (if fixed then mkNatLit count else d)
  let src := if fixed then c.b.app ``SetTheory.Env.reindex #[m,d,ρ,map] else ρ
  unless ← isDefEq et (c.b.app ``SetTheory.Env #[m]) do
    throwErrorAt id "读法的固定坐标数或模型不符"
  env.mvarId!.assign src
  if !fixed && ts.size != count then throwErrorAt id "该谓词需要 {ts.size} 个集合项，实得 {count} 个"
  let mut vars := #[]
  let mut vectors : Array (Nat × Expr × Expr) := #[]
  for t in ts, i in is do
    let a ← inferType i
    let f := mkApp (mkConst ``Definitional.Term.bound) d
    let v := if a.isForall then
        mkLambda `j .default a.bindingDomain! (mkApp f (mkApp i (mkBVar 0)))
      else mkApp f i
    let ty ← inferType t
    let mut val := v
    if ty.isAppOf ``Definitional.TermVector then
      unless a.isForall do throwErrorAt id "此参数需要有限赋值行"
      let size := a.bindingDomain!.appArg!
      vectors := vectors.push (vars.size,size,v)
      val := mkApp3 (mkConst ``Definitional.TermVector.ofFn) size d v
    unless ← isDefEq ty (← inferType val) do throwErrorAt id "谓词的参数行长度或集合项深度不匹配"
    t.mvarId!.assign val
    vars := vars.push (mkFVar (← mkFreshFVarId))
  if fixed then
    for _ in [:count] do vars := vars.push (mkFVar (← mkFreshFVarId))
  c.complete xs id extras
  -- 形参只准以当前赋值下的求值进入语义，参数位置从等价式读取。
  let free := mkFVar (← mkFreshFVarId)
  let surface := rhs.replace fun e => do
    if e.isAppOf ``Definitional.TermVector.evalEnv && e.appArg! == env then
      let j ← ts.idxOf? e.appFn!.appArg!
      let (_,m,_) ← vectors.find? (fun a => a.1 == j)
      return c.b.app ``SetTheory.Env.mk #[m,vars[j]!,free]
    if e.isAppOf ``SetTheory.Env.free && e.appArg! == env then return free
    guard (e.isAppOfArity ``Definitional.Term.eval 4 && e.appFn!.appArg! == env)
    let a := e.appArg!
    if packed then
      let b := a.headBeta
      guard (b.isAppOf ``Definitional.Term.bound)
      return mkApp vars[0]! b.appArg!
    if !fixed && a.isApp then
      if let some j := ts.idxOf? a.appFn! then return mkApp vars[j]! a.appArg!
    let j ← if !fixed then ts.idxOf? a else do
      guard (a.isAppOf ``Definitional.Term.bound && a.appArg!.isAppOf ``Fin.mk)
      a.appArg!.appFn!.appArg!.nat?
    vars[j]?
  let semantic := (← instantiateMVars surface).abstract (vars.push free)
  let binders := #[d] ++ is
  if semantic.hasMVar || semantic.containsFVar ρ.fvarId! ||
      binders.any (fun v => semantic.containsFVar v.fvarId!) then
    throwErrorAt id "读法右侧有未解释的自由坐标"
  let p ← instantiateMVars lhs.appArg!
  if p.hasMVar || p.containsFVar ρ.fvarId! then throwErrorAt id "公式依赖赋值或有未确定的参数"
  let some f := p.getAppFn.constName? | throwErrorAt id "需要具名公式的闭合性定理"
  let stage := mkNatLit 1
  let goal := mkApp4 (mkConst ``Definitional.Formula.FreeClosed [.zero]) (mkConst ``coreSignature) stage m p
  let .str ns last := f | throwErrorAt id "无效的谓词名"
  let stem := (last.dropSuffix "_m").toString
  let some h ← closedProof goal |
    throwErrorAt id "缺少公式 {f} 在这些实参下的闭合性证据"
  let dn := ns.str (stem ++ "_delta_l")
  let dn := if (← getEnv).contains dn then dn else f.appendAfter "_delta0"
  let z ← certificate dn (mkApp2 (mkConst ``Formula.IsDelta0) m p)
  let mut val ← instantiateMVars rhs
  let mut r ← instantiateMVars (mkAppN rule xs)
  for (_,size,v) in vectors do
    let eq ← mkAppM ``row_eval_l #[ρ,v]
    let some (_,l,w) := (← inferType eq).eq? | throwErrorAt id "赋值行读法须为等式"
    let z := mkFVar (← mkFreshFVarId)
    let body := (val.replace (fun a => if a == l then some z else none)).abstract #[z]
    let cn ← mkCongrArg (mkLambda `e .default (c.b.app ``SetTheory.Env #[size]) body) eq
    r ← mkAppM ``Iff.trans #[r,← mkAppM ``Iff.of_eq #[cn]]
    val := body.instantiate1 w
  let P ← mkLambdaFVars #[ρ] val
  -- 固定坐标的规则在缩小的赋值中读取，整体重命名后再进入当前量词作用域。
  let (p,h,z,reader) ← if fixed then do
      let a ← mkAppM ``Definitional.Formula.rename #[map,p]
      let ch ← mkAppM ``Definitional.Formula.freeClosed_rename #[map,p]
      let hz ← z.mapM fun pr => mkAppM ``Formula.IsDelta0.rename_l #[pr,map]
      let tr ← mkAppM ``Formula.satisfies_rename #[ρ,map,p]
      pure (a, ← mkAppM ``Iff.mpr #[ch,h],hz, ← mkAppM ``Iff.trans #[tr,r])
    else pure (p,h,z,r)
  let proof ← mkLambdaFVars #[ρ] reader
  if proof.hasMVar then throwErrorAt id "读法中尚有未确定的参数"
  return ⟨p.abstract binders,h.abstract binders,P.abstract binders,proof.abstract binders,
    z.map (·.abstract binders),semantic⟩

private def named (c : Ctx) (s : Scope) (id : Ident) (args : Array (TSyntax `setTerm))
    (extras : Array (TSyntax `term) := #[]) : Build Body := withRef id do
  if c.i.names.contains id.getId then
    throwErrorAt id "仅支持将局部读法用作完整条件，请使用全名引用同名全局谓词"
  let a ← args.mapM fun x => argSlot c s x
  let key := (id.getId,c.hint.map (·.interp),a.map (·.row?))
  if extras.isEmpty then
    if let some r := (← get).leaves[key]? then return .leaf r a
  let name ← resolveRead id
  let r ← withLocalDeclD `d (mkConst ``Nat) fun d =>
    withLocalDeclD `ρ (c.b.app ``SetTheory.Env #[d]) fun ρ => do
      let ty := mkApp (mkConst ``Fin) d
      let fields := a.map fun x => (`i, match x.row? with
        | none => ty
        | some n => mkForall `j .default (mkApp (mkConst ``Fin) n) ty)
      withLocalDeclsDND fields (makeLeaf c id name a.size extras d ρ)
  if extras.isEmpty then modify fun st => {st with leaves := st.leaves.insert key r}
  return .leaf r a

partial def parseBody (c : Ctx) (s : Scope) (p : Syntax) : Build Body := do
  let bin (o : Op) (a b : Syntax) := do
    let t := match o with | .imp => s.assume | _ => s
    return Body.bin o (← parseBody c s a) (← parseBody c t b)
  let quant (all : Bool) (xs : Array Ident) (q : Syntax) := do
    let t := xs.foldl (fun z x => z.push x.getId) s
    let r ← parseBody c t q
    return xs.foldr (fun x h => Body.quant all x.getId none h) r
  let limited (all : Bool) (x : Ident) (a q : Syntax) := do
    let v ← slot c s a
    let t := s.push x.getId
    return Body.quant all x.getId (some v) (← parseBody c (if all then t.assume else t) q)
  let eqn (a b : Syntax) := do
    let some ext := c.f.getExt | throwErrorAt p "把集合等同读作等式需要模型 {c.b.m} 的外延性"
    return Body.eq ext (← slot c s a) (← slot c s b)
  let entry (x y f : Syntax) (cv : Option Expr) := do
    let r ← slot c s f
    let I ← c.pair p cv (some r.arg)
    return Body.entry I (← slot c s x) (← slot c s y) r
  let flat := mkIdentFrom p ``FlatPairing.convention
  let coded (nm : Name) (cv : TSyntax `term) (a : Array (TSyntax `setTerm)) := do
    let v ← slot c s a[0]!
    let conv ← if cv.raw.isOfKind ``Lean.Parser.Term.hole then pure none else
      some <$> c.i.read cv (some (mkConst ``OrderedPairConvention))
    let I ← c.pair p conv (some v.arg)
    named {c with hint := some I} s (mkIdentFrom p nm) a
  match p with
  | `(setFormula| Trans($x:setTerm)) => named c s (mkIdentFrom p ``Formula.satisfies_isTransitive_iff) #[x]
  | `(setFormula| Ord($x:setTerm)) =>
    let r := if c.f.kp.isSome then ``KP.ord0_sat_l else ``Formula.satisfies_isOrdinal_iff
    named c s (mkIdentFrom p r) #[x]
  | `(setFormula| Rel($x:setTerm)) => coded ``Formula.satisfies_isRelation_iff flat #[x]
  | `(setFormula| Rel[$C:term]($x:setTerm)) => coded ``Formula.satisfies_isRelation_iff C #[x]
  | `(setFormula| Fun($x:setTerm)) => coded ``Formula.satisfies_isFunction_iff flat #[x]
  | `(setFormula| Fun[$C:term]($x:setTerm)) => coded ``Formula.satisfies_isFunction_iff C #[x]
  | `(setFormula| Inj($x:setTerm)) => coded ``Formula.satisfies_isInjective_iff flat #[x]
  | `(setFormula| Inj[$C:term]($x:setTerm)) => coded ``Formula.satisfies_isInjective_iff C #[x]
  | `(setFormula| $x:setTerm : $a:setTerm ⟶ $z:setTerm) =>
    coded ``Formula.satisfies_isFunctionFromTo_iff flat #[x,a,z]
  | `(setFormula| $x:setTerm :[$C:term] $a:setTerm ⟶ $z:setTerm) =>
    coded ``Formula.satisfies_isFunctionFromTo_iff C #[x,a,z]
  | `(setFormula| ⊤) => return .lit true
  | `(setFormula| ⊥) => return .lit false
  | `(setFormula| $x:setTerm ≤ₒ $y:setTerm)
  | `(setFormula| $x:setTerm ⊆ $y:setTerm)
  | `(setFormula| $x:setTerm ∈ 𝒫($y:setTerm)) => return .subset (← slot c s x) (← slot c s y)
  | `(setFormula| $x:setTerm = $y:setTerm) => eqn x y
  | `(setFormula| $x:setTerm ≠ $y:setTerm) => return .neg (← eqn x y)
  | `(setFormula| $x:setTerm ⊊ $y:setTerm) =>
    let q ← eqn x y
    return .bin .conj (.subset (← slot c s x) (← slot c s y)) (.neg q)
  | `(setFormula| $x:setTerm ∈ ($a:setTerm ∩ $b:setTerm)) =>
    let v ← slot c s x
    return .bin .conj (.mem v (← slot c s a)) (.mem v (← slot c s b))
  | `(setFormula| $x:setTerm ∈ ($a:setTerm ∖ $b:setTerm)) =>
    let v ← slot c s x
    return .bin .conj (.mem v (← slot c s a)) (.neg (.mem v (← slot c s b)))
  | `(setFormula| $x:setTerm ∈ ⋃ $a:setTerm) =>
    let v ← slot c s x
    return .quant false `y (some (← slot c s a))
      (.mem ⟨v.idx+1,v.arg.liftLooseBVars 0 1,none⟩ ⟨0,mkBVar 0,none⟩)
  | `(setFormula| ⟨$x:setTerm, $y:setTerm⟩[$C:term] ∈ $f:setTerm) =>
    let cv ← if C.raw.isOfKind ``Lean.Parser.Term.hole then pure none else
      some <$> c.i.read C (some (mkConst ``OrderedPairConvention))
    entry x y f cv
  | `(setFormula| ⟨$x:setTerm, $y:setTerm⟩ ∈ $f:setTerm) =>
    entry x y f (some (mkConst ``FlatPairing.convention))
  | `(setFormula| ($q:setFormula)) => parseBody c s q
  | `(setFormula| $x:setTerm <ₒ $y:setTerm)
  | `(setFormula| $x:setTerm ∈ $y:setTerm) => return .mem (← slot c s x) (← slot c s y)
  | `(setFormula| $x:setTerm ∉ $y:setTerm) => return .neg (.mem (← slot c s x) (← slot c s y))
  | `(setFormula| ¬ $q:setFormula) => return .neg (← parseBody c s q)
  | `(setFormula| $a:setFormula ∧ $b:setFormula) => bin .conj a b
  | `(setFormula| $a:setFormula ∨ $b:setFormula) => bin .disj a b
  | `(setFormula| $a:setFormula → $b:setFormula) => bin .imp a b
  | `(setFormula| $a:setFormula ↔ $b:setFormula) => bin .iff a b
  | `(setFormula| ∃ $x:ident ∈ $a:setTerm, $q:setFormula) => limited false x a q
  | `(setFormula| ∀ $x:ident ∈ $a:setTerm, $q:setFormula) => limited true x a q
  | `(setFormula| ∃ $xs:ident* , $q:setFormula) => quant false xs q
  | `(setFormula| ∀ $xs:ident* , $q:setFormula) => quant true xs q
  | `(setFormula| $name:ident($args:setTerm,*)) => named c s name args.getElems
  | `(setFormula| $name:ident[$data:term,*]($args:setTerm,*)) =>
    named c s name args.getElems data.getElems
  | _ => throwErrorAt p "尚未支持的集合条件"

/-! ## 公式和读法的同步生成 -/

/-- 多个有限函数拼成一行。每次分合都保留原函数的取回等式。 -/
private partial def packRows (b : Base) (xs : Array (Expr × Expr)) (lo hi : Nat) : Rows := Id.run do
  if hi == lo+1 then
    let (k,v) := xs[lo]!
    let i := mkApp (mkConst ``Fin) k
    let e := mkLambda `j .default i (mkBVar 0)
    let h := mkApp2 (mkConst ``Eq.refl [b.u.succ]) (mkForall `j .default i b.dom) v
    return ⟨k,v,#[⟨k,v,e,h⟩]⟩
  let mid := (lo+hi)/2
  let l := packRows b xs lo mid
  let r := packRows b xs mid hi
  let lift := fun (left : Bool) (p : RowPart) =>
    let (a,t,pr) := if left then
        (l.size,r.size,(``row_left,``row_left_l))
      else (r.size,l.size,(``row_right,``row_right_l))
    let e := mkApp4 (mkConst pr.1) a p.size t p.indexFn
    let h := mkApp9 (mkConst pr.2 [b.u]) b.dom l.size r.size p.size
      l.read r.read p.indexFn p.value p.equation
    {p with indexFn := e, equation := h}
  let read := mkApp5 (mkConst ``row_cat [b.u]) b.dom l.size r.size l.read r.read
  return ⟨mkNatAdd l.size r.size,read,l.parts.map (lift true) ++ r.parts.map (lift false)⟩

def Base.pack (b : Base) (p : Params) : Base :=
  if p.rows.isEmpty then b else {b with rows := some (packRows b p.rows 0 p.rows.size),free? := p.free?}
def Base.width (b : Base) (d : Nat) : Expr :=
  match b.rows with
  | none => mkRawNatLit d
  | some r => mkNatAdd r.size (mkRawNatLit d)
def Base.fin (b : Base) (d i : Nat) : Expr :=
  let h := mkApp2 (mkConst ``Nat.le_add_right) (mkRawNatLit (i+1)) (mkRawNatLit (d-i-1))
  let h := match b.rows with
    | none => h
    | some r => mkApp5 (mkConst ``Nat.le_trans) (mkRawNatLit (i+1)) (mkRawNatLit d)
        (b.width d) h (mkApp2 (mkConst ``Nat.le_add_left) (mkRawNatLit d) r.size)
  mkApp3 (mkConst ``Fin.mk) (b.width d) (mkRawNatLit i) h
def Base.position (b : Base) (d : Nat) (a : Slot) : Expr :=
  match a.row? with
  | none => b.fin d a.idx
  | some k =>
    let r := b.rows.get!
    mkLambda `j .default (mkApp (mkConst ``Fin) k)
      (mkApp3 (mkConst ``Fin.addNat) r.size (mkApp r.parts[a.idx]!.indexFn (mkBVar 0)) (mkRawNatLit d))
def Base.free (b : Base) : Expr :=
  b.free?.getD (mkLambda .anonymous .default (mkConst ``SetTheory.FreeVarId) b.src)
def Base.env (b : Base) (xs : Array Expr) : Expr :=
  let fr := b.free
  let n := mkRawNatLit xs.size
  let bd := if xs.size >= 2 then finiteRow b.u b.dom xs 0 xs.size else
      mkLambda .anonymous .default (mkApp (mkConst ``Fin) n) (xs[0]?.getD b.src)
  let bd := match b.rows with
    | none => bd
    | some r => mkApp5 (mkConst ``row_cat [b.u]) b.dom r.size n r.read bd
  b.app ``SetTheory.Env.mk #[b.width xs.size,bd,fr]

def Op.laws : Op → Name × Name
  | .conj => (``View.conj, ``View.d_conj)
  | .disj => (``View.disj, ``View.d_disj)
  | .imp => (``View.imp, ``View.d_imp)
  | .iff => (``View.iff, ``View.d_iff)

def Op.prop (o : Op) (p q : Expr) : Expr :=
  match o with
  | .conj => mkApp2 (mkConst ``And) p q
  | .disj => mkApp2 (mkConst ``Or) p q
  | .imp => mkForall .anonymous .default p (q.liftLooseBVars 0 1)
  | .iff => mkApp2 (mkConst ``Iff) p q

def Op.scopedProp (o : Op) (a b : Expr) : Expr :=
  match o with
  | .imp => mkForall .anonymous .default a b
  | _ => o.prop a b

structure Read where
  (code prop : Expr)
  deriving Inhabited

/-- 隶属关系直接编入闭模式，读法与对象语义定义相等。 -/
partial def emit (b : Base) (n d : Nat) (p : Body) : Read :=
  let k := mkRawNatLit (d-n)
  match p with
  | .lit yes =>
    ⟨b.app (if yes then ``View.truth else ``View.falsum) #[b.width n,k],
     mkConst (if yes then ``True else ``False)⟩
  | .eq e x y =>
    ⟨b.app ``View.eq #[b.width n,k,e,b.fin d x.idx,b.fin d y.idx],
      mkApp3 (mkConst ``Eq [b.u.succ]) b.dom x.arg y.arg⟩
  | .subset x y =>
    let a := b.mem (mkBVar 0) (x.arg.liftLooseBVars 0 1)
    let z := b.mem (mkBVar 0) (y.arg.liftLooseBVars 0 1)
    ⟨b.app ``View.subset #[b.width n,k,b.fin d x.idx,b.fin d y.idx],
     mkForall `z .default b.dom (Op.imp.prop a z)⟩
  | .leaf f xs =>
    let args := #[b.width d] ++ xs.map (b.position d)
    let view := b.app ``View.atom #[b.width n, k, f.form.instantiateRev args,
      f.closed.instantiateRev args,f.test.instantiateRev args,f.proof.instantiateRev args]
    ⟨view, f.prop.instantiateRev ((xs.map (·.arg)).push b.free)⟩
  | .entry I x y z =>
    ⟨b.app ``View.entry #[b.width n,k,I.conv,I.interp,b.fin d x.idx,b.fin d y.idx,b.fin d z.idx],
      b.app ``SetTheory.Structure.PairMember #[I.conv,I.interp,x.arg,y.arg,z.arg]⟩
  | .mem x y =>
    ⟨b.app ``View.mem #[b.width n,k,b.fin d x.idx,b.fin d y.idx],b.mem x.arg y.arg⟩
  | .neg p =>
    let h := emit b n d p
    ⟨b.app ``View.neg #[b.width n,k,h.code], mkApp (mkConst ``Not) h.prop⟩
  | .bin o p q =>
    let l := emit b n d p
    let r := emit b n d q
    ⟨b.app o.laws.1 #[b.width n,k,l.code,r.code], o.scopedProp l.prop r.prop⟩
  | .quant all x a? p => Id.run do
    let r := emit b n (d+1) p
    let mut prop := r.prop
    let mut view := default
    if let some a := a? then
      let o : Op := if all then .imp else .conj
      let v := b.mem (mkBVar 0) (a.arg.liftLooseBVars 0 1)
      prop := o.scopedProp v prop
      view := b.app (if all then ``View.allIn else ``View.exIn) #[b.width n,k,b.fin d a.idx,r.code]
    else
      view := b.app (if all then ``View.all else ``View.ex) #[b.width n,k,r.code]
    let result := if all then mkForall x .default b.dom prop else b.ex x prop
    return ⟨view, result⟩

partial def Body.bounded : Body → Bool
  | .lit .. | .eq .. | .subset .. | .mem .. => true
  | .entry .. => false
  | .leaf f _ => f.cert.isSome
  | .neg p => p.bounded
  | .bin _ p q => p.bounded && q.bounded
  | .quant _ _ a p => a.isSome && p.bounded

/-- 只有在选定有界分离后才生成 Δ₀ 证书。 -/
partial def delta (b : Base) (n d : Nat) (r : Expr) (p : Body) : Expr :=
  let k := mkRawNatLit (d-n)
  match p with
  | .lit yes => b.app (if yes then ``View.d_truth else ``View.d_falsum) #[b.width n,k]
  | .eq e .. => b.app ``View.d_eq #[b.width n,k,e,r.appFn!.appArg!,r.appArg!]
  | .subset .. => b.app ``View.d_subset #[b.width n,k,r.appFn!.appArg!,r.appArg!]
  | .leaf f xs =>
    let args := #[b.width d] ++ xs.map (b.position d)
    mkApp (mkAppN (mkConst ``View.d_atom [b.u]) r.getAppArgs) (f.cert.get!.instantiateRev args)
  | .entry .. => unreachable!
  | .mem .. => b.app ``View.d_mem #[b.width n,k, r.appFn!.appArg!, r.appArg!]
  | .neg p => b.app ``View.d_neg #[b.width n,k,r.appArg!,delta b n d r.appArg! p]
  | .bin o p q =>
    let l := r.appFn!.appArg!
    let z := r.appArg!
    b.app o.laws.2 #[b.width n,k,l,z,delta b n d l p,delta b n d z q]
  | .quant all _ (some _) p =>
    let name := if all then ``View.d_all else ``View.d_ex
    let t := r.appArg!
    b.app name #[b.width n,k,r.appFn!.appArg!,t,delta b n (d+1) t p]
  | .quant _ _ none _ => unreachable!

/-- 同等条件下优先直接给出的分离模式，其次用已有模型的公理。 -/
def Facts.separation (f : Facts) (b : Base) (bounded : Bool) : TacticM (Expr × Bool) := do
  if bounded then
    if let some h := f.sep0 then return (h, true)
  if let some h := f.sep then return (h, false)
  if bounded then
    if let some h := f.kp then return (b.app ``KP.separation_exists_d #[h], true)
  if let some h := f.getZF b then return (b.app ``ZF.separation_exists_d #[h], false)
  if bounded then throwError "缺少模型 {b.m} 的有界分离证据"
  throwError "当前公式需要模型 {b.m} 的完整分离证据"

/-- 统一引入见证和读法，残余条件排在使用见证的证明之前。 -/
def introduce (g : MVarId) (ids : Array Ident) (next : Expr) (wrap : Expr → Expr)
    (before : List MVarId := []) : TacticM Unit := do
  unless ← isProp (← g.getType) do throwError "模型内存在见证只能在命题证明中消去"
  if (ids.toList.map (·.getId)).eraseDups.length != ids.size then throwError "见证和各份证据请使用不同的名字"
  let k ← mkFreshExprSyntheticOpaqueMVar next (← g.getTag)
  let (vs,goal) ← k.mvarId!.introNP ids.size
  g.assign (wrap k)
  let ctx := (← goal.getDecl).lctx
  for id in ids, v in vs do
    Term.addTermInfo' id (mkFVar v) (lctx? := some ctx) (isBinder := true)
  replaceMainGoal (before ++ [goal])

def give (g : MVarId) (b : Base) (D h : Ident) (spec w : Expr) (before : List MVarId := []) : TacticM Unit := do
  let target ← g.getType
  let next := mkForall D.getId .default b.dom (mkForall h.getId .default spec target)
  let p := mkLambda D.getId .default b.dom spec
  introduce g #[D,h] next (mkApp5 (mkConst ``Exists.elim [b.u.succ]) b.dom p target w) before

/-- 如果后续证明会重复使用当前目标，直接让存在消去共享这份目标。 -/
private def giveKnown (g : MVarId) (b : Base) (D h : Ident) (spec proof : Expr) :
    TacticM Unit := do
  if !proof.isFVar && D.getId != h.getId then
    if ← ProofNodes.shareTarget (← g.getType) then
      let v ← Term.exprToSyntax proof
      return ← evalTactic (← `(tactic| obtain_dep ⟨$D:ident, $h:ident⟩ := $v))
  give g b D h spec proof

def contextFor (X : Syntax) (useI : Option (TSyntax `term)) : TacticM Ctx := do
  let i ← indexCtx (← getLCtx) (← getRef)
  let b ← i.base X
  let f ← i.facts b.m
  trace[witness] "模型 {b.m}，源对象 {b.src}，理论候选 {i.caps.size} 条，函数或全称声明 {i.rules.size} 条"
  let hint ← useI.mapM fun s => i.coding b s
  return ⟨b,i,f,hint,none⟩

def requested (c : Ctx) (via? : Option (TSyntax `term)) (limited bounded : Bool) :
    TacticM (Expr × Bool) := do
  if limited && !bounded then throwError "via₀ 要求所有量词有界且各原子提供 Δ₀ 证据"
  let some s := via? | c.f.separation c.b bounded
  let tp := c.b.app (if limited then ``Sep0_schema_d else ``Sep_schema_d) #[]
  if !s.raw.isIdent then
    if let some h ← observing? (withoutRecover <| c.i.read s.raw tp) then return (h,limited)
  let h ← c.i.read s
  let t ← expose (c.i.root (← instantiateMVars (← inferType h)))
  if t.isForall then
    if ← withNewMCtxDepth <| isDefEq t tp then return (h,limited)
  unless t.isApp do throwErrorAt s "该前提无法提供分离模式"
  let f ← ({c.i with caps := #[⟨h,t⟩]} : Index).facts c.b.m
  if limited then
    if let some h := f.sep then return (c.b.app ``Sep_schema_d.bounded_l #[h], true)
    if let some h := f.getKP c.b then return (c.b.app ``KP.separation_exists_d #[h],true)
  if f.sep.isSome || f.sep0.isSome || (f.getKP c.b).isSome then
    return ← f.separation c.b bounded
  throwErrorAt s "给出的 {t} 不能为模型 {c.b.m} 提供所需分离模式"

structure Parsed where (k form prop env read : Expr)

/-- 在读法最外层一次性恢复各行的原名。只替换语义里的行，公式和参数环境保持不动。 -/
def Parsed.restore (r : Parsed) (b : Base) (arity : Nat) : MetaM Parsed := do
  let some rows := b.rows | return r
  if rows.parts.size == 1 then return r
  let mut target := r.prop
  for _ in [:arity] do target := mkLambda `x .default b.dom target
  let mut vars := #[]
  let mut subst : Std.HashMap Expr Expr := {}
  for p in rows.parts do
    let var := mkFVar (← mkFreshFVarId)
    vars := vars.push var
    subst := subst.insert p.value var
  target := (target.replace (fun x => subst[x]?)).abstract vars
  for _ in [:arity] do target := target.bindingBody!
  let name := if arity == 1 then ``UnarySchema.denote else ``BinarySchema.denote
  let lhs := b.app name (#[r.k,r.form,r.env] ++ (Array.range arity).reverse.map mkBVar)
  target := mkApp2 (mkConst ``Iff) lhs target
  for _ in [:arity] do target := mkForall `x .default b.dom target
  for a in rows.parts.reverse do
    let dom := mkForall `i .default (mkApp (mkConst ``Fin) a.size) b.dom
    target := mkLambda `v .default dom target
  let mut eqn ← mkEqRefl target
  for a in rows.parts do eqn ← mkCongr eqn a.equation
  return {r with read := ← mkEqMP eqn r.read}

/-- 从本地读法提取实际模式。模式和环境不得依赖正在绑定的输入或输出。 -/
private def localRow? (c : Ctx) (arity : Nat) (f : Fact) (wanted : Option Expr) :
    MetaM (Option Parsed) := do
  let mut t := f.type
  for _ in [:arity] do
    if !t.isForall then return none
    unless ← c.i.agree t.bindingDomain! c.b.dom do return none
    t := t.bindingBody!.consumeMData
  let some (a,b) := t.iff? | return none
  let name := if arity == 1 then ``UnarySchema.denote else ``BinarySchema.denote
  let rev := !a.isAppOf name
  let (lhs,rhs) := if rev then (b,a) else (a,b)
  unless lhs.isAppOfArity name (4+arity) do return none
  if let some req := wanted then unless req == rhs do return none
  let xs := lhs.getAppArgs
  if xs[:4].any (·.hasLooseBVars) || !(← c.i.agree xs[0]! c.b.m) then return none
  let vals := (Array.range arity).reverse.map mkBVar
  if xs.extract 4 xs.size != vals then return none
  let mut witness := f.val
  if rev then
    witness := mkApp3 (mkConst ``Iff.symm) a b (mkAppN witness vals)
    for _ in [:arity] do witness := mkLambda `v .default c.b.dom witness
  return some ⟨xs[1]!,xs[2]!,rhs,xs[3]!,witness⟩

/-- 完整条件已由本地读法表示时直接使用它，参数个数可以是符号量。 -/
def localShape? (c : Ctx) (ids : Array Ident) (p : Syntax) : TacticM (Option Parsed) := do
  let `(setFormula| $id:ident($args:setTerm,*)) := p | return none
  let some d := c.i.names[id.getId]? | return none
  unless ids.size == args.getElems.size do throwErrorAt id "局部读法的参数数目与构造不符"
  for a in args.getElems, b in ids do
    let `(setTerm| $x:ident) := a | throwErrorAt a "局部读法须按序作用于构造变量"
    unless b.getId == x.getId do throwErrorAt a "局部读法需要变量 {b}"
  Term.addTermInfo' id d.toExpr
  let t ← instantiateMVars d.type
  if let some r ← localRow? c ids.size ⟨d.toExpr,t⟩ none then return some r
  let target := mkAppN d.toExpr ((Array.range ids.size).reverse.map mkBVar)
  let mut fallback := none
  for f in c.i.rules do
    if let some r ← localRow? c ids.size f (some target) then
      if ids.size == 2 || r.form.isAppOf ``Delta0UnarySchema.toUnarySchema then return some r
      fallback := some r
  if fallback.isSome then return fallback
  throwErrorAt id "局部谓词缺少对应的公式读法，不能从任意模型外命题构造集合"

structure Filter where (prop apply : Expr)

def filter (c : Ctx) (x : Ident) (p : Syntax) (via? : Option (TSyntax `term) := none)
    (limited := false) : TacticM Filter := do
  let b := c.b
  let build (r : Parsed) (s : Expr) : Filter :=
    let P := mkLambda x.getId .default b.dom r.prop
    ⟨r.prop,b.app ``View.sep_l #[r.k,r.form,r.env,P,r.read,s]⟩
  if let some r ← localShape? c #[x] p then
    let (sep,d0) ← requested c via? limited (r.form.isAppOf ``Delta0UnarySchema.toUnarySchema)
    trace[witness] "复用局部读法 {r.read}，分离依据 {sep}"
    let φ := if d0 then r.form.appArg! else r.form
    return build r (mkApp3 sep r.k φ r.env)
  let c := if limited then {c with f := {c.f with kp := c.f.getKP b}} else c
  let (q, args) ← (parseBody c (Scope.push {} x.getId) p).run {}
  let (sep, d0) ← requested c via? limited q.bounded
  trace[witness] "分离依据 {sep}，普通参数 {args.values.size} 个，行参数 {args.rows.size} 个"
  let n := args.values.size
  let b := b.pack args
  let r := emit b (n+1) (n+1) q
  let k := b.width n
  let σ := mkApp2 (mkConst ``UnarySchema.mk) k (b.app ``View.code #[b.width (n+1),mkRawNatLit 0,r.code])
  let ψ := if d0 then mkApp3 (mkConst ``Delta0UnarySchema.mk) k σ (delta b (n+1) (n+1) r.code q) else σ
  let ρ := b.env args.values
  let row : Parsed := ⟨k,σ,r.prop,ρ,b.app ``View.unary_iff #[k,r.code,ρ]⟩
  return build (← row.restore b 1) (mkApp3 sep k ψ ρ)

def Base.members (b : Base) (x : Name) (p : Expr) : Expr :=
  mkForall x .default b.dom (Op.iff.prop (b.mem (mkBVar 0) (mkBVar 1)) p)

def runSep (D h x : Ident) (X p : Syntax) (via? useI : Option (TSyntax `term)) (limited := false) :
    TacticM Unit := withMainContext do
  let g ← getMainGoal
  let c ← contextFor X useI
  let b := c.b
  let r ← filter c x p via? limited
  let spec := b.members x.getId (Op.conj.prop (b.mem (mkBVar 0) b.src) r.prop)
  let w := mkApp r.apply b.src
  let body ← if via?.isSome || c.f.sep0.isSome || c.f.sep.isSome then pure w else
    ProofNodes.reuse (b.ex D.getId spec) w (c.f.getKP b).toArray
  if body == w then give g b D h spec w else giveKnown g b D h spec body

syntax "obtainₛ " ident ", " ident " := " "⟪" ident " ∈ " term:51 " | " setFormula "⟫"
  (&" via " term)? (" using " term)? : tactic
syntax "obtainₛ " ident ", " ident " := " "⟪" ident " ∈ " term:51 " | " setFormula "⟫"
  &" via₀ " term (" using " term)? : tactic

elab_rules : tactic
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪$x:ident ∈ $X:term | $p:setFormula⟫ $[via $v:term]? $[using $I:term]?) =>
  runSep D h x X p v I
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪$x:ident ∈ $X:term | $p:setFormula⟫ via₀ $v:term $[using $I:term]?) =>
  runSep D h x X p (some v) I true

/-! ## 函数图的侧条件和二元构造 -/

/-- 在二元语义的输入和输出位置同时代入。 -/
def apply2 (p x y : Expr) := p.instantiateRev #[x,y]
def Base.all (b : Base) (x : Name) (body : Expr) := mkForall x .default b.dom body
def Base.eq (b : Base) (y z : Expr) := mkApp3 (mkConst ``Eq [b.u.succ]) b.dom y z

def needs (b : Base) (p : Expr) (x y : Name) (Y : Option Expr) : List (Name × Expr) :=
  let a := mkBVar 0
  let c := mkBVar 1
  let d := mkBVar 2
  let arr := Op.imp.prop
  let src := b.mem a b.src
  let t := b.all x (arr src (b.ex y p))
  let u := b.all x (arr src (b.all y (b.all `z
    (arr (apply2 p d c) (arr (apply2 p d a) (b.eq c a))))))
  let bd := Y.map fun T =>
    b.all x (b.all y (arr (b.mem c b.src) (arr p (b.mem a T))))
  [(`total,t), (`unique,u)] ++ bd.toList.map ((`bound,·))

/-- 去除位置标注和局部别名。只在完整类型匹配未命中时使用。 -/
private def Index.key (i : Index) (t : Expr) : Expr :=
  t.replace fun e =>
    if e.isFVar then i.roots[e.fvarId!]?
    else if e.isMData then some (i.root e)
    else if e.isLambda && !e.hasLooseBVars && e.bindingDomain!.isAppOf ``Fin then e.etaExpandedStrict?
    else if !i.roots.isEmpty && e.isApp && e.getAppFn.isFVar then do
      let f ← i.roots[e.getAppFn.fvarId!]?
      guard f.isLambda
      return f.beta (e.getAppArgs.map i.root)
    else none

private abbrev Props := Std.HashMap Expr Expr

private partial def collectAnd (v t : Expr) (facts : Props) : Props :=
  if facts.contains t then facts else
  let facts := facts.insert t v
  if t.isAppOfArity ``And 2 then
    let facts := collectAnd (mkProj ``And 0 v) t.appFn!.appArg! facts
    collectAnd (mkProj ``And 1 v) t.appArg! facts
  else facts

private structure Query where
  b : Base
  dom : Expr
  binders : Array Expr
  objects : Array Expr
  facts : Props
  conclusion : Expr

private def query (i : Index) (b : Base) (t : Expr) : Query := Id.run do
  let n := t.getForallArity
  let mut u := t
  let mut binders := #[]
  let mut objects := #[]
  let mut facts := {}
  for j in [:n] do
    let a := u.bindingDomain!
    let x := mkBVar (n-j-1)
    if a == b.dom then objects := objects.push x
    else facts := collectAnd x (i.key (a.liftLooseBVars 0 (n-j))) facts
    binders := binders.push u
    u := u.bindingBody!
  return ⟨b,i.key b.dom,binders,objects,facts,i.key u⟩

private def Query.close (q : Query) (body : Expr) : Expr :=
  q.binders.foldr (fun h e => mkLambda h.bindingName! .default h.bindingDomain! e) body

/-- 只沿逻辑上可反复使用的投影取证据，不拆开存在量词去猜对象。 -/
private partial def project? (t v goal : Expr) : Option Expr := do
  if t == goal then return v
  guard (t.isAppOfArity ``And 2)
  project? t.appFn!.appArg! (mkProj ``And 0 v) goal <|>
    project? t.appArg! (mkProj ``And 1 v) goal

private def Query.conclude (q : Query) (t v : Expr) : Option Expr := do
  let out := q.conclusion
  if t == out then return v
  if t.isAppOfArity ``And 2 then return ← project? t v out
  if t.isAppOfArity ``Iff 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    if let some h := q.facts[a]? then
      if let some e := project? b (mkApp4 (mkConst ``Iff.mp) a b v h) out then return e
    project? a (mkApp4 (mkConst ``Iff.mpr) a b v (← q.facts[b]?)) out
  else
    guard (t.isAppOfArity ``Exists 2 && out.isAppOfArity ``Exists 2)
    guard (t.appFn!.appArg! == q.dom && t.appArg!.isLambda && out.appArg!.isLambda)
    let p := t.appArg!
    let r := out.appArg!
    let h ← project? p.bindingBody! (mkBVar 0) r.bindingBody!
    let f := mkLambda `y .default q.b.dom (mkLambda `hy .default p.bindingBody! h)
    return mkApp5 (mkConst ``Exists.imp [q.b.u.succ]) q.b.dom p r f v

/-- 三类侧条件分别只有一、三、两个对象变量。只重排这些变量，
证明参数按类型查表。单个候选最多尝试 3! 个对象次序。 -/
private partial def Query.fit (q : Query) (v t : Expr) (args : Array Expr := #[])
    (used : Nat := 0) : Option Expr := do
  if !t.isForall then return ← q.conclude (t.instantiateRev args) (mkAppN v args)
  let domain := t.bindingDomain!.instantiateRev args
  if domain == q.dom then
    for x in q.objects, j in [:q.objects.size] do
      if used.testBit j then continue
      if let some h := q.fit v t.bindingBody! (args.push x) (used ||| (1 <<< j)) then return h
    none
  else
    let e ← q.facts[domain]?
    q.fit v t.bindingBody! (args.push e) used

private def Query.sym (q : Query) (a b h : Expr) :=
  mkApp4 (mkConst ``Eq.symm [q.b.u.succ]) q.dom a b h

/-- 侧条件中显式等式的可达闭包。只连接目标对象域中的等式，每个点入队一次。 -/
private def Query.paths (q : Query) (start : Expr) : Array (Expr × Expr) := Id.run do
  let mut edges : Std.HashMap Expr (List (Expr × Expr)) := {}
  for (t,h) in q.facts do
    let some (ty,a,b) := t.eq? | continue
    if ty != q.dom then continue
    edges := edges.insert a ((b,h)::edges[a]?.getD [])
    edges := edges.insert b ((a,q.sym a b h)::edges[b]?.getD [])
  let mut seen : Std.HashSet Expr := {}
  seen := seen.insert start
  let mut out := #[(start,mkApp2 (mkConst ``Eq.refl [q.b.u.succ]) q.dom start)]
  for j in [:edges.size] do
    if j >= out.size then break
    let (a,h) := out[j]!
    for (b,e) in edges[a]?.getD [] do
      if seen.contains b then continue
      seen := seen.insert b
      let v := if j == 0 then e else mkApp6 (mkConst ``Eq.trans [q.b.u.succ]) q.dom start a b h e
      out := out.push (b,v)
  return out

/-- 输出必须由条件中的等式确定，禁止从任意非空性挑选对象。 -/
private partial def pinned (t : Expr) : Option Expr := do
  if t.isAppOfArity ``And 2 then
    return ← pinned t.appFn!.appArg! <|> pinned t.appArg!
  let some (_,a,b) := t.eq? | none
  let e ← if a == mkBVar 0 then some b else if b == mkBVar 0 then some a else none
  guard (!e.hasLooseBVar 0)
  return e.lowerLooseBVars 1 1

private partial def proveParts (facts : Props) (t : Expr) : Option Expr := do
  if let some h := facts[t]? then return h
  if t.isConstOf ``True then return mkConst ``True.intro
  if let some (ty,l,r) := t.eq? then
    guard (l == r)
    return mkApp2 (mkConst ``Eq.refl t.getAppFn.constLevels!) ty l
  guard (t.isAppOfArity ``And 2)
  let l := t.appFn!.appArg!
  let r := t.appArg!
  return mkApp4 (mkConst ``And.intro) l r (← proveParts facts l) (← proveParts facts r)

private def Query.simple (q : Query) (i : Index) : Option Expr := do
  let goal := q.conclusion
  if let some (_,a,b) := goal.eq? then
    return (← (q.paths a).find? (fun (x,_) => x == b)).2
  if goal.isAppOfArity ``Exists 2 then
    let p := goal.appArg!
    guard p.isLambda
    let y ← pinned p.bindingBody!
    let t := p.bindingBody!.instantiate1 y
    let h ← proveParts q.facts t <|> proveParts (i.atomic.foldl
      (fun f a => f.insert (i.key a.type) a.val) q.facts) t
    return mkApp4 (mkConst ``Exists.intro [q.b.u.succ]) q.dom p y h
  guard (goal.isAppOfArity ``SetTheory.Structure.mem 3)
  let y := goal.appFn!.appArg!
  let Y := goal.appArg!
  let paths := q.paths y
  if paths.size < 2 then none
  let known := i.atomic.foldl (fun f a => f.insert (i.key a.type) a.val) q.facts
  for (x,h) in paths do
    if let some hx := known[mkApp2 goal.appFn!.appFn! x Y]? then
      let p := mkLambda `z .default q.dom
        (mkApp2 goal.appFn!.appFn! (mkBVar 0) (Y.liftLooseBVars 0 1))
      return mkApp6 (mkConst ``Eq.subst [q.b.u.succ]) q.dom p x y (q.sym y x h) hx
  none

/-- 所有候选按完整前提的结构过滤。仅在这里抹掉对象位置，
实际套用仍逐项核对。一次处理原始前提树，避免在长合取上重复遍历。 -/
private def shape (t : Expr) : Expr :=
  t.replace fun e =>
    if !e.hasLooseBVars then some e
    else if e.isBVar || e.isProj then some (mkBVar 0) else none

private partial def addShapes (s : Std.HashSet Expr) (t : Expr) : Std.HashSet Expr :=
  if s.contains t then s else
  let s := s.insert t
  if t.isAppOfArity ``And 2 then addShapes (addShapes s t.appFn!.appArg!) t.appArg! else s

private partial def admissible (keys : Std.HashSet Expr) (t : Expr) : Bool :=
  !t.isForall || (keys.contains (shape t.bindingDomain!) && admissible keys t.bindingBody!)

private def Index.findProof (i : Index) (b : Base) (t : Expr) : Option Expr := Id.run do
  for d in i.rules do
    if d.type == t then return some d.val
  let q := query i b t
  if let some h := q.facts[q.conclusion]? then return some (q.close h)
  let target := q.conclusion.getAppFn.constName?
  let mut keys : Std.HashSet Expr := {}
  let mut seen : Std.HashSet Expr := {}
  for d in i.rules do
    if d.type.getForallArity > q.binders.size then continue
    let out := d.type.getForallBody.consumeMData
    let f := out.getAppFn.constName?
    if f != target && f != some ``Iff && f != some ``And then continue
    if !out.hasLooseBVars && q.conclusion.hasLooseBVars then continue
    if seen.contains d.type then continue
    seen := seen.insert d.type
    if i.rules.size >= 4 && keys.isEmpty then
      for h in q.binders do keys := addShapes keys (shape (i.key h.bindingDomain!))
    let a := i.key d.type
    if !keys.isEmpty && !admissible keys a then continue
    if let some h := q.fit d.val a then return some (q.close h)
  return (q.simple i).map q.close

structure Holes where
  args : Array Expr := #[]
  goals : Array MVarId := #[]

def side (i : Index) (b : Base) (tag : Name) (ns : List (Name × Expr)) (onlyTotal := false) : TacticM Holes := do
  let mut s : Holes := {}
  for (name,t) in ns do
    if onlyTotal && name != `total then break
    if let some h := i.findProof b t then
      trace[witness] "{name} 已由 {h} 给出"
      s := {s with args := s.args.push h}
    else
      trace[witness] "{name} 尚需证明 {t}"
      let h ← mkFreshExprSyntheticOpaqueMVar t (tag ++ name)
      s := ⟨s.args.push h,s.goals.push h.mvarId!⟩
  return s

def parse2 (c : Ctx) (x y : Ident) (p : Syntax) (limited := false) : TacticM Parsed := do
  if x.getId == y.getId then throwErrorAt y "输入和输出需要不同的名字"
  if let some r ← localShape? c #[x,y] p then return r
  let s := (Scope.push {} x.getId).push y.getId
  let (q, args) ← (parseBody c s p).run {}
  let n := args.values.size
  let b := c.b.pack args
  let r := emit b (n+2) (n+2) q
  let k := b.width n
  let ρ := b.env args.values
  let code := b.app ``View.code #[b.width (n+2),mkRawNatLit 0,r.code]
  let φ := mkApp2 (mkConst ``BinarySchema.mk) k code
  let φ := if limited && q.bounded then
      let ψ := mkApp3 (mkConst ``Delta0BinarySchema.mk) k φ (delta b (n+2) (n+2) r.code q)
      mkApp2 (mkConst ``Delta0BinarySchema.toBinarySchema) k ψ
    else φ
  let row : Parsed := ⟨k,φ,r.prop,ρ,b.app ``View.rel_iff #[k,r.code,ρ]⟩
  row.restore b 2

def Parsed.head (r : Parsed) (b : Base) : Array Expr :=
  let P := mkLambda `x .default b.dom (mkLambda `y .default b.dom r.prop)
  #[r.k,r.env,r.form,P,r.read,b.src]

def Ctx.requireZF (c : Ctx) : TacticM Expr := do
  let some h := c.f.getZF c.b | throwError "缺少当前模型 {c.b.m} 的 ZF 证据"
  return h

def Fact.function? (d : Fact) : Option Expr :=
  if d.type.isAppOf ``SetTheory.Structure.IsSetFunctionFromTo then some d.val
  else if d.type.isAppOf ``SetTheory.Structure.IsSetInjectionFromTo then some (mkProj ``And 0 d.val)
  else if d.type.isAppOf ``SetTheory.Structure.IsSetBijectionFromTo then some (mkProj ``And 0 (mkProj ``And 0 d.val))
  else none

/-- 原图与输出采用的编码分别确定。按所需域、陪域筛选，每项性质只投影一次。 -/
private def Ctx.graphFacts (c : Ctx) (p : Expr) (dest : Option Expr := none) : MetaM Index := do
  unless p.isAppOfArity ``SetTheory.Structure.PairMember 6 do return c.i
  let a := p.getAppArgs
  if a[5]!.hasLooseBVars then return c.i
  let rev := a[3]! == mkBVar 0
  let mut (tot,unq,bnd) := (none,none,none)
  let snd := mkProj ``And 1
  for d in c.i.anchors do
    let t := d.type
    let r := t.getAppArgs
    let rel := if t.isAppOf ``SetTheory.Structure.IsDomainOf then r[4]! else r[3]!
    if !(← c.i.agree a[5]! rel) || !(← c.i.agree a[2]! r[2]!) || !(← c.i.agree a[0]! r[0]!) then continue
    if !rev && t.isAppOf ``SetTheory.Structure.IsSetFunction then unq := some (snd d.val)
    if !rev && t.isAppOf ``SetTheory.Structure.IsDomainOf then
      if ← c.i.agree r[3]! c.b.src then tot := some d.val
    if rev then
      let bij := t.isAppOf ``SetTheory.Structure.IsSetBijectionFromTo
      if t.isAppOf ``SetTheory.Structure.IsSetInjective then unq := some d.val
      if t.isAppOf ``SetTheory.Structure.IsSetInjectionFromTo then unq := some (snd d.val)
      if bij then unq := some (snd (mkProj ``And 0 d.val))
      if bij || t.isAppOf ``SetTheory.Structure.IsSetSurjectiveOnto then
        if ← c.i.agree r[5]! c.b.src then tot := some (if bij then snd d.val else d.val)
    let some h := d.function? | continue
    if !rev then
      unq := some (snd (mkProj ``And 0 h))
      if ← c.i.agree r[4]! c.b.src then tot := some (mkProj ``And 0 (snd h))
    if let some Y := dest then
      if ← c.i.agree r[if rev then 4 else 5]! Y then
        let law := if rev then ``SetTheory.Structure.IsSetFunctionFromTo.input_mem_of_pairMember
          else ``SetTheory.Structure.IsSetFunctionFromTo.output_mem_of_pairMember
        let app := c.b.app law #[r[1]!,r[2]!,r[3]!,r[4]!,r[5]!,mkBVar 1,mkBVar 0,h]
        bnd := some (mkLambda `x .default c.b.dom (mkLambda `y .default c.b.dom app))
  let mut rules := c.i.rules
  for e in [tot,unq,bnd].filterMap id do
    let t ← instantiateMVars (← inferType e)
    rules := rules.push ⟨e,← if t.isForall then pure t else whnf t⟩
  return {c.i with rules}

/-- 目标明确声明了新图的类型时，以其域、陪域和编码为准。 -/
private def Ctx.fromTarget? (c : Ctx) (target : Expr) (Y : Option Expr) : MetaM (Option Coding) := do
  unless target.isAppOfArity ``Exists 2 && target.appArg!.isLambda do return none
  let t := target.appArg!.bindingBody!.consumeMData
  let f := if t.isAppOfArity ``And 2 then t.appFn!.appArg! else t
  if Y.isSome then
    unless f.isAppOfArity ``SetTheory.Structure.IsSetFunctionFromTo 6 do return none
  else
    unless f.isAppOfArity ``SetTheory.Structure.IsSetRelationOn 5 do return none
  let a := f.getAppArgs
  unless a[3]! == mkBVar 0 && !a[2]!.hasLooseBVars && !a[1]!.hasLooseBVars &&
    (← c.i.agree a[0]! c.b.m) && (← c.i.agree a[4]! c.b.src) do return none
  if let some y := Y then unless ← c.i.agree a[5]! y do return none
  return some ⟨a[1]!,a[2]!⟩

def Parsed.imageSpec (r : Parsed) (b : Base) (x y : Name) : Expr :=
  let val := apply2 r.prop (mkBVar 0) (mkBVar 1)
  b.members y (b.ex x (Op.conj.prop (b.mem (mkBVar 0) b.src) val))

def runImage (D h x y : Ident) (X p : Syntax) (useI : Option (TSyntax `term))
    (collect := false) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let c ← contextFor X useI
  let b := c.b
  let r ← parse2 c x y p (collect && c.f.kp.isSome)
  let s ← side (← c.graphFacts r.prop) b (← g.getTag) (needs b r.prop x.getId y.getId none) collect
  let (spec,law,make) ← if collect then do
      let mk ← if r.form.isAppOf ``Delta0BinarySchema.toBinarySchema && c.f.kp.isSome then
          pure (b.app ``KP.collection_exists_d #[c.f.kp.get!,r.k,r.form.appArg!,r.env,b.src])
        else pure (b.app ``ZF.collection_exists_d #[← c.requireZF,r.k,r.form,r.env,b.src])
      let val := b.ex y.getId (Op.conj.prop (b.mem (mkBVar 0) (mkBVar 2)) r.prop)
      pure (b.all x.getId (Op.imp.prop (b.mem (mkBVar 0) b.src) val),``View.collect_l,mk)
    else pure (r.imageSpec b x.getId y.getId,``View.image_l,← c.requireZF)
  let w := b.app law ((r.head b).push make ++ s.args)
  give g b D h spec w s.goals.toList

def Ctx.graphMaker (c : Ctx) (I : Coding) (r : Parsed) (Y : Expr) : TacticM Expr := do
  let b := c.b
  let φ := r.form
  if let some sep := c.f.sep then
    if let some kp := c.f.getKP b then
      let std := b.app ``InnerModel.kp_pair_l #[kp]
      if ← c.i.agree I.interp std then
        return b.app ``exists_setFunctionFromTo_sep_l #[kp,sep,r.k,φ,r.env,b.src,Y]
  let z ← c.requireZF
  return b.app ``ZF.exists_setFunctionFromTo_of_denote #[z,I.conv,I.interp,r.k,φ,r.env,b.src,Y]

/-- 同时引入对象、图的类型及图上的点态刻画。 -/
def runGraph (F hf h x y : Ident) (X : Syntax) (Y? : Option Syntax) (p : Syntax)
    (useI : Option (TSyntax `term)) (image? : Option (Ident × Ident) := none) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let target ← g.getType
  let c ← contextFor X useI
  let b := c.b
  let dest ← Y?.mapM (fun t => c.i.read t b.dom)
  let I ← match c.hint <|> (← c.fromTarget? target dest) with
    | some a => pure a
    | none => c.i.pick b (← c.i.codings b) none F none none
  trace[witness] "输出图采用 {I.interp}"
  let r ← parse2 {c with hint := none, fallback := c.hint} x y p
  let tag ← g.getTag
  let start := r.head b ++ #[I.conv,I.interp,target]
  let mut rhs := r.prop
  let mut pending := #[]
  let mut fn := default
  let mut proof := default
  if image?.isSome then
    let z ← c.requireZF
    let s ← side (← c.graphFacts r.prop) b tag (needs b r.prop x.getId y.getId none)
    pending := s.goals
    fn := b.app ``SetTheory.Structure.IsSetFunctionFromTo #[I.conv,I.interp,mkBVar 0,b.src,mkBVar 2]
    proof := b.app ``View.image_graph_l (start.push z ++ s.args)
  else if let some Y := dest then
    let maker ← c.graphMaker I r Y
    let s ← side (← c.graphFacts r.prop (some Y)) b tag (needs b r.prop x.getId y.getId (some Y))
    pending := s.goals
    fn := b.app ``SetTheory.Structure.IsSetFunctionFromTo #[I.conv,I.interp,mkBVar 0,b.src,Y]
    proof := b.app ``View.graph_l (start ++ #[Y,maker] ++ s.args)
  else
    let z ← c.requireZF
    fn := b.app ``SetTheory.Structure.IsSetRelationOn #[I.conv,I.interp,mkBVar 0,b.src]
    proof := b.app ``View.relation_l (start.push z)
    rhs := Op.conj.prop (b.mem (mkBVar 0) b.src) rhs
  rhs := Op.conj.prop (b.mem (mkBVar 1) b.src) rhs
  let entry := b.app ``SetTheory.Structure.PairMember #[I.conv,I.interp,mkBVar 1,mkBVar 0,mkBVar 3]
  let spec := b.all x.getId (b.all y.getId (Op.iff.prop entry rhs))
  let next := b.all F.getId (mkForall hf.getId .default fn (mkForall h.getId .default spec target))
  let (ids,next) := match image? with
    | none => (#[F,hf,h],next)
    | some (S,rng) => (#[S,rng,F,hf,h], b.all S.getId <|
        mkForall rng.getId .default (r.imageSpec b x.getId y.getId) next)
  introduce g ids next (mkApp proof) pending.toList
syntax "obtainₛ " ident ", " ident " := " "⟪" ident " ∈ " term:51 " ↦ " ident " | "
  setFormula "⟫" (" using " term)? : tactic
syntax "obtainₛ " ident ", " ident ", " ident " := " "⟪" ident " ∈ " term:51
  " ↦ " ident " ∈ " term:51 " | " setFormula "⟫" (" using " term)? : tactic
syntax "obtainₛ " ident ", " ident ", " ident " := " "⟪" ident ", " ident " ∈ " term:51
  " | " setFormula "⟫" (" using " term)? : tactic
syntax "obtainₛ " ident ", " ident ", " ident ", " ident ", " ident " := "
  "⟪" ident " ∈ " term:51 " ↦ " ident " | " setFormula "⟫" (" using " term)? : tactic
syntax "obtainₛ " ident ", " ident " := " "⟪" "∀ " ident " ∈ " term:51 ", "
  "∃ " ident " ∈ " ident ", " setFormula "⟫" (" using " term)? : tactic

elab_rules : tactic
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪∀ $x:ident ∈ $X:term, ∃ $y:ident ∈ $B:ident, $p:setFormula⟫ $[using $I:term]?) => do
  unless B.getId == D.getId do throwErrorAt B "收集见证应落在 {D} 中"
  runImage D h x y X p I true
| `(tactic| obtainₛ $S:ident, $s:ident, $F:ident, $f:ident, $h:ident :=
    ⟪$x:ident ∈ $X:term ↦ $y:ident | $p:setFormula⟫ $[using $I:term]?) =>
  runGraph F f h x y X none p I (some (S,s))
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪$x:ident ∈ $X:term ↦ $y:ident | $p:setFormula⟫ $[using $I:term]?) =>
  runImage D h x y X p I
| `(tactic| obtainₛ $F:ident, $f:ident, $h:ident := ⟪$x:ident ∈ $X:term ↦ $y:ident ∈ $Y:term | $p:setFormula⟫ $[using $I:term]?) =>
  runGraph F f h x y X (some Y.raw) p I
| `(tactic| obtainₛ $R:ident, $f:ident, $h:ident := ⟪$x:ident, $y:ident ∈ $X:term | $p:setFormula⟫ $[using $I:term]?) =>
  runGraph R f h x y X none p I

/-! # 按已知成员刻画选取集合，也可把它直接用作分离的载体 -/

/-- 空集没有给定的源集合，由方括号内的模型决定对象域。 -/
elab "obtainₛ " D:ident ", " h:ident " := " "⟪" "∅" "[" M:term "]" "⟫" : tactic =>
  withMainContext do
    let i ← indexCtx (← getLCtx) (← getRef)
    let m ← i.read M
    let facts ← i.facts m
    let kp ← match facts.kp, facts.zf, facts.zfc with
      | some k, _, _ => pure k
      | _, some z, _ => mkAppM ``ZF.modelsKP #[z]
      | _, _, some c => mkAppM ``ZF.modelsKP #[← mkAppM ``ZFC.models_zf_l #[c]]
      | _, _, _ => throwErrorAt M "缺少该模型的 KP 证据"
    let proof ← Term.exprToSyntax (← mkAppM ``KP.exists_empty #[kp])
    evalTactic (← `(tactic| obtain_dep ⟨$D:ident, $h:ident⟩ := $proof))

declare_syntax_cat wCarrier
syntax "𝒫" "(" term ")" : wCarrier
syntax "⋃" term:max : wCarrier
syntax "{" term "}" : wCarrier
syntax "{" term "," term "}" : wCarrier
syntax (priority := high) term:max " ∪ " "{" term "}" : wCarrier
syntax term:max " ×ₖ " term:max : wCarrier
syntax term:max " ⟶ " term:max : wCarrier
syntax term:max " ∪ " term:max : wCarrier
syntax term:max " × " term:max : wCarrier
syntax "ranₛ" "(" term ")" : wCarrier

private inductive Form where
  | power | union | singleton | pair | insert | join | prod | kprod | fnSpace | range

private def unpack (s : Syntax) : TacticM (Form × Syntax × Option Syntax) := do
  match s with
  | `(wCarrier| 𝒫($a:term)) => return (.power,a,none)
  | `(wCarrier| ⋃$a:term) => return (.union,a,none)
  | `(wCarrier| {$a:term}) => return (.singleton,a,none)
  | `(wCarrier| {$a:term, $b:term}) => return (.pair,a,some b)
  | `(wCarrier| $a:term ∪ {$b:term}) => return (.insert,a,some b)
  | `(wCarrier| $a:term ×ₖ $b:term) => return (.kprod,a,some b)
  | `(wCarrier| $a:term ⟶ $b:term) => return (.fnSpace,a,some b)
  | `(wCarrier| $a:term ∪ $b:term) => return (.join,a,some b)
  | `(wCarrier| $a:term × $b:term) => return (.prod,a,some b)
  | `(wCarrier| ranₛ($a:term)) => return (.range,a,none)
  | _ => throwUnsupportedSyntax

private structure Carrier where
  (spec pred : Expr)
  proof? : Option Expr := none

/-- 取值域时，函数图和定义域必须指向同一编码下的同一对象。 -/
private def Ctx.range? (c : Ctx) (I : Coding) (explicit := false) : MetaM (Option Expr) := do
  let some z := c.f.getZF c.b | return none
  let agree := if explicit then checkArgument else c.i.agree
  let mut hf := none
  let mut hd := none
  for d in c.i.anchors do
    let t := d.type
    let a := t.getAppArgs
    unless (← agree a[0]! c.b.m) && (← agree a[2]! I.interp) do continue
    if t.isAppOf ``SetTheory.Structure.IsDomainOf then
      if ← agree a[4]! c.b.src then hd := some (a[3]!,d.val)
    if ← agree a[3]! c.b.src then
      if t.isAppOf ``SetTheory.Structure.IsSetFunction then hf := some d.val
      if let some fn := d.function? then
        hf := some (mkProj ``And 0 fn)
        hd := some (a[4]!,mkProj ``And 0 (mkProj ``And 1 fn))
  let some h := hf | return none
  let some (X,H) := hd | return none
  return some (c.b.app ``ZF.exists_range_of_setFunction #[z,I.conv,I.interp,c.b.src,X,h,H])

private def Ctx.carrier (c : Ctx) (ref : Syntax) (f : Form) (y : Option Expr) : TacticM Carrier := do
  let b := c.b
  let x := b.src
  let v := mkBVar 0
  let kp := c.f.getKP b
  let z := c.f.getZF b
  let (spec,make) ← match f with
    | .power => pure (b.app ``SetTheory.Structure.IsPowerSetOf #[v,x],
        z.map fun h => b.app ``ZF.exists_powerSet #[h,x])
    | .union => pure (b.app ``SetTheory.Structure.IsUnionOf #[v,x],
        kp.map fun h => b.app ``KP.exists_union #[h,x])
    | .singleton => pure (b.app ``SetTheory.Structure.IsSingletonOf #[v,x],
        kp.map fun h => b.app ``KP.exists_singleton #[h,x])
    | .pair =>
      let p := Op.disj.prop (b.eq v x) (b.eq v y.get!)
      return ⟨b.members `z p,p,kp.map fun h => b.app ``KP.exists_pair #[h,x,y.get!]⟩
    | .join => pure (b.app ``SetTheory.Structure.IsUnionOfTwo #[v,x,y.get!],
        kp.map fun h => b.app ``KP.exists_unionOfTwo #[h,x,y.get!])
    | .insert | .kprod => do
      let some h := kp | throwErrorAt ref "向集合添入元素或构造 Kuratowski 积需要 KP"
      let name := match f with | .insert => ``KP.exists_insert | _ => ``KP.kprod_exists_l
      let proof := b.app name #[h,x,y.get!]
      let type ← inferType proof
      let .lam _ _ spec _ := type.appArg! | throwErrorAt ref "存在定理没有给出载体刻画"
      let some (_,pred) := spec.bindingBody!.iff? | throwErrorAt ref "载体缺少成员等价式"
      return ⟨spec,pred,some proof⟩
    | .prod | .range | .fnSpace => do
      let I ← match c.hint with
        | some I => pure I
        | none => c.i.pick b (← c.i.codings b) none ref none (match f with | .range => some x | _ => none)
      match f with
      | .fnSpace => pure (b.app ``SetTheory.Structure.IsFunctionSpace #[I.conv,I.interp,v,x,y.get!],
          z.map fun h => b.app ``ZF.exists_functionSpace #[h,I.conv,I.interp,x,y.get!])
      | .range => pure (b.app ``SetTheory.Structure.IsRangeOf #[I.conv,I.interp,v,x], ← c.range? I)
      | _ => pure (b.app ``SetTheory.Structure.IsCartesianProduct #[I.conv,I.interp,v,x,y.get!],
          z.map fun h => b.app ``ZF.exists_cartesianProduct #[h,I.conv,I.interp,x,y.get!])
  let some raw ← unfoldDefinition? spec | throwErrorAt ref "成员规格无法展开"
  return ⟨spec,raw.bindingBody!.appArg!,make⟩

private def Ctx.known? (c : Ctx) (a : Carrier) : TacticM (Option (Expr × Expr)) := do
  let i := c.i
  let name := a.spec.getAppFn.constName?
  let mut found := none
  let record := fun (old : Option (Expr × Expr)) (v h : Expr) => do
    if let some (w,_) := old then
      unless ← i.agree w v do
        throwError "有两个符合刻画的对象 {w} 和 {v}，请直接使用选定的对象名"
    return some (v,h)
  for d in i.sets do
    if d.type.getAppFn.constName? != name then continue
    let j := if d.type.isAppOf ``SetTheory.Structure.IsCartesianProduct ||
        d.type.isAppOf ``SetTheory.Structure.IsFunctionSpace ||
      d.type.isAppOf ``SetTheory.Structure.IsRangeOf then 3 else 1
    let v := d.type.getAppArgs[j]!
    let expected := a.spec.instantiate1 v
    if expected == d.type || (← same expected d.type) then
      found ← record found v d.val
  for d in i.rules do
    let t := d.type.bindingBody!
    let some (lhs,rhs) := t.iff? | continue
    if !lhs.isAppOfArity ``SetTheory.Structure.mem 3 || lhs.appFn!.appArg! != mkBVar 0 then continue
    if lhs.appArg!.hasLooseBVars || rhs != a.pred || d.type.bindingDomain! != c.b.dom then continue
    if ← i.agree lhs.appFn!.appFn!.appArg! c.b.m then
      found ← record found lhs.appArg! d.val
  return found

/-- 当理论证据来自结构字段或局部记号时，仍需核实它属于当前模型。 -/
def runCarrier (D h : Ident) (s : Syntax) (sub : Option (Ident × Syntax)) (useI : Option (TSyntax `term))
    (via? : Option Term := none) :
    TacticM Unit := withMainContext do
  let g ← getMainGoal
  let (f,X,Y) ← unpack s
  let c ← contextFor X useI
  let c ← match via? with
    | some arg => pure {c with f := ← c.i.facts c.b.m (some arg)}
    | none => pure c
  let b := c.b
  let a ← c.carrier s f (← Y.mapM fun t => c.i.read t b.dom)
  let existing ← c.known? a
  if let some (v,hv) := existing then
    trace[witness] "复用对象 {v} 和成员刻画 {hv}"
    if sub.isNone then
      let next := mkLet D.getId b.dom v (mkLet h.getId a.spec hv (← g.getType))
      return ← introduce g #[D,h] next id
  let proof ← match existing,a.proof? with
    | some (v,hv), _ =>
      let spec := mkLambda D.getId .default b.dom a.spec
      pure (mkApp4 (mkConst ``Exists.intro [b.u.succ]) b.dom spec v hv)
    | _, some proof => pure proof
    | none, none => throwErrorAt s "当前模型缺少相应的集合存在性或已知成员刻画"
  let some (x,p) := sub | return ← giveKnown g b D h a.spec proof
  let r ← filter c x p
  let P := mkLambda x.getId .default b.dom a.pred
  let w := b.app ``View.cut_l #[P,mkLambda x.getId .default b.dom r.prop,proof,r.apply]
  give g b D h (b.members x.getId (Op.conj.prop a.pred r.prop)) w
syntax "obtainₛ " ident ", " ident " := " "⟪" wCarrier "⟫" (" using " term)? : tactic
syntax "obtainₛ " ident ", " ident " := " "⟪" ident " ∈ " wCarrier " | "
    setFormula "⟫" (" using " term)? : tactic

elab_rules : tactic
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪$s:wCarrier⟫ $[using $I:term]?) =>
  runCarrier D h s none I
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪$x:ident ∈ $s:wCarrier | $p:setFormula⟫ $[using $I:term]?) =>
  runCarrier D h s (some (x,p.raw)) I

/-- 从序列、递归或记录的投影中取回函数图。仅接受所指图的实际定义域证据。 -/
private def runRange (D h : Ident) (F : Term) (hint : Option Term) (args : Array Term) :
    TacticM Unit := withMainContext do
  let c ← contextFor F hint
  let b := c.b
  let mut i := {c.i with anchors := #[], pairs := #[]}
  let mut facts := c.f
  for arg in args do
    let v ← i.read arg
    let t ← expose (← instantiateMVars (← inferType v))
    if t.isAppOfArity ``SetTheory.Structure.Models 2 then
      facts ← i.fromModels b.m v t arg
      continue
    if t.isForall then
      let some (left,_) := t.bindingBody!.iff? | throwErrorAt arg "需要定义域的成员刻画"
      unless left.isAppOfArity ``SetTheory.Structure.mem 3 && !left.appArg!.hasLooseBVars do
        throwErrorAt arg "无法确定定义域"
      let code ← i.pick b (← i.codings b) c.hint arg none (some b.src)
      let dom := b.app ``SetTheory.Structure.IsDomainOf #[code.conv,code.interp,left.appArg!,b.src]
      unless ← isDefEq t dom do throwErrorAt arg "与指定函数图的定义域不符"
      i := i.collect v dom
    else
      let mut next := i.collect v t
      if next.anchors.size == i.anchors.size then
        -- 序列和递归记录常将函数性、定义域并列放在同一字段。
        let pair ← whnf t
        unless pair.isAppOfArity ``And 2 do throwErrorAt arg "需要函数图或定义域的证据"
        for j in [:2] do
          let field := mkProj ``And j v
          next := next.collect field (← expose (← instantiateMVars (← inferType field)))
        if next.anchors.size == i.anchors.size then throwErrorAt arg "该字段未提供函数性或定义域"
      i := next
  let code ← i.pick b (← i.codings b) c.hint F none (some b.src)
  let some proof ← ({c with i, f := facts}).range? code true | throwErrorAt F "缺少该函数图、其定义域或模型的 ZF 证据"
  let spec := b.app ``SetTheory.Structure.IsRangeOf #[code.conv,code.interp,mkBVar 0,b.src]
  giveKnown (← getMainGoal) b D h spec proof

syntax (priority := high) "obtainₛ " ident ", " ident " := " "⟪" wCarrier "⟫"
    (" using " term:max)? &" via " term,+ : tactic

elab_rules : tactic
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪$s:wCarrier⟫ $[using $I:term]? via $args:term,*) => do
  if let `(wCarrier| ranₛ($F:term)) := s then
    return ← runRange D h F I args.getElems
  let #[arg] := args.getElems | throwErrorAt s "载体构造只需一份模型证据"
  runCarrier D h s none I (some arg)

end YesMetaZFC.SetTheory.Witness
