import Lean.Elab.Command
import Lean.Elab.Binders
import Lean.ScopedEnvExtension
import Lean.Meta.CollectFVars
import Lean.Util.Sorry
import Lean.Util.CollectLevelParams
import Lean.Meta.Tactic.TryThis

/-!
# 定义和定理签名的局部参数推断

随 `YesMetaZFC.Tactic.Core` 提供。普通 `def` 和 `theorem` 不受影响。
`slotsₛ T [h, g]` 显式登记来源，`defₛ` 和 `theoremₛ` 记住本节写出的圆括号参数类型。
参数推断只用签名。`exposeₛ` 可在命题定义中指定存在见证，保留其余量词和条件。
-/

/-!
## 一　签名参数的词法作用域

登记的是一个已经声明的参数类型和它的依赖。每次使用都在新签名中重新绑定，
不保存旧声明的局部变量、元变量或证明值。名字索引不产生任何新数学前提。
-/

namespace LexicalSlots
open Lean Elab Meta Command

initialize registerTraceClass `slots
initialize registerTraceClass `slots.detail
initialize registerTraceClass `slots.edits

register_option slots.maxTries : Nat := {
  defValue := 16
  descr := "单个槽位最多尝试的不同参数类型。达到上限仍有候选时要求显式消歧。"
}

register_option slots.headerTries : Nat := {
  defValue := 16
  descr := "签名仍有歧义时最多检验的整条声明类型数，零表示关闭。"
}

register_option slots.naming : Bool := {
  defValue := true
  descr := "使用仓库的模型、解释、理论、下标与定理命名约定。"
}

register_option slots.learn : Bool := {
  defValue := true
  descr := "在当前作用域登记定义和定理的普通参数，保留跨声明复用时的依赖次序。"
}

register_option slots.preview : Bool := {
  defValue := false
  descr := "整篇预览时，后续建议只依赖前文简写后仍明确登记的参数。"
}

/-- 参数的约束保留为指向前面依赖的 de Bruijn 下标。 -/
structure Dep where
  name : Name
  bi : BinderInfo
  pos : Nat
  canInsert : Bool
  fixed : Bool
  type : Expr
  deriving Inhabited

structure Slot where
  source : Name
  param : Name
  key : Name
  levels : List Name
  deps : Array Dep
  body : Expr
  context : Array Name
  pos : Nat
  direct : Array Name
  owner : Option (Nat × Nat)
  origin : Option Nat := none
  deriving Inhabited

abbrev Renames := NameMap Name

def rename (m : Renames) (a : Name) := (m.find? a).getD a

def head (e : Expr) : Name := e.consumeMData.getAppFn.constName?.getD .anonymous

/-- 区分本库的模型、解释和同名的普通集合。 -/
def isStructure (t : Expr) : Bool :=
  let f := head t
  f == `YesMetaZFC.SetTheory.Structure || f == `YesMetaZFC.Logic.FirstOrder.Structure

def isConv (t : Expr) := head t == `YesMetaZFC.SetTheory.Definitional.Project.OrderedPairConvention
def isInterp (t : Expr) := head t == `YesMetaZFC.SetTheory.Definitional.Project.OrderedPairConvention.Interpretation
def isDom (t : Expr) := head t == `YesMetaZFC.SetTheory.Structure.Domain

def nameText : Name → String
  | .str _ s => s
  | _ => ""

/-- 真实的 Models 约束决定理论，Z 和 CM 等局部名字自身没有公理含义。 -/
def theory (e : Expr) : Name :=
  let t := e.consumeMData
  if !t.isAppOfArity `YesMetaZFC.SetTheory.Structure.Models 2 then .anonymous
  else match t.appArg!.consumeMData.constName? with
    | some `YesMetaZFC.SetTheory.ZF => `ZF
    | some `YesMetaZFC.SetTheory.ZFC => `ZFC
    | some `YesMetaZFC.SetTheory.KP => `KP
    | some `YesMetaZFC.SetTheory.KPi => `KPi
    | some `YesMetaZFC.SetTheory.ZFDC => `ZFDC
    | _ => .anonymous

/-- 只认明确的约定。h、h₁、p、q 不是可推广的假设族。 -/
def theoryName (n : Name) : Option (Name × Name) := do
  let s := nameText n
  guard (s.startsWith "h")
  let x := (s.drop 1).toString
  for t in [`ZF, `KP, `KPi, `ZFC, `ZFDC] do
    let suffix := nameText t
    if x == suffix then return (t,.anonymous)
    if x.endsWith suffix then
      let m := Name.mkSimple (x.dropEnd suffix.length).toString
      if [`M,`N,`ℳ,`𝒩,`𝒱].contains m then return (t,m)
  none

def isIndex (c : Char) :=
  ('₀' ≤ c && c ≤ '₉') || c == 'ᵢ' || c == 'ⱼ' || c == 'ₙ'

/-- 把有明确对象的假设 hα₁ 分成 hα 与 α₁。不改大小写，不跨词根。 -/
def family (n : Name) : Option (Name × Name) := do
  let s := nameText n
  guard (s.startsWith "h" && s.length > 1)
  let obj := (s.drop 1).toString
  let base := (obj.dropEndWhile isIndex).toString
  guard (base.length == 1 && !isIndex base.front)
  return (Name.mkSimple ("h" ++ base), Name.mkSimple obj)

def Slot.arg? (s : Slot) (e : Expr) : Option Dep := do
  let .bvar j := e.consumeMData | none
  guard (j < s.deps.size)
  s.deps[s.deps.size - 1 - j]?

def Slot.hasArg (s : Slot) (x : Name) : Bool :=
  s.body.getAppArgs.any fun a => (s.arg? a).any (·.name == x)

def Slot.omega (s : Slot) : Bool :=
  s.body.isAppOfArity `YesMetaZFC.SetTheory.Structure.IsOmega 2 &&
    (s.arg? s.body.appArg!).any fun a => a.name == `ω || a.name == `w

/-- 一阶结构满足理论时，倒数第二个参数是结构，最后一个参数是原理论。 -/
def Slot.foModel? (s : Slot) : Option Dep := do
  guard (s.body.isAppOfArity `YesMetaZFC.Logic.FirstOrder.Theory.Models 3)
  let d ← s.arg? s.body.appFn!.appArg!
  guard (head d.type == `YesMetaZFC.Logic.FirstOrder.Structure)
  guard (d.name == `ℳ || d.name == `𝒩 || d.name == `𝒱)
  return d

/-- 对确切的类型角色提供备用索引。主索引永远保留原名。 -/
inductive Role where
  | model (t : Name)
  | omega
  | ext
  | foModels
  | interp
  | sub (root : Name)
  deriving BEq, Hashable, Inhabited

def Slot.roles (s : Slot) : Array Role := Id.run do
  let mut keys := #[]
  let th := theory s.body
  if !th.isAnonymous && (s.arg? s.body.appFn!.appArg!).isSome then
    keys := keys.push (.model th)
  if s.omega then keys := keys.push .omega
  if s.body.isAppOfArity `YesMetaZFC.SetTheory.Extensional 1 then keys := keys.push .ext
  if s.foModel?.isSome then keys := keys.push .foModels
  if isInterp s.body then keys := keys.push .interp
  if let some (h,x) := family s.key then
    if s.hasArg x then keys := keys.push (.sub h)
  return keys

def queryRole (n : Name) : Option Role := do
  if let some (t,_) := theoryName n then return .model t
  if n == `hω || n == `hw then return .omega
  if n == `hE || n == `hExt then return .ext
  if [`hℳ,`h𝒩,`h𝒱].contains n then return .foModels
  if [`𝕀,`𝕀ₘ,`𝕀ₙ,`I].contains n then return .interp
  let (root,_) ← family n
  guard (root != n)
  return .sub root

/-- 署名相同的槽位较多时先分组。依赖的类型可能只差一个可约缩写，故键中
只用依赖名与结果的表达式。分组只用于减少比较，命中后仍查验完整类型。 -/
private def Slot.group (s : Slot) : UInt64 :=
  s.deps.foldl (fun h d => mixHash h (hash d.name)) (hash s.body)

private abbrev Groups := PHashMap UInt64 (List Slot)

structure Bucket where
  depth : Nat
  pinned : Bool
  items : List Slot
  index : Option Groups := none
  deriving Inhabited

private def addGroup (m : Groups) (s : Slot) : Groups :=
  let k := s.group
  m.insert k (s :: m.findD k [])

private def Bucket.neighbors (b : Bucket) (s : Slot) : List Slot :=
  match b.index with
  | some m => m.findD s.group []
  | none => b.items

private def Bucket.push (b : Bucket) (s : Slot) : Bucket :=
  let index := match b.index with
    | some m => some (addGroup m s)
    | none => if b.items.length < 4 then none else some ((s :: b.items).foldl addGroup {})
  {b with items := s :: b.items, index}

structure Bank where
  exact : NameMap Bucket := {}
  -- 备用索引只记名字，取用时回到当前可见的声明。内层遮蔽也同时撤掉旧角色。
  roles : Std.HashMap Role NameSet := {}
  deriving Inhabited

structure Batch where
  depth : Nat
  pinned : Bool
  items : Array Slot
  deriving Inhabited

def insertBucket (old : Option Bucket) (b : Batch) (s : Slot) : Bucket := Id.run do
  if let some a := old then
    if a.depth == b.depth then
      if a.pinned && !b.pinned then return a
      if a.pinned == b.pinned then return a.push s
  return {depth := b.depth, pinned := b.pinned, items := [s]}

def Bank.add (bank : Bank) (b : Batch) : Bank := Id.run do
  let mut names := bank.exact
  let mut roles := bank.roles
  for s in b.items do
    names := names.insert s.key (insertBucket (names.find? s.key) b s)
    for r in s.roles do
      roles := roles.insert r ((roles[r]?.getD {}).insert s.key)
  return ⟨names,roles⟩

/-- 上下文中可以同时有公式参数和模型对象。分开保存两类来源，内层先于外层；
在同一层优先显式登记，再取与当前声明同类的来源，另一类用来补缺。 -/
structure Sources where
  theorems : Bank := {}
  definitions : Bank := {}
  deriving Inhabited

private def Sources.add (s : Sources) (which : Bool × Batch) : Sources :=
  if which.1 then {s with definitions := s.definitions.add which.2}
  else {s with theorems := s.theorems.add which.2}

initialize registry : SimpleScopedEnvExtension (Bool × Batch) Sources ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := Sources.add
  }

/-- 本条声明中的相对位置仅用作快速定位。在局部上下文再次核对名字。 -/
structure Layout where
  positions : NameMap Nat := {}
  order : Array Name := #[]
  target : Name := .anonymous
  sectionCount : Nat := 0
  total : Nat := 0
  duplicates : NameSet := {}
  chosen : NameMap Slot := {}
  defining : Bool := false
  pending : NameSet := {}
  deriving Inhabited

def Layout.push (l : Layout) (n : Name) : Layout :=
  let d := if l.positions.contains n then l.duplicates.insert n else l.duplicates
  {l with positions := l.positions.insert n l.total, order := l.order.push n, total := l.total + 1, duplicates := d}

def Layout.inner (l : Layout) (x : Name) : Bool :=
  (l.positions.find? x).any (· >= l.sectionCount)

def Layout.find? (lt : Layout) (l : LocalContext) (x : Name) : Option LocalDecl := Id.run do
  if let some k := lt.positions.find? x then
    if k < l.numIndices && !lt.duplicates.contains x then
      if let some d := l.getAt? k then
        if d.userName == x && !d.isImplementationDetail then return some d
  return l.findFromUserName? x

initialize localLayout : EnvExtension Layout ← registerEnvExtension (pure {}) (asyncMode := .local)
initialize mutualLayouts : EnvExtension (NameMap Layout) ← registerEnvExtension (pure {}) (asyncMode := .local)

def current [Monad m] [MonadEnv m] : m Sources := do
  return registry.getState (← getEnv)

/-- 计算传递依赖后按源声明次序抽象。缺少名字的依赖不在以后猜测。 -/
private def compileSlot (cv : ConstantVal) (d : LocalDecl) (m : Renames)
    (context : Array Name) (pos : Nat) (auto : Bool) : MetaM (Option Slot) := do
  let direct := Lean.collectFVars {} d.type
  let needed ← direct.addDependencies
  let mut active := #[]
  let ids ← sortFVarIds needed.fvarSet.toArray
  let mut seen : NameSet := {}
  let mut deps := #[]
  let mut args := #[]
  for v in ids do
    let p ← v.getDecl
    let name := rename m p.userName
    if seen.contains name then
      if auto then return none
      throwError "{cv.name} 的 {d.userName} 有重名依赖 {name}"
    seen := seen.insert name
    if direct.fvarSet.contains v then active := active.push name
    let data ← if p.binderInfo != .implicit || name.hasMacroScopes || name.isInternal then pure false
      else if isDom p.type || isStructure p.type || isConv p.type then pure true
      else if isInterp p.type then pure false
      else pure (!(← isProp p.type))
    deps := deps.push (Dep.mk name p.binderInfo (p.index - (d.index - pos)) data (m.contains p.userName) (p.type.abstract args))
    args := args.push (mkFVar v)
  let body := d.type.abstract args
  let levels := if cv.levelParams.length <= 1 then cv.levelParams else
    (deps.foldl (fun st d => Lean.collectLevelParams st d.type)
      (Lean.collectLevelParams {} body)).params.toList
  let mut owner := none
  for p in deps, i in [:deps.size] do
    if isDom p.type && p.type.isApp then
      if let .bvar j := p.type.appArg!.consumeMData then
        if j < i then
          owner := some (i,i-1-j)
          break
  return some ⟨cv.name,d.userName,rename m d.userName,levels,deps,body,context,pos,active,owner,none⟩

/-- 只读已经可用的签名，不等待前一定理的异步证明任务。 -/
def collect (src : Name) (only : Array Name) (m : Renames) (auto : Bool) :
    MetaM (Array Slot) := do
  let info ← getAsyncConstInfo src
  unless info.kind == .thm || info.kind == .defn do throwError "{src} 不是定义或定理"
  let cv := info.toConstantVal
  if cv.type.hasSorry then
    if auto then return #[]
    throwError "{src} 的参数类型不完整"
  let selected := only.foldl (fun (s : NameSet) a => s.insert a) {}
  forallTelescope cv.type fun xs _ => do
    let mut names : NameSet := {}
    let mut used : NameSet := {}
    let mut result := #[]
    let context ← xs.mapM fun x => do pure (rename m (← x.fvarId!.getDecl).userName)
    for x in xs, pos in [:xs.size] do
      let d ← x.fvarId!.getDecl
      let name := d.userName
      names := names.insert name
      if d.binderInfo != .default || name.isAnonymous || name.isInternal || name.hasMacroScopes then continue
      if !selected.isEmpty && !selected.contains name then continue
      if used.contains name then
        if auto then continue
        throwError "{src} 中参数 {name} 不止一个，请只选无歧义的槽位"
      used := used.insert name
      if let some s ← compileSlot cv d m context pos auto then result := result.push s
    unless auto do
      for a in only do
        unless used.contains a do throwError "{src} 中没有名为 {a} 的显式参数"
      for (a,_) in m do
        unless names.contains a do throwError "{src} 的参数表中没有 {a}"
    return result

private def Slot.quantified (s : Slot) : Expr :=
  s.deps.foldr (fun d t => mkForall d.name d.bi d.type t) s.body

/-- 相同槽位的依赖可能分别写成缩写及其展开，例如 SortContext 和 List。
只合并同名依赖、同一结果、依赖类型可由可约定义统一的方案。 -/
private def Slot.equivalent (x y : Slot) : MetaM Bool := do
  if x.levels != y.levels || x.deps.size != y.deps.size || !Expr.equal x.body y.body then return false
  let mut check := false
  for u in x.deps, v in y.deps do
    if u.name != v.name || u.bi != v.bi || u.fixed != v.fixed then return false
    if !Expr.equal u.type v.type then check := true
  if !check then return true
  withNewMCtxDepth <| withReducible <| isDefEq x.quantified y.quantified

private def uniqueSlots (bank : Bank) (depth : Nat) (pin : Bool) (xs : Array Slot) :
    MetaM (Array Slot) := do
  let mut out := #[]
  for s in xs do
    if let some b := bank.exact.find? s.key then
      if b.depth == depth && b.pinned == pin && (← (b.neighbors s).anyM (Slot.equivalent s)) then continue
    out := out.push s
  return out

def record (src : Name) (only : Array Name) (m : Renames := {}) (pin := true)
    (origin : Option Nat := none) (defining := false) : CommandElabM Unit := do
  if !pin && only.isEmpty then return
  let depth := (← getScopes).length
  let sources ← current
  let bank := if defining then sources.definitions else sources.theorems
  let items ← liftTermElabM do
    let xs ← collect src only m (!pin)
    if xs.isEmpty && pin then throwError "{src} 没有可登记的显式参数"
    uniqueSlots bank depth pin xs
  if items.isEmpty then return
  if pin then
    let mut seen : NameSet := {}
    for s in items do
      if seen.contains s.key then throwError "重命名后有重复的参数 {s.key}"
      seen := seen.insert s.key
      if let some old := bank.exact.find? s.key then
        if old.depth == depth && old.pinned then
          throwError "{s.key} 在本层已有显式来源 {old.items.head!.source}，可另开 section 或改名"
  trace[slots.detail] "登记 {src}，显式指定 {pin}，共 {items.size} 项"
  let items := if origin.isSome then items.map fun s => {s with origin} else items
  registry.add (defining,⟨depth,pin,items⟩) .local

syntax "slotsₛ " ident (" [" ident,+ "]")? (" (" ident " := " ident ")")* : command
elab_rules : command
  | `(slotsₛ $src:ident $[[$ids:ident,*]]? $[($xs:ident := $ys:ident)]*) => do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
    let chosen := (ids.map fun as => as.getElems.map (·.getId)).getD #[]
    let mut m := {}
    for x in xs, y in ys do
      if (m : Renames).contains x.getId then throwErrorAt x "参数 {x} 重复改名"
      m := m.insert x.getId y.getId
    record n chosen m

end LexicalSlots

/-! ## 二　从命名角色定位参数，再由实际依赖消歧 -/
namespace LexicalSlots
open Lean Elab Meta

/-- 只对同一类对象使用仓库两种符号。C、I、N 也可以是普通集合，先检查源类型。 -/
def alternate (x : Name) (ty : Expr) : Option Name := do
  if isStructure ty then
    match x with
    | `M => return `ℳ
    | `ℳ => return `M
    | `N => return `𝒩
    | `𝒩 => return `N
    | _ => none
  else if isConv ty then
    match x with
    | `C => return `𝒞
    | `𝒞 => return `C
    | _ => none
  else if isInterp ty then
    match x with
    | `I => return `𝕀
    | `𝕀 => return `I
    | _ => none
  else none

def Bank.lookup (t : Bank) (x : Name) (naming : Bool) : Option Bucket := do
  if let some b := t.exact.find? x then return b
  guard naming
  let r ← queryRole x
  let keys ← t.roles[r]?
  let mut chosen : Option Bucket := none
  for k in keys do
    let some b := t.exact.find? k | continue
    if let some c := chosen then
      if c.depth > b.depth || (c.depth == b.depth && c.pinned && !b.pinned) then continue
    let items := b.items.filter (fun s => s.roles.contains r)
    if items.isEmpty then continue
    match chosen with
    | some c =>
      if c.depth != b.depth || c.pinned != b.pinned then chosen := some {b with items}
      else chosen := some {c with items := items ++ c.items}
    | none => chosen := some {b with items}
  chosen

/-- 同一依赖表只参与一次。保留所有类型不同的来源，让签名消歧。 -/
private def mergeCandidates (main next : Bucket) : Bucket :=
  let items := next.items.filter fun b => !(main.neighbors b).any fun a =>
    a.levels == b.levels && Expr.equal a.body b.body && a.deps.size == b.deps.size &&
    (a.deps.zip b.deps).all fun (u,v) =>
      u.name == v.name && u.bi == v.bi && u.fixed == v.fixed && Expr.equal u.type v.type
  if items.isEmpty then main else {main with items := main.items ++ items, index := none}

/-- 插入隐式参数时优先同类声明的书写次序。判断类型时核对同层的两类来源。 -/
def Sources.lookup (s : Sources) (x : Name) (naming : Bool) (defining := false)
    (all := false) : Option Bucket :=
  if s.definitions.exact.isEmpty then s.theorems.lookup x naming
  else if s.theorems.exact.isEmpty then s.definitions.lookup x naming
  else
    match s.theorems.lookup x naming,s.definitions.lookup x naming with
    | some a,some b =>
      if a.depth != b.depth then some (if a.depth > b.depth then a else b)
      else if a.pinned then some a
      else
        let (main,next) := if defining then (b,a) else (a,b)
        some (if all then mergeCandidates main next else main)
    | a,none => a
    | none,b => b

def Sources.candidates (s : Sources) (x : Name) (naming : Bool) (defining := false) : Option Bucket :=
  s.lookup x naming defining true

/-- 只改动由查询明确指出的那一个对象，其余依赖仍按原名绑定。 -/
structure Change where
  fromName : Name := .anonymous
  toName : Name := .anonymous
  deriving Inhabited

def Change.apply (a : Change) (x : Name) :=
  if a.fromName == x && !a.toName.isAnonymous then a.toName else x

def Slot.change (s : Slot) (id : Name) (naming : Bool) : Option Change := do
  if !naming then return {}
  if let some (th,m) := theoryName id then
    guard (theory s.body == th)
    if !m.isAnonymous then
      let d ← s.arg? s.body.appFn!.appArg!
      return ⟨d.name,m⟩
  if id == `𝕀ₘ || id == `𝕀ₙ then
    guard (isInterp s.body && s.body.isApp)
    let d ← s.arg? s.body.appArg!
    return ⟨d.name,if id == `𝕀ₘ then `ℳ else `𝒩⟩
  if id == s.key then return {}
  if [`hℳ,`h𝒩,`h𝒱].contains id then
    let m ← s.foModel?
    return ⟨m.name, Name.mkSimple ((nameText id).drop 1).toString⟩
  if id == `hω && s.omega then
    let d ← s.arg? s.body.appArg!
    return ⟨d.name,`ω⟩
  if let some (root,dst) := family id then
    if let some (other,src) := family s.key then
      if root == other && src != dst && s.hasArg src then return ⟨src,dst⟩
  return {}

/-- 依据 ProofNaming 中的数学角色给出弱提示。只有确切的模型及参数类型能够通过统一。 -/
private def roleHint (x : Name) (s : Slot) : Nat := Id.run do
  let n := nameText x
  let f := nameText (head s.body)
  let mut w := 0
  if n.startsWith "h" && n.length > 1 && s.direct.contains (Name.mkSimple (n.drop 1).toString) then
    w := 2
  if [`hω,`hw].contains x && f == "IsOmega" then w := w+3
  if [`hα,`hβ,`hγ,`hδ,`hξ,`hη,`hθ].contains x && f == "IsOrdinal" then w := w+1
  if ["hκ","hλ","hμ"].contains n && f.contains "Cardinal" then w := w+1
  if [`hφ,`hψ,`hχ].contains x && f.contains "Closed" then w := w+1
  if [`hE,`hExt].contains x && f == "Extensional" then w := w+1
  if [`hℳ,`h𝒩,`h𝒱].contains x && s.foModel?.isSome then w := w+2
  if [`hM,`hN,`Z,`CM,`CN].contains x && !((theory s.body).isAnonymous) then w := w+1
  if x == `ρ && f == "Env" then w := w+1
  if x == `Γ && f == "Context" then w := w+1
  if [`𝕀,`I,`𝕀ₘ,`𝕀ₙ].contains x && f == "Interpretation" then w := w+2
  if [`ℳ,`M,`𝒩,`N].contains x && f == "Structure" then w := w+2
  if [`φ,`ψ,`χ].contains x && f.contains "Formula" then w := w+1
  if [`s,`t,`u].contains x && f == "Term" then w := w+1
  return w

/-- 同命名空间、同词根、同层、前置参数重合和局部依赖的接近程度共同决定试探顺序。
得分不构成消歧。若两个不等价的候选均符合声明，仍需作者指明。 -/
def priority (id target : Name) (lt : Layout) (s : Slot) : Nat := Id.run do
  let mut w := 10 * roleHint id s
  if let some c := s.change id true then
    if !c.toName.isAnonymous then
      if c.fromName == c.toName then w := w+600
      else if s.deps.any (fun d => d.name == c.fromName && alternate d.name d.type == some c.toName) then
        w := w+500
  if !target.isAnonymous then
    let a := nameText target
    let b := nameText s.source
    if target.getPrefix == ((privateToUserName? s.source).getD s.source).getPrefix then w := w+30
    if (a.endsWith "_l" || a.endsWith "_m" || a.endsWith "_d") && a.takeEnd 2 == b.takeEnd 2 then
      w := w+10
    if a.contains '_' && a.takeWhile (· != '_') == b.takeWhile (· != '_') then w := w+20
  let k := (lt.positions.find? id).getD lt.total
  if k == 0 then return w
  let mut common := 0
  for j in [:s.pos] do
    if (lt.positions.find? s.context[j]!).any (· < k) then common := common+1
  w := w + 100 * common / max 1 (s.pos+k-common)
  for j in [:min 4 (min s.pos k)] do
    if lt.order[k-1-j]! != s.context[s.pos-1-j]! then break
    w := w+10
  for a in s.direct do
    if (lt.positions.find? a).any (fun j => j < k && k <= j+3) then w := w+20
  return w

def rank (id target : Name) (lt : Layout) (xs : List Slot) (naming : Bool) : List Slot :=
  if naming && xs matches _ :: _ :: _ then
    ((xs.map fun s => (priority id target lt s,s)).mergeSort (fun a b => a.1 >= b.1)).map Prod.snd
  else xs

structure Plan where
  spec : Slot
  locals : Array LocalDecl
  deriving Inhabited

inductive Problem where
  | missing (s : Slot) (x : Name)
  | conflict (s : Slot) (x : Name)
  | role (s : Slot)
  | merge (s : Slot) (x : Name)
  deriving Inhabited

def Problem.message : Problem → MessageData
  | .missing s x => m!"{s.source} 的 {s.param} 需要前置参数 {x}"
  | .conflict s x => m!"{x} 的类型与 {s.source} 中 {s.param} 的依赖不符"
  | .role s => m!"{s.source} 中 {s.param} 的实际类型与所请求的命名角色不符"
  | .merge s x => m!"{s.source} 的两个不同参数都指向了 {x}，请显式写出本次类型"

def Layout.locate (lt : Layout) (l : LocalContext) (x : Name) (p : Dep) (naming rigid : Bool) :
    Option LocalDecl := Id.run do
  if !naming || p.fixed then return lt.find? l x
  let some y := alternate x p.type | return lt.find? l x
  let direct := lt.find? l x
  if !rigid && !lt.inner x && lt.inner y then
    if let some a := lt.find? l y then
      if head a.type == head p.type then return some a
  if direct.isSome then return direct
  let some a := lt.find? l y | return none
  -- C、I、N 可以是待推断的普通对象，不能先让缩写占用未知的类型。
  if a.type.isMVar && (isConv p.type || isInterp p.type || isStructure p.type) then return none
  return some a

private def literal (s : Slot) (id : Name) (l : LocalContext) (lt : Layout) (naming : Bool) : Except Problem Plan := do
  let some shift := s.change id naming | throw (.role s)
  let mut vars := #[]
  let mut seen : FVarIdSet := {}
  for p in s.deps do
    let x := shift.apply p.name
    if p.fixed && x != p.name then throw (.role s)
    let d := lt.locate l x p naming (shift.fromName == p.name)
    let some d := d | throw (.missing s x)
    if seen.contains d.fvarId then throw (.merge s x)
    seen := seen.insert d.fvarId
    vars := vars.push d
  return ⟨s,vars⟩

def Dep.background (d : Dep) :=
  !d.fixed && (isStructure d.type || isConv d.type || isInterp d.type)

/-- 从已知对象的类型读取结构、编码约定或解释。只接受同一类型头、同一位置的
实际局部常量。被显式改名的参数和当前可见的同名参数不能借此被改写。 -/
private def anchored (s : Slot) (shift : Change) (l : LocalContext) (lt : Layout) :
    MetaM (Except Problem Plan) := do
  let mut values := s.deps.map fun p => lt.locate l (shift.apply p.name) p true (shift.fromName == p.name)
  let mut i := s.deps.size
  while i != 0 do
    i := i - 1
    let p := s.deps[i]!
    if p.fixed && shift.apply p.name != p.name then return .error (.role s)
    if values[i]!.isNone && p.background && isInterp p.type && p.type.isApp &&
        [`I,`𝕀].contains p.name then
      if let .bvar j := p.type.appArg!.consumeMData then
        if j < i then
          if let some m := values[i-1-j]! then
            let sym := if [`ℳ,`M].contains m.userName then `𝕀ₘ
              else if [`𝒩,`N].contains m.userName then `𝕀ₙ else Name.anonymous
            if !sym.isAnonymous then values := values.set! i (lt.find? l sym)
    let some x := values[i]! | return .error (.missing s (shift.apply p.name))
    let a := p.type.consumeMData
    unless a.isApp && a.getAppFn.isConst do continue
    let b := (← instantiateMVars x.type).consumeMData
    unless b.isAppOfArity a.getAppFn.constName! a.getAppNumArgs do continue
    for t in a.getAppArgs, v in b.getAppArgs do
      let .bvar j := t.consumeMData | continue
      if j >= i then continue
      let k := i-1-j
      let q := s.deps[k]!
      if !q.background || q.name == shift.fromName || values[k]!.isSome then continue
      let .fvar fv := v.consumeMData | continue
      let some arg := l.find? fv | continue
      if arg.isImplementationDetail || head arg.type != head q.type then continue
      unless (lt.find? l arg.userName).any (·.fvarId == arg.fvarId) do continue
      values := values.set! k (some arg)
  let mut seen : FVarIdSet := {}
  let mut vars := #[]
  for d in values do
    let some d := d | unreachable!
    if seen.contains d.fvarId then return .error (.merge s d.userName)
    seen := seen.insert d.fvarId
    vars := vars.push d
  trace[slots.detail] "利用当前对象的类型恢复 {s.source} 的背景参数 {vars.map (·.userName)}"
  return .ok ⟨s,vars⟩

def prepare (s : Slot) (id : Name) (l : LocalContext) (lt : Layout) (naming : Bool) :
    MetaM (Except Problem Plan) := do
  let result := literal s id l lt naming
  if naming then
    if let .error (.missing _ x) := result then
      if s.deps.any (fun p => p.name == x && p.background) then
        if let some shift := s.change id true then return ← anchored s shift l lt
  return result

/-- 同一参数的宇宙只在这次尝试内共享。先按真实类型统一，再返回参数类型。 -/
def Plan.instantiate (p : Plan) (names : List Name) : MetaM (Except Problem Expr) := do
  let s := p.spec
  -- 同一作用域中，独立于前置对象的 V.{u} 须保留 u，不与 V.{u+1} 混为一谈。
  let mut fixed := true
  for d in s.deps, x in p.locals do
    if d.type.hasLevelParam then
      let t ← instantiateMVars x.type
      if !t.isMVar then
        fixed := false
        break
  let us ← s.levels.mapM fun n =>
    if fixed && names.contains n then pure (Level.param n) else mkFreshLevelMVar
  let mut args := #[]
  for d in s.deps, x in p.locals do
    let want := (d.type.instantiateLevelParams s.levels us).instantiateRev args
    if x.type != want && !(← isDefEq x.type want) then return .error (.conflict s x.userName)
    args := args.push x.toExpr
  -- 沿用当前宇宙时保持原类型的语法结构，避免重写 max 等级而丢失共享。
  let mut ident := true
  for u in us, n in s.levels do
    if (← instantiateLevelMVars u) != Level.param n then
      ident := false
      break
  let body := if ident then s.body else s.body.instantiateLevelParams s.levels us
  return .ok (body.instantiateRev args)

def Plan.same (x y : Plan) : Bool := Id.run do
  if x.locals.size != y.locals.size || x.spec.levels != y.spec.levels ||
      !Expr.equal x.spec.body y.spec.body then return false
  for a in x.locals, b in y.locals, c in x.spec.deps, d in y.spec.deps do
    if a.fvarId != b.fvarId || !Expr.equal c.type d.type then return false
  return true

/-- 两个方案可能分别来自 M 和 N。改名后只有实际实参、实例化结果及对所有
局部类型的约束均一致时才视为同一个。未解的元变量不能越过分支边界。 -/
private def agrees (winner : Plan) (prevType : Expr) (state : Meta.SavedState)
    (p : Plan) (ty : Expr) : MetaM Bool := do
  if winner.locals.size != p.locals.size then return false
  for a in p.locals, b in winner.locals do
    if a.fvarId != b.fvarId then return false
  let right ← instantiateMVars ty
  if right.hasMVar then return false
  let mut constrained := #[]
  for d in p.locals do
    if d.type.hasMVar then
      let fixed ← instantiateMVars d.type
      if fixed.hasMVar then return false
      constrained := constrained.push (d.type,fixed)
  let here ← Meta.saveState
  state.restore
  try
    if !Expr.equal (← instantiateMVars prevType) right then return false
    for (t,v) in constrained do
      if !Expr.equal (← instantiateMVars t) v then return false
    return true
  finally here.restore

inductive Answer where
  | found (p : Plan) (ty : Expr) (attempts : Nat)
  | reject (p : Problem)
  | many (a b : Plan) (pending : Bool)
  | limit (tried : Nat)
  | unknown

private def Plan.pending (p : Plan) : MetaM Bool := do
  for d in p.locals do
    if d.type.hasExprMVar && (← instantiateMVars d.type).hasExprMVar then return true
  return false

/-- 模型投影的廉价矛盾判定。只比较直接来自两个普通局部常量的 Domain，
对 let 别名、未定模型和复合表达式仍使用 Lean 统一。 -/
private def prune (s : Slot) (id : Name) (lt : Layout) (l : LocalContext)
    (naming : Bool) : MetaM Bool := do
  let some (i,j) := s.owner | return false
  let d := s.deps[i]!
  let m := s.deps[j]!
  let x := if s.key == id then d.name else ((s.change id naming).getD {}).apply d.name
  let some obj := lt.find? l x | return false
  let t ← if obj.type.hasExprMVar then instantiateMVars obj.type else pure obj.type
  unless t.isAppOfArity `YesMetaZFC.SetTheory.Structure.Domain 1 do return false
  let .fvar fv := t.appArg!.consumeMData | return false
  let some a := l.find? fv | return false
  let some b := lt.locate l m.name m naming false | return false
  return a.fvarId != b.fvarId && !a.isLet && !b.isLet && isStructure a.type && isStructure b.type

/-- 每个候选从同一份元变量状态开始。冲突和预算耗尽均不能提交部分结果。 -/
def solve (bucket : Bucket) (id target : Name) (levels : List Name)
    (site : Option Layout := none) : MetaM Answer := do
  let opts ← getOptions
  let naming := slots.naming.get opts
  let l ← getLCtx
  let lt := site.getD (localLayout.getState (← getEnv))
  let cap := slots.maxTries.get opts
  if bucket.items.isEmpty then return .unknown
  if cap == 0 then return .limit 0
  let candidates ← if bucket.items.tail.isEmpty then pure bucket.items
    else bucket.items.filterM fun s => return !(← prune s id lt l naming)
  if candidates.isEmpty then
    let s := bucket.items.head!
    return .reject (.conflict s ((s.owner.map fun (i,_) => s.deps[i]!.name).getD id))
  if let [s] := candidates then
    let p ← match ← prepare s id l lt naming with
      | .error e => return .reject e
      | .ok p => pure p
    let ctx ← getMCtx
    match ← p.instantiate levels with
    | .ok ty => return .found p ty 1
    | .error e =>
      setMCtx ctx
      return .reject e
  let root ← Meta.saveState
  let mut first : Option (Plan × Expr × Meta.SavedState) := none
  let mut fail := none
  let mut tries := 0
  let items := rank id target lt candidates naming
  for s in items do
    match ← prepare s id l lt naming with
    | .error e =>
      if fail.isNone then fail := some e
    | .ok p =>
      if let some (q,_,_) := first then
        if p.same q then continue
      if tries >= cap then return .limit tries
      tries := tries+1
      let result ← p.instantiate levels
      match result with
      | .error e =>
        root.restore
        if fail.isNone then fail := some e
      | .ok ty =>
        if let some (q,t,saved) := first then
          let same ← agrees q t saved p ty
          root.restore
          if same then continue
          return .many q p ((← p.pending) || (← q.pending))
        first := some (p,ty,← Meta.saveState)
        root.restore
  if let some (p,ty,state) := first then
    state.restore
    return .found p ty tries
  if let some e := fail then return .reject e
  return .unknown

private def displaySource (s : Slot) := (privateToUserName? s.source).getD s.source

private def activeLayout : TermElabM Layout := do
  let env ← getEnv
  let outer := localLayout.getState env
  let name := (← Term.getDeclName?).getD outer.target
  let target := (privateToUserName? name).getD name
  return { ((mutualLayouts.getState env).find? target).getD outer with target }

private def typeFrom (lt : Layout) (id : Ident) (bucket : Bucket) : TermElabM Expr := do
  let target := lt.target
  match ← solve bucket id.getId target (← Term.getLevelNames) (some lt) with
  | .found p ty tried =>
    trace[slots] "{id} ← {displaySource p.spec} 的 {p.spec.param}，尝试 {tried} 次，类型 {ty}"
    return ty
  | .reject why => throwErrorAt id "{why.message}"
  | .many a b delay =>
    if delay then Term.tryPostpone
    let t := a.spec.body.instantiateRev (a.locals.map (·.toExpr))
    let u := b.spec.body.instantiateRev (b.locals.map (·.toExpr))
    throwErrorAt id "{id} 的类型不唯一，请写出类型，或使用 slotTypeₛ(参数 from 声明)。\n  {displaySource a.spec} 的 {a.spec.param} 给出 {t}\n  {displaySource b.spec} 的 {b.spec.param} 给出 {u}"
  | .limit n => throwErrorAt id "{id} 尝试 {n} 个类型后仍不能确认唯一性。请缩小来源范围或调整 slots.maxTries"
  | .unknown => throwErrorAt id "无法确定 {id} 的类型"

/-- 在范围内复用一个名字。from 只影响这一个位置，不改动当前登记。 -/
syntax "slotTypeₛ(" ident (" from " ident)? ")" : term
elab_rules : term
  | `(slotTypeₛ($id:ident $[from $src:ident]?)) => do
    let lt ← activeLayout
    if let some src := src then
      let n ← realizeGlobalConstNoOverloadWithInfo src
      let xs ← collect n #[id.getId] {} false
      return ← typeFrom lt id {depth := 0, pinned := true, items := xs.toList}
    if let some p := lt.chosen.find? id.getId then
      return ← typeFrom lt id {depth := 0, pinned := false, items := [p]}
    if lt.pending.contains id.getId then return ← mkFreshTypeMVar
    let some b := (← current).candidates id.getId (slots.naming.get (← getOptions)) lt.defining |
      throwErrorAt id "没有可见的 {id} 槽位。请显式标注类型或用 slotsₛ 登记来源"
    typeFrom lt id b

/-- 查看局部槽位的来源和依赖。查询不登记名字，也不选择候选。 -/
syntax "#slotsₛ " ident,+ : command
elab_rules : command
  | `(#slotsₛ $ids:ident,*) => do
    let bank ← current
    let naming := slots.naming.get (← getOptions)
    for id in ids.getElems do
      let x := id.getId
      let some b := bank.candidates x naming |
        logInfoAt id m!"{id} 未登记"
        continue
      let mut msgs := #[]
      for s in rank x .anonymous {} b.items naming do
        let some change := s.change x naming | continue
        let ty := s.deps.foldr (fun d t => mkForall (change.apply d.name) d.bi d.type t) s.body
        msgs := msgs.push m!"{displaySource s} 的 {s.param}   {ty}"
      if msgs.isEmpty then logInfoAt id m!"{id} 没有符合角色约定的候选"
      else logInfoAt id m!"{id} 的候选\n{MessageData.joinSep msgs.toList m!"\n"}"
end LexicalSlots

/-! ## 三　通过签名本身消除仍未确定的类型 -/
namespace LexicalSlots
open Lean Elab Command Meta

/-- 只在展开当前声明时保留位置与本轮选择。 -/
def withLayout (lt : Layout) (work : CommandElabM α) : CommandElabM α := do
  let old := localLayout.getState (← getEnv)
  modifyEnv fun e => localLayout.setState e lt
  try work
  finally modifyEnv fun e => localLayout.setState e old

/-- 从后向前只读一次签名。点记号 r.eval 也引用 r。 -/
private partial def references (seen : NameSet) (s : Syntax) : NameSet := Id.run do
  if !s.isIdent then return s.getArgs.foldl references seen
  let mut n := s.getId
  let mut found := seen
  while !n.isAnonymous && !found.contains n do
    found := found.insert n
    n := n.getPrefix
  return found

def slotGroup (b : Syntax) : Bool :=
  b.isOfKind ``Lean.Parser.Term.explicitBinder && b[2].isNone && b[3].isNone

private def admits (s : Slot) (lt : Layout) (id : Name) (naming : Bool) : Bool := Id.run do
  let some ch := s.change id naming | return false
  let j := (lt.positions.find? id).getD lt.total
  let present := fun a => (lt.positions.find? a).any (· < j) || lt.duplicates.contains a
  for p in s.deps do
    let x := ch.apply p.name
    if !present x && !(naming && (p.background || (!p.fixed && (alternate x p.type).any present))) then return false
  return true

private abbrev Alternatives := Array (Name × Array Slot)

/-- 只有后面的参数类型或结论用到了该名称，才可能靠签名进一步消歧。 -/
private def alternatives (lt : Layout) (args : Array Syntax) (target : Syntax) :
    CommandElabM Alternatives := do
  let bank ← current
  let naming := slots.naming.get (← getOptions)
  let mut candidates := #[]
  for b in args, j in [:args.size] do
    if !slotGroup b then continue
    for ref in b[1].getArgs do
      let n := ref.getId
      if lt.duplicates.contains n then continue
      let some r := bank.candidates n naming lt.defining | continue
      if r.items.length < 2 then continue
      let live := rank n lt.target lt (r.items.filter (admits · lt n naming)) naming
      if live.length < 2 then continue
      candidates := candidates.push (j,n,live.toArray)
  if candidates.isEmpty then return #[]
  let mut seen := references {} target
  let mut next := args.size
  let mut rows := #[]
  for (j,n,cs) in candidates.reverse do
    while next > j+1 do
      next := next-1
      seen := references seen args[next]!
    if seen.contains n then rows := rows.push (n,cs)
  return rows.reverse

/-- 大量同名位置共同受一个关键参数约束时，先让 Lean 从签名求出各位置的
期望类型。只从已登记的类型中选取精确匹配，不保存任何临时元变量。 -/
private def matchTypes (lt : Layout) (rows : Alternatives) : TermElabM (Except (Option Name) (NameMap Slot)) := do
  let ctx ← getLCtx
  let levels ← Term.getLevelNames
  let opts ← getOptions
  let naming := slots.naming.get opts
  let mut chosen := lt.chosen
  let mut pending := rows
  while !pending.isEmpty do
    let mut rest := #[]
    let mut blocked := none
    for (n,cs) in pending do
      if chosen.contains n then continue
      let some d := lt.find? ctx n | return .error none
      if cs.size > slots.maxTries.get opts then return .error (some n)
      let state ← Meta.saveState
      let mut only := none
      let mut several := false
      for c in cs do
        state.restore
        let .ok p ← prepare c n ctx lt naming | continue
        if p.locals.any (·.index >= d.index) then continue
        let .ok u ← p.instantiate levels | continue
        unless ← withReducible <| isDefEq u d.type do continue
        if only.isSome then
          several := true
          break
        only := some (c,← Meta.saveState)
      state.restore
      if !several then
        if let some (c,saved) := only then
          saved.restore
          chosen := chosen.insert n c
          continue
      if several && blocked.isNone then blocked := some n
      rest := rest.push (n,cs)
    if rest.size == pending.size then return .error blocked
    pending := rest
    Term.synthesizeSyntheticMVars (postpone := .yes)
  return .ok chosen

private inductive HeaderCheck where
  | invalid
  | stuck (n : Name)
  | resolved (type : Expr) (chosen : NameMap Slot)

/-- 只展开参数和结论。每次试探结束都撤销约束、提示和名字生成器。 -/
private def probeHeader (lt : Layout) (args : Array Syntax) (result : Syntax) (isThm : Bool)
    (rows : Alternatives := #[]) : CommandElabM HeaderCheck := do
  let old ← get
  try
    let res ← withLayout lt <| runTermElabM fun vs =>
      Term.withoutErrToSorry <| Term.elabBinders args fun xs => do
        -- 返回类型省略时，简写建议只比较独立于正文就能确定的绑定表。
        -- 两边以同一个末尾封闭参数，不将它传给真正的定义。
        let target ← if result.isMissing then pure (mkSort .zero) else Term.elabType result
        let mut selected := lt.chosen
        if rows.isEmpty then Term.synthesizeSyntheticMVarsNoPostponing
        else
          Term.synthesizeSyntheticMVars (postpone := .yes)
          match ← matchTypes lt rows with
          | .error none => return HeaderCheck.invalid
          | .error (some n) => return HeaderCheck.stuck n
          | .ok cs => selected := cs
        if isThm && !(← isProp target) then return .invalid
        let t ← instantiateMVars (← mkForallFVars (vs ++ xs) target)
        if result.isMissing && t.hasMVar then return .invalid
        let e ← Term.levelMVarToParam t
        if e.hasMVar || e.hasFVar || e.hasSorry then return .invalid
        return .resolved e selected
    return if (← get).messages.hasErrors then .invalid else res
  catch ex =>
    if ex.isInterrupt || ex.isMaxRecDepth || ex.isMaxHeartbeat then throw ex
    return .invalid
  finally set old

/-- 忽略卫生宏的作用域编号，仍要求用户写出的名字、隐式标记和表达式形状一致。 -/
private partial def sameBinders (x y : Expr) : Bool :=
  if Expr.equal x y then true else
  match x, y with
  | .forallE a u v i, .forallE b t w j
  | .lam a u v i, .lam b t w j =>
    i == j && a.eraseMacroScopes == b.eraseMacroScopes && sameBinders u t && sameBinders v w
  | .letE a t v u i, .letE b r w s j =>
    i == j && a.eraseMacroScopes == b.eraseMacroScopes &&
      sameBinders t r && sameBinders v w && sameBinders u s
  | .app f a, .app g b => sameBinders f g && sameBinders a b
  | .mdata _ a, .mdata _ b | .proj _ _ a, .proj _ _ b => sameBinders a b
  | _, _ => false

/-- 小表逐一验证。大表先按一个参数分组，反推其余槽位；若某处仍有多解，
就在该处继续分支。预算用尽时不把还没验证的分支视为失败。 -/
def disambiguate (lt : Layout) (raw args : Array Syntax) (result : Syntax) (isThm := true) :
    CommandElabM Layout := do
  let cap := slots.headerTries.get (← getOptions)
  if cap < 2 || result.isMissing then return lt
  let rows ← alternatives lt raw result
  if rows.isEmpty then return lt
  let size := rows.foldl (fun k xs => min (cap+1) (k*xs.2.size)) 1
  let mut options : List (NameMap Slot) := [{}]
  let mut testing := lt
  let guided := size > cap || (rows.size > 1 && size >= 2 * rows[0]!.2.size && cap >= 8)
  if !guided then
    for (n,cs) in rows do
      options := options.flatMap fun u => cs.toList.map fun p => u.insert n p
  else
    let (n,cs) := rows[0]!
    if cs.size >= cap then return lt
    testing := {lt with pending := rows.foldl (fun s x => s.insert x.1) {}}
    options := cs.toList.map fun p => lt.chosen.insert n p
  trace[slots.detail] "签名初始分组 {options.length}，按期望类型匹配 {guided}"
  let mut win : Option (Expr × Layout) := none
  let mut tries := 0
  while !options.isEmpty do
    if tries + options.length > cap then
      trace[slots.detail] "仍有未核对的签名，保留逐项消歧"
      return lt
    let choices := options.head!
    options := options.tail!
    let projected := guided && choices.size < rows.size
    let trial := {testing with chosen := choices}
    tries := tries+1
    match ← probeHeader trial args result isThm (if projected then rows else #[]) with
    | .invalid => continue
    | .stuck n =>
      let some (_,cs) := rows.find? (fun r => r.1 == n) | return lt
      if choices.contains n || cs.size > slots.maxTries.get (← getOptions) then return lt
      options := cs.foldr (fun p more => (choices.insert n p) :: more) options
    | .resolved t solved =>
      let final := {lt with chosen := solved}
      let mut checked := t
      if projected then
        if tries >= cap then return lt
        tries := tries+1
        let .resolved u _ ← probeHeader final args result isThm | continue
        if t != u then
          unless ← liftTermElabM (withNewMCtxDepth <| withReducible <| isDefEq t u) do continue
        checked := u
      if let some (u,_) := win then
        if sameBinders checked u then continue
        trace[slots.detail] "签名中至少两种解释成立，需要明确标注类型"
        return lt
      win := some (checked,final)
  if let some (_,winner) := win then
    trace[slots] "核对 {tries} 次后得到唯一签名"
    return winner
  return lt

end LexicalSlots

/-!
## 四　定义和定理签名中的局部参数槽位

`slotsₛ T [h, g]` 在当前节内登记 T 的两个显式参数。
`defₛ` 沿用 Lean 定义的可选返回类型、方程、属性与递归机制。省略返回类型时不靠正文消歧。
`theoremₛ` 在声明结束后登记本次写明类型的普通圆括号参数。后续定理写 `(h g)` 即可按序引用。
-/

namespace LexicalSlots
open Lean Elab Command

open Lean.Parser Lean.Parser.Command in
def slotMods := declModifiers false

open Lean.Parser in
def inputs := leading_parser ".."

open Lean.Parser in
def slotSig := leading_parser
  many (ppSpace >> (Term.binderIdent <|> Term.bracketedBinder <|> inputs)) >> Term.typeSpec

open Lean.Parser.Command in
syntax (name := localThm) slotMods "theoremₛ " declId slotSig declVal : command
open Lean.Parser.Command in
syntax (name := localThmShow) slotMods "theoremₛ? " declId slotSig declVal : command

open Lean.Parser Lean.Parser.Command in
def defSig := leading_parser
  withForbiddens #["given", "requires", "ensures", "throws"]
    (many (ppSpace >> (Term.binderIdent <|> Term.bracketedBinder <|> inputs))) >>
  optional defTypeSpec

open Lean.Parser.Command in
syntax (name := localDef) slotMods "defₛ " declId defSig (declVal <|> contractDeclVal) optDefDeriving : command
open Lean.Parser.Command in
syntax (name := localDefShow) slotMods "defₛ? " declId defSig (declVal <|> contractDeclVal) optDefDeriving : command

private def isDefinition (s : Syntax) : Bool := s.isOfKind ``localDef || s.isOfKind ``localDefShow

private def resultType (s : Syntax) : Syntax :=
  if isDefinition s then s[3][1][0][1] else s[3][1][1]

private def bind (x : Ident) : CommandElabM Syntax := do
  return (← `(bracketedBinder| ($x : slotTypeₛ($x)))).raw

/-- 只有无类型标注的圆括号是取用槽位，其他绑定项仍由 Lean 处理。 -/
private def expand (args : Array Syntax) : CommandElabM (Array Syntax × Array Name) := do
  let mut out := #[]
  let mut named := #[]
  for b in args do
    if slotGroup b then
      for x in b[1].getArgs do
        unless x.isIdent do throwErrorAt x "需要局部参数名"
        out := out.push (← bind ⟨x⟩)
    else
      out := out.push b
      if b.isOfKind ``Lean.Parser.Term.explicitBinder then
        for x in b[1].getArgs do
          if x.isIdent then named := named.push x.getId
  return (out,named)

def layout (args : Array Syntax) (defining := false) : CommandElabM Layout := do
  let mut lt : Layout := {defining}
  for b in (← getScope).varDecls do
    for x in ← getBracketedBinderIds b do lt := lt.push x
  lt := {lt with sectionCount := lt.total}
  for b in args do
    if b.isIdent then lt := lt.push b.getId
    else if b.isOfKind ``Lean.Parser.Term.explicitBinder || b.isOfKind ``Lean.Parser.Term.implicitBinder then
      for a in b[1].getArgs do lt := lt.push a.getId
    else if b.isOfKind ``Lean.Parser.Term.hole then lt := lt.push .anonymous
    else
      for x in ← getBracketedBinderIds b do lt := lt.push x
  return lt

/-! ## 五　按需引入隐式对象 -/

/-- 本条声明中有名字的参数比节变量更近。这里只看语法，使用时仍要统一类型。 -/
private def Layout.bound (lt : Layout) (x : Name) (p : Dep) (naming : Bool) : Bool :=
  lt.positions.contains x || (naming && !p.fixed && (alternate x p.type).any lt.positions.contains)

private structure Need where
  spec : Slot
  shift : Change
  order : Array (Nat × Name)

private def missing (s : Slot) (id : Name) (lt : Layout) (naming : Bool) :
    Except Problem Need := do
  let some ch := s.change id naming | throw (.role s)
  let mut order := #[]
  for p in s.deps do
    let name := ch.apply p.name
    if lt.bound name p naming then continue
    unless p.canInsert do throw (.missing s name)
    order := order.push (p.pos,name)
  return ⟨s,ch,order⟩

/-- 若多项候选要求引入不同对象，不允许把某一项的参数预先放进上下文。 -/
private def consensus (bank : Sources) (lt : Layout) (id : Syntax) (naming : Bool) :
    CommandElabM Need := do
  let some main := bank.lookup id.getId naming lt.defining | throwErrorAt id "找不到 {id} 的声明来源"
  let b := if main.items.any (fun s => (missing s id.getId lt naming).isOk) then main
    else (bank.candidates id.getId naming lt.defining).getD main
  let mut chosen : Option Need := none
  let mut fail := none
  for s in b.items do
    match missing s id.getId lt naming with
    | .error e => if fail.isNone then fail := some e
    | .ok v =>
      if let some w := chosen then
        if w.order.map Prod.snd != v.order.map Prod.snd then
          throwErrorAt id "{id} 的候选需要不同的隐式参数，请明确写出这组对象"
      else chosen := some v
  if let some w := chosen then return w
  if let some p := fail then throwErrorAt id "{p.message}。.. 只补隐式数据，不补证明或显式参数"
  throwErrorAt id "没有可用的 {id} 槽位"

/-- 位置是右侧原有绑定项之间的间隙，0 表示标记处。原有绑定项绝不移动。 -/
private structure Event where
  pos : Nat
  gap : Nat
  name : Name := .anonymous

/-- 每个来源产生一条顺序链。显式绑定给出下界，首次使用给出上界。
合并相同的隐式对象，再作拓扑排序。若依赖顺序冲突，要求明确列出。 -/
private def arrange (needs : Array (Nat × Need)) (written : NameMap Nat) :
    CommandElabM (Array (Nat × Name)) := do
  let mut sources := #[]
  let mut groups : NameMap (List Event) := {}
  for (i,part) in needs do
    let key := part.spec.source
    if !groups.contains key then sources := sources.push key
    let mut es := ({pos := part.spec.pos, gap := i+1} : Event) :: (groups.find? key).getD []
    for (pos,n) in part.order do es := ⟨pos,i,n⟩ :: es
    for p in part.spec.deps do
      if let some j := written.find? (part.shift.apply p.name) then
        if j < i then es := ⟨p.pos,j+1,.anonymous⟩ :: es
    groups := groups.insert key es
  let mut prev : NameMap (List Name) := {}
  let mut low : NameMap Nat := {}
  let mut high : NameMap Nat := {}
  let mut ends := #[]
  for src in sources do
    let xs := ((groups.find? src).getD []).reverse.mergeSort (fun a b => a.pos <= b.pos)
    let mut seen : NameSet := {}
    let mut last := Name.anonymous
    let mut gap := 0
    for e in xs do
      let n := e.name
      if n.isAnonymous then
        gap := max gap e.gap
        continue
      low := low.insert n (max gap ((low.find? n).getD 0))
      high := high.insert n (min e.gap ((high.find? n).getD e.gap))
      if seen.contains n then continue
      if !last.isAnonymous then prev := prev.insert n (last :: (prev.find? n).getD [])
      seen := seen.insert n
      last := n
    if !last.isAnonymous then ends := ends.push last
  let mut pending : NameSet := {}
  let mut done : NameSet := {}
  let mut out := #[]
  for n in ends do
    let mut todo := [(n,false)]
    while !todo.isEmpty do
      let (a,finish) := todo.head!
      todo := todo.tail!
      if done.contains a then continue
      if finish then
        let mut pos := (low.find? a).getD 0
        for q in (prev.find? a).getD [] do pos := max pos ((low.find? q).getD 0)
        if pos > (high.find? a).getD pos then
          throwError "{a} 在所需依赖之前已被使用，请明确列出这组参数"
        low := low.insert a pos
        done := done.insert a
        out := out.push (pos,a)
      else
        if pending.contains a then throwError "参数 {a} 的来源顺序相互冲突，请明确写出隐式参数"
        pending := pending.insert a
        todo := (a,true) :: todo
        for q in (prev.find? a).getD [] do todo := (q,false) :: todo
  return out

private def complete (args : Array Syntax) (defining := false) : CommandElabM (Array Syntax) := do
  let some i := args.findIdx? (·.isOfKind ``inputs) | return args
  let dot := args[i]!
  let left := args.extract 0 i
  let mut lt ← layout left defining
  let bank ← current
  let naming := slots.naming.get (← getOptions)
  let mut needs := #[]
  let mut written : NameMap Nat := {}
  let mut right := #[]
  for b in args.extract (i+1) args.size do
    if b.isOfKind ``inputs then throwErrorAt b "每条声明只支持一个隐式参数插入位置"
    if slotGroup b then
      for x in b[1].getArgs do
        unless x.isIdent do throwErrorAt x "需要槽位名"
        needs := needs.push (right.size,← consensus bank lt x naming)
        lt := lt.push x.getId
        written := written.insert x.getId right.size
        let id : Ident := ⟨x⟩
        right := right.push (← `(bracketedBinder| ($id))).raw
    else
      let ns ← if b.isIdent then pure #[b.getId]
        else if b.isOfKind ``Lean.Parser.Term.hole then pure #[Name.anonymous]
        else getBracketedBinderIds b
      for n in ns do
        lt := lt.push n
        written := written.insert n right.size
      right := right.push b
  if needs.isEmpty then throwErrorAt dot ".. 后应当有引用槽位的参数"
  let ns ← withRef dot <| arrange needs written
  let mut batches : Array (Array Ident) := Array.replicate right.size #[]
  for (gap,n) in ns do
    if lt.positions.contains n then throwErrorAt dot "{n} 已在后文声明，请将其移到依赖它的槽位之前"
    batches := batches.modify gap (·.push (mkIdentFrom dot n))
  let mut out := left
  for b in right, ids in batches do
    if !ids.isEmpty then
      trace[slots] "在第 {out.size+1} 组绑定处引入 {ids.map (·.getId)}"
      out := out.push (← `(bracketedBinder| {$ids:ident*})).raw
    out := out.push b
  return out

private def toDecl (s : Syntax) (args : Array Syntax) : Syntax :=
  let cmd : Syntax := if isDefinition s then
      let sig := mkNode ``Lean.Parser.Command.optDeclSig #[mkNullNode args,s[3][1]]
      mkNode ``Lean.Parser.Command.definition #[mkAtomFrom s[1] "def",s[2],sig,s[4],s[5]]
    else
      let sig := mkNode ``Lean.Parser.Command.declSig #[mkNullNode args,s[3][1]]
      mkNode ``Lean.Parser.Command.«theorem» #[mkAtomFrom s[1] "theorem",s[2],sig,s[4]]
  mkNode ``Lean.Parser.Command.declaration #[s[0],cmd]

/-- 互递归块内已经写明的参数。它们要等整个块结束后才有编译签名。 -/
private structure TextSlot where
  type : Syntax
  uses : NameSet
  ambiguous : Bool := false
  origin : Option Nat := none
  deriving Inhabited

private partial def localNames (s : Syntax) (domain : NameSet) (found : NameSet) : NameSet :=
  if s.isIdent && domain.contains s.getId then found.insert s.getId
  else s.getArgs.foldl (fun acc t => localNames t domain acc) found

private def borrow (raw : Array Syntax) (prev : NameMap TextSlot) (origin : Option Nat := none) :
    CommandElabM (Array Syntax × NameMap TextSlot) := do
  let mut out := #[]
  let mut visible : NameSet := {}
  let mut next := prev
  for b in raw do
    if b.isOfKind ``inputs then out := out.push b
    else if b.isIdent then
      out := out.push b
      visible := visible.insert b.getId
    else if slotGroup b then
      for x in b[1].getArgs do
        unless x.isIdent do throwErrorAt x "需要槽位名"
        let id : Ident := ⟨x⟩
        if let some a := prev.find? x.getId then
          if a.ambiguous then throwErrorAt x "互递归块内 {x} 存在多种写法，请明确标注"
          for u in a.uses do
            unless visible.contains u do throwErrorAt x "{x} 需要互递归签名中的 {u}"
          let ty : Term := ⟨a.type⟩
          out := out.push (← `(bracketedBinder| ($id : $ty))).raw
        else out := out.push (← `(bracketedBinder| ($id))).raw
        visible := visible.insert x.getId
    else
      out := out.push b
      if b.isOfKind ``Lean.Parser.Term.explicitBinder && !b[2].isNone && b[3].isNone then
        let ty := b[2][1]
        for x in b[1].getArgs do
          if x.isIdent then
            let name := x.getId
            let clash := (prev.find? name).any fun a => a.ambiguous || a.type != ty
            next := next.insert name ⟨ty,localNames ty visible {},clash,origin⟩
      if !b.isOfKind ``Lean.Parser.Term.hole then
        for k in ← getBracketedBinderIds b do visible := visible.insert k
  return (out,next)

/-! ## 六　基于原陈述推荐简写

只有带问号的声明走这条路径。先在已知的原类型上筛选，再在独立的命令状态里
重新处理拟议的签名。两边都保留同一组节变量，故只比较类型即可排除意外捕获。
-/

open Lean.Meta in
private def recoverable (name : Name) (lt : Layout) : MetaM (NameMap Nat) := do
  let bank ← current
  let opts ← getOptions
  let naming := slots.naming.get opts
  let cv ← getConstVal name
  forallTelescope cv.type fun xs _ => do
    let l ← getLCtx
    let mut found : NameMap Nat := {}
    for ref in xs do
      let d ← ref.fvarId!.getDecl
      let x := d.userName
      unless lt.inner x && !lt.duplicates.contains x && d.binderInfo == .default do continue
      let some b := bank.candidates x naming lt.defining | continue
      -- 先按原签名中的对象判断候选是否合法。排除的项不应拖累别的槽位。
      let mut n := 0
      let mut matched := false
      let mut clash := false
      for s in rank x name lt b.items naming do
        let .ok p ← prepare s x l lt naming | continue
        if p.locals.any (·.index >= d.index) then continue
        if n >= slots.maxTries.get opts then
          clash := true
          break
        n := n+1
        let snap ← Meta.saveState
        try
          if let .ok t ← p.instantiate cv.levelParams then
            if t == d.type || (← withReducible <| isDefEq t d.type) then matched := true
            else clash := true
        finally snap.restore
        if matched && clash then break
      if matched then
        let grade := if clash then 3 else if b.items.tail.isEmpty then 1 else 2
        found := found.insert x grade
    return found

private def headerExpr (s : Syntax) (name : Name) (binders : Array Syntax)
    (siblings : NameMap TextSlot) :
    CommandElabM (Option Expr) := do
  let old ← get
  try
    let actual ← if siblings.isEmpty then pure binders else Prod.fst <$> borrow binders siblings
    let raw ← complete actual (isDefinition s)
    let (args,_) ← expand raw
    let result := resultType s
    let lt ← disambiguate { (← layout args (isDefinition s)) with target := name } raw args result (!isDefinition s)
    let .resolved e _ ← probeHeader lt args result (!isDefinition s) | return none
    return some e
  catch ex =>
    if ex.isInterrupt || ex.isMaxRecDepth || ex.isMaxHeartbeat then throw ex
    return none
  finally set old

private def slice (source : String) (x : Syntax) : String :=
  match x.getRange? with
  | some r => String.Pos.Raw.extract source r.start r.stop
  | none => ""

private def propose (s : Syntax) (file : String) (keep : NameMap Nat) (degree style : Nat) :
    CommandElabM (Array Syntax × String) := do
  let mut out := #[]
  let mut text := if isDefinition s then "defₛ" else "theoremₛ"
  let mut last := s[1].getTailPos?.getD 0
  let mut group := 0
  let mut dot := false
  let mut changed := false
  for b in s[3][0].getArgs do
    let some r := b.getRange? | return (#[],"")
    let gap := String.Pos.Raw.extract file last r.start
    last := r.stop
    let prev := group
    group := 0
    let raw := slice file b
    let ids : Array Ident := b[1].getArgs.map (fun x => ⟨x⟩)
    if !raw.contains "--" && !raw.contains "/-" && !ids.isEmpty && ids.all (·.raw.isIdent) then
      let joined := String.intercalate " " (ids.toList.map fun x => slice file x.raw)
      if b.isOfKind ``Lean.Parser.Term.explicitBinder && b[3].isNone &&
          (slotGroup b || ids.all fun x => (keep.find? x.getId).any (· <= degree)) then
        changed := changed || !slotGroup b
        if prev > 0 && prev + joined.length < 72 && gap.trimAscii.isEmpty then
          group := prev+joined.length+1
          text := (text.dropEnd 1).toString ++ " " ++ joined ++ ")"
        else
          group := joined.length
          text := text ++ gap ++ "(" ++ joined ++ ")"
        out := out.push (← `(bracketedBinder| ($ids:ident*))).raw
        continue
      if style > 0 && b.isOfKind ``Lean.Parser.Term.implicitBinder then
        if style == 3 && dot && gap.trimAscii.isEmpty then continue
        if style >= 2 && !dot then
          out := out.push (mkNode ``inputs #[mkAtomFrom b ".."])
          text := text ++ gap ++ ".."
          dot := true
          changed := true
          continue
        if !b[2].isNone then
          out := out.push (← `(bracketedBinder| {$ids:ident*})).raw
          text := text ++ gap ++ "{" ++ joined ++ "}"
          changed := true
          continue
    out := out.push b
    text := text ++ gap ++ raw
  return (out,if changed then text else "")

/-- 批量简写只需保留被引用的登记。竞争方案也要保留，以免改变消歧结果。 -/
private def origins (bs : Array Syntax) (siblings : NameMap TextSlot) (defining : Bool) :
    CommandElabM (Nat × Array Nat) := do
  let bank ← current
  let naming := slots.naming.get (← getOptions)
  let mut count := 0
  let mut positions : Std.HashSet Nat := {}
  for b in bs do
    if !slotGroup b then continue
    for x in b[1].getArgs do
      count := count+1
      if let some a := siblings.find? x.getId then
        if let some k := a.origin then positions := positions.insert k
      else if let some r := bank.candidates x.getId naming defining then
        for p in r.items do
          if let some k := p.origin then positions := positions.insert k
  return (count, positions.toArray.qsort (· < ·))

private def suggest (s : Syntax) (n : Name) (siblings : NameMap TextSlot) : CommandElabM (Option (Array Syntax)) := do
  let args := s[3][0].getArgs
  if args.isEmpty || args.any (·.isOfKind ``inputs) then return none
  let span := mkNullNode #[s[1],args.back!]
  let file := (← getFileMap).source
  let raw := slice file span
  if raw.isEmpty then return none
  let lt ← layout args (isDefinition s)
  let keep ← liftTermElabM <| recoverable n lt
  if keep.isEmpty && !(args.any (·.isOfKind ``Lean.Parser.Term.implicitBinder)) then return none
  let some original ← headerExpr s n args siblings | return none
  -- 只生成不同的方案。依次放回有歧义的前提、多来源前提、其余显式类型。
  -- 先比较文本长度，最短的通过即停止。每个级别至多四种隐式参数写法。
  let mut grades := [0]
  for (_,g) in keep do
    if !grades.contains g then grades := g :: grades
  let mut seen : Std.HashSet String := {}
  let mut choices := []
  let styles := if args.any (·.isOfKind ``Lean.Parser.Term.implicitBinder) then [3,2,1,0] else [0]
  for degree in grades do
    for style in styles do
      let (bs,txt) ← propose s file keep degree style
      if txt.isEmpty || txt.length+1 >= raw.length || seen.contains txt then continue
      seen := seen.insert txt
      choices := (bs,txt) :: choices
  for (bs,txt) in choices.mergeSort (fun a b => a.2.length <= b.2.length) do
    let some checked ← headerExpr s n bs siblings | continue
    if checked != original || !sameBinders checked original then continue
    if ← isTracingEnabledFor `slots.edits then
      if let some pos := span.getRange? then
        let (count,ps) ← origins bs siblings (isDefinition s)
        let mod := (← getEnv).header.mainModule
        let msg := Json.mkObj [("module",toJson mod.toString), ("name", toJson n.toString),
          ("sources",toJson ps), ("slots",toJson count), ("start", toJson pos.start.byteIdx),
          ("stop", toJson pos.stop.byteIdx), ("original", toJson raw), ("text", toJson txt)]
        trace[slots.edits] "{msg.compress}"
    liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion s[1] txt (origSpan? := some span)
      (header := "可保留原参数类型的简写")
    return some bs
  return none

private def targetName (s : Syntax) : CommandElabM Name := do
  let ns ← getCurrNamespace
  let short := s[2][0].getId
  return if (`_root_).isPrefixOf short then short.replacePrefix `_root_ .anonymous else ns ++ short

/-- 首次从本节定义借用某项时，保留它在定理中的实际位置。之后 `..`
沿用定理已经确定的依赖顺序，不会因定义参数交错而移动到另一个前提之后。 -/
private def anchorOrder (bs : Array Syntax) (names : Array Name) : CommandElabM (Array Name) := do
  let data ← current
  if data.definitions.exact.isEmpty then return names
  let depth := (← getScopes).length
  let mut out := names
  for b in bs do
    if !slotGroup b then continue
    for x in b[1].getArgs do
      let n := x.getId
      let some use := data.definitions.exact.find? n | continue
      if use.depth != depth then continue
      if (data.theorems.exact.find? n).any (·.depth >= depth) then continue
      out := out.push n
  return out

/-- 交互模式登记作者实际写出的类型。整篇预览按已采纳的简写推进，
避免后文借用一项已经省掉的类型，尤其是跨节、跨命名空间时。 -/
private def remember (s : Syntax) (names : Array Name) (before : Environment)
    (siblings : NameMap TextSlot := {}) : CommandElabM (Option (Array Syntax)) := do
  let id := s[2][0]
  let showType := s.isOfKind ``localThmShow || s.isOfKind ``localDefShow
  let opts ← getOptions
  let names ← if isDefinition s || !slots.learn.get opts then pure names else anchorOrder s[3][0].getArgs names
  let learn := slots.learn.get opts && !names.isEmpty
  if !learn && !showType then return none
  let name ← targetName s
  let env ← getEnv
  let n := if env.contains name && !before.contains name then name else mkPrivateName env name
  if before.contains n || !env.contains n then return none
  if (← getConstVal n).type.hasSorry then return none
  let mut proposal := none
  if showType then
    if !slots.preview.get opts then logInfoAt id (.signature n)
    let r ← suggest s n siblings
    if slots.preview.get opts then proposal := r
  if learn then
    let retained ← match proposal with
      | none => pure names
      | some bs => do
        let actual ← if siblings.isEmpty then pure bs else Prod.fst <$> borrow bs siblings
        let (_,explicit) ← expand actual
        if isDefinition s then pure explicit else anchorOrder actual explicit
    record n retained {} false (s[1].getPos?.map (·.byteIdx)) (isDefinition s)
  return proposal

@[command_elab localThm, command_elab localThmShow, command_elab localDef, command_elab localDefShow]
def elabLocal : CommandElab := fun s => do
  let raw ← complete s[3][0].getArgs (isDefinition s)
  let (args,names) ← expand raw
  let decl := toDecl s args
  let before ← getEnv
  let name ← targetName s
  let lt ← disambiguate { (← layout args (isDefinition s)) with target := name } raw args (resultType s) (!isDefinition s)
  withLayout lt (elabCommand decl)
  discard <| remember s names before

/-! ## 七　互递归声明

同一个 mutual 块内没有已完成的前一声明。只复用前文写出的绑定项语法，
对同名变量仍由当前声明的 Lean 上下文定型。整个块交由原生互递归展开器处理。
-/

private def member (s : Syntax) := isDefinition s || s.isOfKind ``localThm || s.isOfKind ``localThmShow

@[command_elab Lean.Parser.Command.«mutual»]
def elabMutualSlots : CommandElab := fun s => do
  let xs := s[1].getArgs
  unless xs.any member do throwUnsupportedSyntax
  let mut prev := {}
  let mut commands := #[]
  let mut plans : NameMap Layout := {}
  let mut done := #[]
  let before ← getEnv
  for x in xs do
    if member x then
      let (bs,table) ← borrow x[3][0].getArgs prev (x[1].getPos?.map (·.byteIdx))
      let raw ← complete bs (isDefinition x)
      let (args,names) ← expand raw
      let name ← targetName x
      let lt ← disambiguate { (← layout args (isDefinition x)) with target := name } raw args (resultType x) (!isDefinition x)
      plans := plans.insert name lt
      commands := commands.push (toDecl x args)
      done := done.push (x,names,prev)
      prev := table
    else commands := commands.push x
  -- 每个成员的候选只在它自己的签名内生效，不共用同一个试探结果。
  let old := mutualLayouts.getState before
  modifyEnv fun e => mutualLayouts.setState e plans
  try elabCommand (s.setArg 1 (mkNullNode commands))
  finally modifyEnv fun e => mutualLayouts.setState e old
  let preview := slots.preview.get (← getOptions)
  let mut active := {}
  for (x,names,table) in done do
    let selected ← remember x names before (if preview then active else table)
    if preview then
      let bs := selected.getD x[3][0].getArgs
      active := (← borrow bs active (x[1].getPos?.map (·.byteIdx))).2

end LexicalSlots

/-! ## 八　从存在式中指定对象

只展开源定义一次。保留其余变量的次序，原有的有界条件、关系和合取仍在原位。
例如 `exposeₛ [j] from Hist x` 把 Hist 最外层存在量词链中的 j 换成局部的 j。
`[j := f]` 指定别的对象。所得命题直接成为新定义的正文。
-/

namespace LexicalSlots
open Lean Meta Elab Term

syntax exposedArg := ident (" := " term)?
syntax (name := exposed) "exposeₛ " "[" exposedArg,+ "]" " from " term : term

/-- 在最外层逐个记录绑定项，在叶子上一次代入所有参数。保留的量词使用新的相对下标。 -/
private def specializeBody (body : Expr) (args : NameMap Syntax) : TermElabM Expr := do
  let mut seen : NameSet := {}
  let mut wrappers := #[]
  let mut values : Array (Option Expr) := #[]
  let mut e := body.consumeMData
  let subst := fun (vs : Array (Option Expr)) (t : Expr) => Id.run do
    if !t.hasLooseBVars then return t
    let mut i := 0
    let mut rev := #[]
    for v in vs.reverse do
      match v with
      | some a => rev := rev.push a
      | none =>
        rev := rev.push (mkBVar i)
        i := i+1
    return t.instantiate rev
  while e.isAppOfArity ``Exists 2 && e.appArg!.isLambda do
    let b := e.appArg!
    let n := b.bindingName!.eraseMacroScopes
    let ty := subst values b.bindingDomain!
    if let some stx := args.find? n then
      if seen.contains n then throwErrorAt stx "存在量词中有多个 {n}，请使用不同的绑定名"
      if ty.hasLooseBVars then throwErrorAt stx "{n} 的类型依赖仍被量化的对象，请一并指定依赖"
      let v ← elabTermEnsuringType stx (some ty)
      seen := seen.insert n
      values := values.push (some v)
    else
      wrappers := wrappers.push (mkApp e.appFn!.appFn! ty,b,ty)
      values := values.push none
    e := b.bindingBody!.consumeMData
  for (n,stx) in args do
    unless seen.contains n do throwErrorAt stx "源定义最外层的存在量词中没有 {n}"
  let mut result := subst values e
  for (f,b,t) in wrappers.reverse do
    result := mkApp f (b.updateLambdaE! t result)
  return result

@[term_elab exposed] def elabExposed : TermElab := fun stx _ => do
  let mut args : NameMap Syntax := {}
  for a in stx[2].getSepArgs do
    let n := a[0].getId.eraseMacroScopes
    if args.contains n then throwErrorAt a "{n} 被指定了两次"
    args := args.insert n (if a[1].isNone then a[0] else a[1][1])
  let e ← elabTermEnsuringType stx[5] (some (mkSort .zero))
  let e := (← instantiateMVars e).consumeMData
  let some body ← unfoldDefinition? e | throwErrorAt stx[5] "需要给出可展开的命题定义"
  specializeBody body args

end LexicalSlots
