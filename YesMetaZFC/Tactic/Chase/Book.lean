import YesMetaZFC.Tactic.Chase.Join

/-! # 在数学模块旁声明映射对象、逐点引理和语义传输引理

映射由声明头及其图对象所在的实参位置确定。登记时检查参数名和路径所有者，
查询时不枚举命名空间。导入者仍须给出定理要求的每一项证明。
-/
namespace YesMetaZFC.Tactic.Chase
open Lean Meta

structure Entry where
  owner : Name
  decl : Name
  pos : Nat
  deriving Inhabited

structure Catalog where
  slot : NameMap Nat := {}
  point : NameMap (Array Entry) := {}
  link : NameMap (Array Entry) := {}
  deriving Inhabited

inductive Kind where
  | graph | point | link
  deriving Inhabited

private def put (table : NameMap (Array Entry)) (e : Entry) :=
  table.insert e.owner ((table.getD e.owner #[]).push e)

initialize catalog : SimpleScopedEnvExtension (Kind × Entry) Catalog ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s (kind,e) => match kind with
      | .graph => {s with slot := s.slot.insert e.owner e.pos}
      | .point => {s with point := put s.point e}
      | .link => {s with link := put s.link e} }

syntax (name := chase_arrow) "chase_arrow " ident : attr
initialize registerBuiltinAttribute {
  name := `chase_arrow
  descr := "登记映射命题中代表图对象的参数名"
  add := fun decl stx kind => do
    let x := stx[1].getId
    let mut t := (← getConstInfo decl).type
    let mut i := 0
    while t.isForall do
      if t.bindingName!.eraseMacroScopes == x then
        catalog.add (.graph, ⟨decl,decl,i⟩) kind
        return
      i := i+1
      t := t.bindingBody!
    throwErrorAt stx "在 {decl} 的参数中找不到 {x}" }

private def install (tag : Name) (kind : Kind) (doc : String) : IO Unit :=
  registerBuiltinAttribute {
    name := tag
    descr := doc
    add := fun decl stx mode => do
      let c := catalog.getState (← getEnv)
      let mut t := (← getConstInfo decl).type
      let mut i := 0
      let mut picked : Option Entry := none
      while t.isForall do
        let owner := nm t.bindingDomain!
        if c.slot.contains owner then
          if picked.isSome then throwErrorAt stx "规则 {decl} 需要多条映射，请显式给出"
          picked := some ⟨owner,decl,i⟩
        i := i+1
        t := t.bindingBody!
      let some e := picked | throwErrorAt stx "规则 {decl} 中没有已登记的映射前提"
      catalog.add (kind,e) mode }

syntax (name := chase_point) "chase_point" : attr
syntax (name := transfer_link) "transfer_link" : attr
initialize install `chase_point .point "登记映射的逐点事实"
initialize install `transfer_link .link "登记保持满足关系的路径定理"

def Catalog.graph? (c : Catalog) (t : Expr) : Option Expr := do
  let i ← c.slot.find? (nm t)
  t.getAppArgs[i]?

/-- 唯一性定理中两个同头前提的公共列构成键。
键只用来筛选候选，合并仍需原定理的全部实参。 -/
structure KeyLaw where
  name : Name
  left : Nat
  right : Nat
  cols : Array Nat
  deriving Inhabited

initialize keyBook : SimpleScopedEnvExtension (Name × KeyLaw) (NameMap KeyLaw) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m (n,k) => m.insert n k }

private partial def equations (t : Expr) : Bool :=
  t.isAppOf ``Eq || (t.isAppOf ``And && equations t.appFn!.appArg! && equations t.appArg!)

syntax (name := chase_key) "chase_key" : attr
initialize registerBuiltinAttribute {
  name := `chase_key
  descr := "登记两个同头事实的公共列所决定的等式"
  add := fun name stx kind => MetaM.run' do
    let decl ← getConstInfo name
    forallTelescope decl.type fun xs r => do
      unless equations r do throwErrorAt stx "{name} 的结论必须是等式或等式的合取"
      let mut prev : NameMap (Nat × Expr) := {}
      for x in xs, i in [:xs.size] do
        let t ← inferType x
        unless t.isApp && (← isProp t) do continue
        let tag := nm t
        if let some (j,u) := prev.find? tag then
          let a := u.getAppArgs
          let b := t.getAppArgs
          unless a.size == b.size do continue
          let cols := (Array.range a.size).filter fun k => a[k]! == b[k]!
          if cols.isEmpty then continue
          keyBook.add (tag,⟨name,j,i,cols⟩) kind
          return
        prev := prev.insert tag (i,t)
      throwErrorAt stx "{name} 需要两个带公共参数的同头命题前提" }

end YesMetaZFC.Tactic.Chase
