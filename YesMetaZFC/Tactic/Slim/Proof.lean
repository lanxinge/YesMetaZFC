import Lean.Elab.Tactic.Simp
import Lean.Elab.Tactic.Rewrite

/-! # 相等、等价与证据搬运

只读已经核对过的重写证据。保留每一条必要的等式边；若可直接把证据送到目标，
就不再依次构造命题等式、真值等式及其消去。所有缓存仅用于当前目标。
-/
open Lean Meta Elab Tactic
namespace YesMetaZFC.Tactic.Slim.Proof

def unhint (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``id 2 then e.appArg!.consumeMData else e

/-- 一个同类型关系的合成操作。等式带有载体和宇宙，等价只在命题上合成。 -/
inductive Rel where
  | eq (u : Level) (α : Expr)
  | iff

def relation? (t : Expr) : Option (Rel × Expr × Expr) := do
  let t := t.consumeMData
  if let some (a,x,y) := t.eq? then
    return (.eq t.getAppFn.constLevels!.head! a,x,y)
  if let some (x,y) := t.iff? then return (.iff,x,y)
  none

def Rel.head (r : Rel) : Expr :=
  match r with
  | .eq u a => mkApp (mkConst ``Eq [u]) a
  | .iff => mkConst ``Iff

def Rel.symm (r : Rel) (x y h : Expr) : Expr :=
  match r with
  | .eq u a =>
    if h.isAppOfArity ``Eq.symm 4 then h.appArg!
    else mkApp4 (mkConst ``Eq.symm [u]) a x y h
  | .iff =>
    if h.isAppOfArity ``Iff.symm 3 then h.appArg!
    else mkApp3 (mkConst ``Iff.symm) x y h

def Rel.trans (r : Rel) (x y z h k : Expr) : Expr :=
  match r with
  | .eq u a => mkEqTransCore u a x y z h k
  | .iff => mkApp5 (mkConst ``Iff.trans) x y z h k

def Rel.refl (r : Rel) (x : Expr) : Expr :=
  match r with
  | .eq u a => mkApp2 (mkConst ``Eq.refl [u]) a x
  | .iff => mkApp (mkConst ``Iff.refl) x

/-- 从同余证明中分离左右分量。只认定指定关系的精确应用，不猜测函数外延。 -/
private def factors? (op h : Expr) : Option (Option Expr × Option Expr) := do
  let h := unhint h
  if h.isAppOfArity ``congrFun' 6 || h.isAppOfArity ``congr 8 then
    let f := unhint h.appFn!.appArg!
    guard (f.isAppOfArity ``congrArg 6 && f.appFn!.appArg! == op)
    return (some f.appArg!, if h.isAppOf ``congr then some h.appArg! else none)
  if h.isAppOfArity ``congrArg 6 then
    let fn := h.appFn!.appArg!
    guard (fn.isApp && fn.appFn! == op)
    return (none,some h.appArg!)
  none

private def Rel.edge? (r : Rel) (h : Expr) : Option Expr :=
  match r with
  | .eq .. => some h
  | .iff =>
    let h := unhint h
    if h.isAppOfArity ``propext 3 then some h.appArg! else none

/-- 若简化以 `x = x` 或 `P ↔ P` 结束，将左右分量直接接起来。 -/
def close? (t h : Expr) : Option Expr := do
  let (rel,x,y) ← relation? t
  let h := unhint h
  let refl := if let .iff := rel then ``iff_self else ``eq_self
  if h.isAppOf refl then
    guard (x == y)
    return rel.refl x
  guard (h.isAppOfArity ``Eq.trans 6 && h.appArg!.isAppOf refl)
  let (hl,hr) ← factors? rel.head h.appFn!.appArg!
  let m := h.appArg!.appArg!
  match hl, hr with
  | some l, none => rel.edge? l
  | none, some r => return rel.symm y x (← rel.edge? r)
  | some l, some r => return rel.trans x m y (← rel.edge? l) (rel.symm y m (← rel.edge? r))
  | _, _ => none

/-- 函数图中的一边发生变化时，截取那一边的等式。
    例如把 `(x = z) → (x = y)` 归结为原证明与 `z = y` 的传递，不经整命题的等式。 -/
private def side? (a b h : Expr) (forward : Bool) : Option (Expr → Expr) := do
  let (r,x,y) ← relation? a
  let (s,u,v) ← relation? b
  guard (r.head == s.head)
  let (left, edge) ← if h.isAppOfArity ``congrArg 6 then do
      let f := h.appFn!.appArg!
      if f.isLambda then
        let body := f.bindingBody!.consumeMData
        guard (body.isApp && body.appFn!.isApp && body.appFn!.appFn! == r.head)
        if body.appFn!.appArg! == mkBVar 0 && !body.appArg!.hasLooseBVars then
          pure (true,h.appArg!)
        else
          guard (body.appArg! == mkBVar 0 && !body.appFn!.appArg!.hasLooseBVars)
          pure (false,h.appArg!)
      else
        guard (f.isApp && f.appFn! == r.head)
        pure (false,h.appArg!)
    else do
      let (some l,none) ← factors? r.head h | none
      pure (true,l)
  let e ← r.edge? edge
  if left then
    guard (y == v)
    if forward then return fun p => r.trans u x y (r.symm x u e) p
    return fun p => r.trans x u y e p
  else
    guard (x == u)
    if forward then return fun p => r.trans x y v p e
    return fun p => r.trans x v y p (r.symm y v e)

/-- 两端已知时优先直接接边，否则使用原始替换动机。 -/
def transport? (a b h : Expr) (forward : Bool) : Option (Expr → Expr) := do
  let h := unhint h
  if h.isAppOfArity ``congrFun' 6 || h.isAppOfArity ``congrArg 6 then
    if let some fn := side? a b h forward then return fn
  if h.isAppOfArity ``propext 3 then
    let xs := h.getAppArgs
    let m := mkApp3 (mkConst (if forward then ``Iff.mp else ``Iff.mpr)) xs[0]! xs[1]! xs[2]!
    return mkApp m
  guard (h.isAppOfArity ``congrArg 6)
  let xs := h.getAppArgs
  guard xs[1]!.isProp
  let α := xs[0]!
  let motive := xs[4]!
  let eq := xs[5]!
  let u := h.getAppFn.constLevels!.head!
  let x := if forward then xs[2]! else xs[3]!
  let y := if forward then xs[3]! else xs[2]!
  let symm := eq.isAppOfArity ``Eq.symm 4
  let thm := if forward != symm then ``Eq.subst else ``Eq.substr
  return mkApp (mkApp5 (mkConst thm [u]) α motive x y (if symm then eq.appArg! else eq))

/-- 最后一条规则已使两端相同，去掉传递证明中显然反身的一段。 -/
def last? (t u h : Expr) : Option Expr := do
  let (r,a,b) ← relation? u
  guard (a == b)
  let f ← transport? t u h false
  let v := f (r.refl a)
  let (tr, refl) := match r with
    | .eq .. => (``Eq.trans,``Eq.refl)
    | .iff => (``Iff.trans,``Iff.refl)
  if v.isAppOf tr then
    if v.appArg!.isAppOf refl then return v.appFn!.appArg!
    if v.appFn!.appArg!.isAppOf refl then return v.appArg!
  return v

/-- 只在有已知搬运证据时替换目标，子目标保留原标签。 -/
def replace (g : MVarId) (e p : Expr) : MetaM MVarId := g.withContext do
  let some proof := transport? (← g.getType) e p false | return ← g.replaceTargetEq e p
  let next ← mkFreshExprSyntheticOpaqueMVar e (← g.getTag)
  g.assign (proof next)
  return next.mvarId!

end YesMetaZFC.Tactic.Slim.Proof
