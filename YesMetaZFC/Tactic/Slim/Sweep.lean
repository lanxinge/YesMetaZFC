import YesMetaZFC.Tactic.Slim.Series
import Lean.Elab.Tactic.Repeat
import Lean.Meta.Check
import Lean.Util.NumObjs

/-! # 严格收缩等式的批量改写

只识别由一个定理给出的 `repeat rw`。左端是一阶模式，右端必须取出一个参数，
或从左端各子树取出互不重复的参数重新应用原函数。每个固定参数都要匹配。
在表达式图上缓存正规形和原到新的等式；未覆盖的尾部仍由原 `repeat` 处理。
-/

open Lean Meta Elab Tactic
namespace YesMetaZFC.Tactic.Slim.Sweep

structure Pattern where
  name : Name
  params : List Name
  width : Nat
  lhs : Expr
  rhs : Expr
  head : Name
  arity : Nat
  fixed : Array (Option Expr)

def argument? (s : Syntax) : Option Syntax := do
  let seq := s[1][0][0]
  guard (seq.getNumArgs == 1)
  let rw := seq[0]
  guard (rw.isOfKind ``Lean.Parser.Tactic.rwSeq && rw[1][0].isNone && rw[3].isNone)
  let args := rw[2][1]
  guard (args.getNumArgs == 1 && args[0][0].isNone)
  let arg := args[0][1]
  guard (arg.isIdent || arg.isOfKind ``Lean.Parser.Term.app)
  return arg

/-- 右端没有重复槽位。左端至少有一个严格的构造层。 -/
def shrinking (l r : Expr) : Bool := Id.run do
  let ls := l.getAppArgs
  if r.isBVar then return true
  if r.getAppFn != l.getAppFn || r.getAppNumArgs != ls.size then return false
  let mut seen := #[]
  for x in r.getAppArgs do
    if !x.isBVar || seen.contains x then return false
    seen := seen.push x
  return ls.any (!·.isBVar)

/-- 由已解析的常量和显式锚点生成收缩模式。常量签名的宽度有固定上限。 -/
def prepare? (th : TheoremVal) (fixed : Array (Option Expr) := #[]) : Option Pattern := do
  let mut p := th.type
  let mut width := 0
  while p.isForall do
    guard (width < 24)
    p := p.bindingBody!
    width := width + 1
  guard (fixed.size ≤ width && width > 0)
  let (_,l,r) ← p.eq?
  let .const f us := l.getAppFn | none
  guard (us == th.levelParams.map Level.param && shrinking l r)
  guard (!l.getAppArgs.any (fun x => (x.find? (·.isAppOf f)).isSome))
  for i in [:width] do guard (l.hasLooseBVar i)
  return ⟨th.name,th.levelParams,width,l,r,f,l.getAppNumArgs,
    fixed ++ Array.replicate (width-fixed.size) none⟩

private def compile (arg : Syntax) : TacticM Pattern := do
  let name := if arg.isIdent then arg else arg[0]
  unless name.isIdent && (← Term.isLocalIdent? name).isNone do throwUnsupportedSyntax
  let n ← realizeGlobalConstNoOverloadWithInfo name
  let .thmInfo th ← getConstInfo n | throwUnsupportedSyntax
  let mut p := th.type
  let mut fixed := #[]
  if !arg.isIdent then
    for a in arg[1].getArgs do
      unless p.isForall && a.isOfKind ``Lean.Parser.Term.namedArgument &&
          a[1].getId.eraseMacroScopes == p.bindingName!.eraseMacroScopes do throwUnsupportedSyntax
      let some e ← Term.isLocalIdent? a[3] | throwUnsupportedSyntax
      discard <| Term.addTermInfo a[3] e (lctx? := ← getLCtx)
      fixed := fixed.push (some e)
      p := p.bindingBody!
  let some r := prepare? th fixed | throwUnsupportedSyntax
  return r

private abbrev Slots := Array (Option Expr)

/-- 模式只捕获封闭实参。只在遇到缩写时尝试一次外层展开。 -/
private partial def bind (p t : Expr) (vs : Slots) : OptionT MetaM Slots := do
  let p := p.consumeMData
  let t := t.consumeMData
  if p.isBVar then
    let i := vs.size-1-p.bvarIdx!
    if let some a := vs[i]! then
      unless a == t do guard (← withReducible <| isDefEq a t)
      return vs
    return vs.set! i (some t)
  if p == t then return vs
  guard (p.isApp && p.getAppFn.isConst)
  let t ← if p.getAppFn == t.getAppFn then pure t
    else do
      let some f := t.getAppFn.constName? | failure
      guard (← isReducible f)
      let u ← unfoldDefinition? t
      guard (p.getAppFn == u.getAppFn)
      pure u
  guard (p.getAppNumArgs == t.getAppNumArgs)
  let mut vs := vs
  for a in p.getAppArgs, b in t.getAppArgs do vs ← bind a b vs
  return vs

def step (r : Pattern) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity r.head r.arity && !e.hasLooseBVars do return none
  let us := e.getAppFn.constLevels!
  let pat := r.lhs.instantiateLevelParams r.params us
  let some vs ← (bind pat e r.fixed).run | return none
  let xs := vs.filterMap id
  if xs.size != r.width then return none
  let dst := (r.rhs.instantiateLevelParams r.params us).instantiateRev xs
  if dst == e then return none
  return some (dst,mkAppN (mkConst r.name us) xs)

private structure NF where
  out : Expr
  proof? : Option Expr := none

private structure Memo where
  done : Std.HashMap Expr NF := {}
  seen : Nat := 0
  fuel : Nat

private abbrev M := StateRefT Memo MetaM

private partial def sweep (r : Pattern) (e : Expr) : M NF := do
  if let some v := (← get).done[e]? then return v
  if (← get).seen >= (← get).fuel then throwUnsupportedSyntax
  modify fun s => {s with seen := s.seen+1}
  let result ← reduce r e
  modify fun s => {s with done := s.done.insert e result}
  return result
where
  reduce (r : Pattern) (e : Expr) : M NF := do
    if let some (t,h) ← step r e then
      -- 按有界长度成块。遇到已经合成的后缀就直接共享其证据。
      let mut endpt := t
      let mut xs := #[(t,h)]
      for _ in [:6] do
        if (← get).done.contains endpt then break
        let some (y,p) ← step r endpt | break
        xs := xs.push (y,p)
        endpt := y
      let v ← sweep r endpt
      if let some k := v.proof? then xs := xs.push (v.out,k)
      return ⟨v.out,some (← Proof.chain e xs)⟩
    match e with
    | .mdata _ b =>
      let v ← sweep r b
      return { v with out := e.updateMData! v.out }
    | .forallE _ a b _ =>
      -- 只进入不依赖前件的箭头。真正依赖绑定变量的项交给原生规则。
      if b.hasLooseBVars then return {out := e}
      let u ← sweep r a
      let v ← sweep r b
      if u.proof?.isNone && v.proof?.isNone then return {out := e}
      let levels := [← getLevel a, ← getLevel b]
      let p ← match u.proof?, v.proof? with
        | some h, some k => pure <| mkApp6 (mkConst ``implies_congr levels) a u.out b v.out h k
        | some h, _ => pure <| mkApp4 (mkConst ``implies_congr_left levels) a u.out b h
        | _, some k => pure <| mkApp4 (mkConst ``implies_congr_right levels) a b v.out k
        | _, _ => unreachable!
      return ⟨e.updateForallE! u.out v.out,some p⟩
    | .app f a =>
      let u ← sweep r f
      let v ← sweep r a
      let p ← match u.proof?,v.proof? with
        | none,none => return {out := e}
        | some h,none => mkCongrFun h a
        | none,some k => mkCongrArg f k
        | some h,some k => mkCongr h k
      return ⟨mkApp u.out v.out, some p⟩
    | _ => return {out := e}

def run (s : Syntax) : TacticM Unit := do
  let some arg := argument? s | throwUnsupportedSyntax
  let g ← withMainContext do
    let r ← compile arg
    let tgt ← instantiateMVars (← getMainTarget)
    if tgt.hasMVar || !(← isProp tgt) then throwUnsupportedSyntax
    unless (tgt.find? (·.isAppOfArity r.head r.arity)).isSome do throwUnsupportedSyntax
    let v ← (sweep r tgt).run' {fuel := 4*(← tgt.numObjs)+16}
    let some h := v.proof? | throwUnsupportedSyntax
    check h
    let some (_,orig,new) := (← inferType h).eq? | throwUnsupportedSyntax
    unless (← isDefEq orig tgt) && (← isDefEq new v.out) do throwUnsupportedSyntax
    Proof.replace (← getMainGoal) v.out h
  replaceMainGoal [g]
  evalTactic (← `(tactic| try (with_reducible rfl)))
  evalRepeat s

end YesMetaZFC.Tactic.Slim.Sweep

namespace YesMetaZFC.Tactic.Slim

@[scoped tactic Lean.Parser.Tactic.tacticRepeat_]
def evalSweep : Tactic := fun s => withoutRecover <| Sweep.run s

end YesMetaZFC.Tactic.Slim
