import Lean.Elab.Tactic.Simp
import Lean.Meta.Check
import Lean.Util.NumObjs

/-! # 用已注册的子公式合同证明自由闭合

该模块只依赖 Lean。数学层已导入相应定义并给出闭合性证据时，
检查结论与前提再组合。每个术语或子公式只在当前目标中记忆一次。
-/

open Lean Meta Elab Tactic

namespace YesMetaZFC.Tactic.Slim.Closed

/-- 两支都保持同一性质时，沿原判定实例取分支，不引入额外选择。 -/
private theorem ite_l {α : Sort u} {p : Prop} [d : Decidable p] {a b : α}
    (P : α → Prop) (ha : P a) (hb : P b) : P (if p then a else b) := by
  cases d <;> assumption

private def fc := `YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed
private def vc := `YesMetaZFC.SetTheory.Definitional.TermVector.FreeClosed
private def fs := `YesMetaZFC.SetTheory.Definitional.Term.freeSupport
private def ps := `YesMetaZFC.SetTheory.Definitional.Project.Term.freeSupport

/-- 从三类合同中取回被约束的对象。 -/
private def subject? (p : Expr) : Option Expr := do
  let p := p.consumeMData
  if p.isAppOf fc || p.isAppOf vc then return p.appArg!.consumeMData
  let (_,a,b) ← p.eq?
  guard ((a.isAppOf fs || a.isAppOf ps) && b.isAppOf ``List.nil)
  return a.appArg!.consumeMData

private abbrev Store := Std.HashMap Expr Expr

private structure Chain where
  obj : Expr
  proof : Expr
  depth : Nat

private structure Cache where
  fuel : Nat
  terms : Std.HashMap Expr Chain := {}
  done : Store := {}
  busy : Std.HashSet Expr := {}

private structure Index where
  env : Environment
  simp : SimpTheorems
  localFacts : Store
  functions : Store

private abbrev M := OptionT (StateRefT Cache (ReaderT Index MetaM))

private def index (star : Bool) : MetaM Index := do
  let mut facts := {}
  let mut fns := {}
  if star then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let p := d.type.consumeMData
      if let some s := subject? p then
        facts := (facts : Store).insert s d.toExpr
      else if p.isForall then
        if let some s := subject? p.bindingBody! then
          if s.isApp && s.appArg! == mkBVar 0 && !s.appFn!.hasLooseBVars then
            fns := (fns : Store).insert s.appFn! d.toExpr
  return ⟨← getEnv, ← getSimpTheorems, facts, fns⟩

private def isWeak (n : Name) : Bool :=
  n == `YesMetaZFC.SetTheory.Definitional.Term.weaken ||
  n == `YesMetaZFC.SetTheory.Definitional.Project.Term.weaken

private def finishTerm (c : Chain) : M Expr := do
  if c.depth == 0 then return c.proof
  let lemmaName := `YesMetaZFC.Automation.dfc_weaken_closed_l
  guard ((← read).env.contains lemmaName)
  let t ← whnf (← inferType c.obj)
  guard (t.isAppOf `YesMetaZFC.SetTheory.Definitional.Term)
  return mkApp4 (mkConst lemmaName) (mkNatLit c.depth) t.appArg! c.obj c.proof

/-- 反复抬升不反复展开，缓存底项和抬升次数。 -/
private partial def termChain (x : Expr) : M Chain := do
  let x := x.consumeMData.headBeta.consumeMData
  if let some r := (← get).terms[x]? then return r
  let p ← read
  let r ← if let some h := p.localFacts[x]? then pure (Chain.mk x h 0)
    else if x.isApp && p.functions.contains x.appFn! then
      let some h := p.functions[x.appFn!]? | failure
      pure ⟨x,mkApp h x.appArg!,0⟩
    else do
      let some f := x.getAppFn.constName? | failure
      if isWeak f && x.getAppNumArgs == 2 then
        let c ← termChain x.appArg!
        pure {c with depth := c.depth+1}
      else if f == `YesMetaZFC.SetTheory.Definitional.Project.Term.rename ||
              f == `YesMetaZFC.SetTheory.Definitional.Term.rename then
        guard (x.getAppNumArgs == 4)
        let h := mkAppN (mkConst `YesMetaZFC.SetTheory.Definitional.Term.freeSupport_rename) x.getAppArgs
        let base ← finishTerm (← termChain x.appArg!)
        pure ⟨x,← mkEqTrans h base,0⟩
      else if f == `YesMetaZFC.SetTheory.Definitional.Term.newest ||
              f == `YesMetaZFC.SetTheory.Definitional.Project.Term.newest then
        guard (x.getAppNumArgs == 1)
        pure ⟨x,mkApp (mkConst `YesMetaZFC.SetTheory.Definitional.Term.freeSupport_newest) x.appArg!,0⟩
      else if f == `YesMetaZFC.SetTheory.Definitional.Term.bound ||
              f == `YesMetaZFC.SetTheory.Definitional.Project.Term.bound then
        guard (x.getAppNumArgs == 2)
        pure ⟨x,mkApp2 (mkConst `YesMetaZFC.SetTheory.Definitional.Term.freeSupport_bound)
          x.appFn!.appArg! x.appArg!,0⟩
      else failure
  modify fun s => {s with terms := s.terms.insert x r}
  return r

private def term (x : Expr) : M Expr := do
  let x := x.consumeMData.headBeta.consumeMData
  let c ← termChain x
  finishTerm c

private def combine (h k : Expr) : M Expr := do
  return mkApp4 (mkConst ``And.intro) (← inferType h) (← inferType k) h k

/-- 从定理结论读取数据参数对应的绑定槽，允许闭合性前提穿插在数据之间。 -/
private def positions? (ty : Expr) (n : Name) (xs : Array Expr) : Option (Array (Option Expr)) := do
  let mut body := ty
  let mut m := 0
  while body.isForall do
    body := body.bindingBody!
    m := m + 1
  let x ← subject? ((body.iff?.map Prod.fst).getD body)
  guard (x.isAppOfArity n xs.size)
  let mut res : Array (Option Expr) := Array.replicate m none
  for b in x.getAppArgs, v in xs do
    guard (b.isBVar && b.bvarIdx! < m)
    let i := m-1-b.bvarIdx!
    guard res[i]!.isNone
    res := res.set! i (some v)
  return res

private def contract? (index : Index) (n : Name) : Option Name := do
  let ok (k : Name) := index.simp.isLemma (.decl k) && index.env.contains k
  let direct := n.appendAfter "_freeClosed"
  if ok direct then return direct
  let iffName := direct.appendAfter "_iff"
  if ok iffName then return iffName
  if n == `YesMetaZFC.SetTheory.Definitional.Formula.bind then
    let bind := `YesMetaZFC.SetTheory.Definitional.Formula.freeClosed_bind_iff_of_closed
    guard (ok bind)
    return bind
  let .str space id := n | none
  guard (id.endsWith "_m")
  let k := .str space ((id.dropEnd 2).toString ++ "_closed_l")
  guard (ok k)
  return k

mutual
  private partial def prove (p : Expr) : M Expr := do
    let p := p.consumeMData
    if p.isAppOfArity ``And 2 then
      return mkApp4 (mkConst ``And.intro) p.appFn!.appArg! p.appArg!
        (← prove p.appFn!.appArg!) (← prove p.appArg!)
    if p.isForall then
      let some x := subject? p.bindingBody! | failure
      if x.isApp && x.appArg! == mkBVar 0 && !x.appFn!.hasLooseBVars then
        let f := x.appFn!
        if let some h := (← read).functions[f]? then return h
        if f.isAppOfArity `YesMetaZFC.SetTheory.Surface.sp_nil_m 1 then
          return mkApp (mkConst `YesMetaZFC.SetTheory.Surface.sp_nil_closed_l) f.appArg!
        if f.isAppOfArity `YesMetaZFC.SetTheory.Surface.sp_cons 4 then
          let args := f.getAppArgs
          let t ← whnf args[0]!
          guard (t.isAppOf `YesMetaZFC.SetTheory.Definitional.Term)
          let step := mkApp4 (mkConst `YesMetaZFC.SetTheory.Surface.sp_cons_closed_l)
            t.appArg! args[1]! args[2]! args[3]!
          let some (a,b) := (← inferType step).iff? | failure
          return mkApp4 (mkConst ``Iff.mpr) a b step (← prove b)
      return ← withLocalDeclD `i p.bindingDomain! fun i => do
        let h ← prove (p.bindingBody!.instantiate1 i)
        mkLambdaFVars #[i] h
    let some x := subject? p | failure
    if p.isAppOf ``Eq then return ← term x
    visit x

  /-- 每个数据实参来自结论。其余槽只能由已知闭合性合同递归完成。 -/
  private partial def useLemma (x : Expr) (n : Name) (us : List Level) : M Expr := do
    let index ← read
    let some k := contract? index n | failure
    let some (.thmInfo th) := index.env.find? k | failure
    guard (th.levelParams.length == us.length)
    let some slots := positions? th.type n x.getAppArgs | failure
    let mut body := th.type.instantiateLevelParams th.levelParams us
    let mut vs := #[]
    for pos in slots do
      let arg ← match pos with
        | some a => pure a
        | none => prove (body.bindingDomain!.instantiateRev vs)
      vs := vs.push arg
      body := body.bindingBody!
    let v := mkAppN (mkConst k us) vs
    let p := body.instantiateRev vs
    if let some (a,b) := p.iff? then
      guard (subject? a == some x)
      return mkApp4 (mkConst ``Iff.mpr) a b v (← prove b)
    guard (subject? p == some x)
    return v

  private partial def build (x : Expr) : M Expr := do
    if let some h := (← read).localFacts[x]? then return h
    if x.isAppOfArity ``Subtype.val 3 && x.appArg!.isAppOfArity ``Subtype.mk 4 then
      return x.appArg!.appArg!
    let .const n us := x.getAppFn | failure
    if n == ``ite && x.getAppNumArgs == 5 then
      let h ← visit x.appFn!.appArg!
      let k ← visit x.appArg!
      let pred := (← mkAppM fc #[x]).appFn!
      return mkApp3 (mkAppN (mkConst ``ite_l us) x.getAppArgs) pred h k
    if n.getPrefix == `YesMetaZFC.SetTheory.Definitional.Formula then
      match n.getString! with
      | "truth" | "falsum" => return mkConst ``True.intro
      | "forallE" | "existsE" | "neg" => return ← visit x.appArg!
      | "conj" | "imp" | "disj" | "iff" =>
        return ← combine (← visit x.appFn!.appArg!) (← visit x.appArg!)
      | "mem" => return ← combine (← term x.appFn!.appArg!) (← term x.appArg!)
      | "atom" => return ← visit x.appArg!
      | _ => pure ()
    useLemma x n us

  private partial def visit (x : Expr) : M Expr := do
    let x := x.consumeMData.headBeta.consumeMData
    if let some h := (← get).done[x]? then return h
    guard ((← get).fuel > 0 && !(← get).busy.contains x)
    modify fun s => {s with busy := s.busy.insert x, fuel := s.fuel-1}
    let h ← build x
    modify fun s => {s with done := s.done.insert x h}
    return h
end

private def fromBody (body : Expr) (star : Bool) : MetaM (Option Expr) := do
  let ctx ← index star
  -- 外部闭合性定理可能产生比原式更大的前提。限制访问量，失败时交回原生化简器。
  let fuel := 4*(← body.numObjs)+32
  ((visit body).run.run' {fuel}).run ctx

/-- 在结构归约的边界显式使用递归方程，避免内核为判断可转换性展开整棵子公式。 -/
private def expose (x h : Expr) : MetaM Expr := do
  let .const n us := x.getAppFn | return h
  unless n.getPrefix == `YesMetaZFC.SetTheory.Definitional.Formula do return h
  let some eqs ← getEqnsFor? fc | return h
  for name in eqs do
    let info ← getConstInfo name
    let some (_,lhs,_) := info.type.getForallBody.eq? | continue
    unless lhs.isAppOf fc && lhs.appArg!.isAppOf n do continue
    let a := x.getAppArgs
    unless a.size == info.type.getForallArity + 1 do return h
    let e := mkAppN (mkApp (mkConst name us) a[0]!) (a.extract 2 a.size)
    let some (_,p,q) := (← inferType e).eq? | return h
    unless ← isDefEq p.appArg! x do return h
    return mkApp4 (mkConst ``Eq.mpr [Level.zero]) p q e h
  return h

/-- 对已知目标和已经展开一层的正文合成闭合性证据。
    生成器与手写化简共用同一张局部表。没有显式授权时不读取局部前提。 -/
def prove? (t body : Expr) (useLocal : Bool) : MetaM (Option Expr) := do
  unless t.isAppOf fc && !t.hasExprMVar do return none
  let some h ← fromBody body useLocal | return none
  if h.hasMVar || h.hasSorry then return none
  let h ← expose body.consumeMData.headBeta.consumeMData h
  let ht ← inferType h
  unless ← isDefEq ht t do return none
  check h
  -- of_open 的证据会参与后面的定向匹配，必要时保留折叠的 FreeClosed 类型。
  return some (if ht == t then h else mkExpectedPropHint h t)

/-- 只接受由公式生成器给出的两种明确配方，不采纳外部未列明的前提。 -/
def eligible (s : Syntax) : Bool := Id.run do
  if !s[3].isNone || s[4].isNone then return false
  let opts := s[1][0].getArgs
  unless opts.size == 1 do return false
  let o := opts[0]![0]
  if o[0].getAtomVal != "-" || o[1].getId.eraseMacroScopes != `implicitDefEqProofs then return false
  let xs := s[4][1]
  if xs.getNumArgs == 1 then return xs[0][2].isIdent
  return xs.getNumArgs == 5 && xs[0][2].isIdent && xs[2][2].isIdent &&
    xs[4].isOfKind ``Lean.Parser.Tactic.simpStar

def attempt (s : Syntax) (t : Expr) : TacticM (Option Expr) := do
  unless t.isAppOf fc && !t.hasExprMVar do return none
  let xs := s[4][1]
  let star := xs.getNumArgs == 5
  let arg := if star then xs[2] else xs[0]
  unless arg[0].isNone && arg[1].isNone do return none
  let saved ← saveState
  let ans ← try
    let mut f := t.appArg!.consumeMData
    if star then
      unless xs[0][0].isNone && xs[0][1].isNone do throwUnsupportedSyntax
      let n ← realizeGlobalConstNoOverloadWithInfo xs[0][2]
      unless f.isAppOf n do throwUnsupportedSyntax
      let some unfolded ← unfoldDefinition? f | throwUnsupportedSyntax
      f := unfolded
    let cname ← realizeGlobalConstNoOverloadWithInfo arg[2]
    unless cname == fc do throwUnsupportedSyntax
    prove? t f star
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    pure none
  if ans.isNone then saved.restore (restoreInfo := true)
  return ans

end YesMetaZFC.Tactic.Slim.Closed
