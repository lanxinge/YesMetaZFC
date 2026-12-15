import YesMetaZFC.Tactic.Transfer.Link
import Lean.Meta.Tactic.Simp.Main

/-! # 直接处理已有的语法、原始赋值和满足关系
同语法时先对齐模型与公式，再核对赋值。跨语法时只有实际给出的翻译定理能改变正文。 -/
namespace YesMetaZFC.Tactic.Transfer
open Lean Meta

def coreSat := `YesMetaZFC.SetTheory.Definitional.Semantics.satisfies
def foSat := `YesMetaZFC.Logic.FirstOrder.Formula.satisfies

def isSat (t : Expr) : Bool :=
  let n := nameOf (norm t)
  n == satN || n == coreSat || n == foSat

structure Edge where
  app : App
  src : Expr
  dst : Expr
  both : Bool
  rev : Bool

def Edge.open (r : Scheme) (rev : Bool) : MetaM Edge := do
  let a ← r.open
  if let some (l,w) := a.body.iff? then
    if isSat l || isSat w then
      if rev then return ⟨a,w,l,true,true⟩
      return ⟨a,l,w,true,false⟩
  else if let some h := a.xs.back? then
    let l ← inst (← inferType h)
    if isSat l && isSat a.body then
      if rev then throwError "该传输定理只证明了一个方向"
      let u := {a with xs := a.xs.pop, body := ← mkArrow l a.body}
      return ⟨u,l,a.body,false,false⟩
  throwError "指定项不是已证明的语法或满足性对应 {a.fn}"

private def coreForm (x : Expr) : MetaM Expr := do
  if x.isAppOfArity satN 4 then
    if let some u ← unfoldDefinition? x then return norm u
  return x

/-- 包括自由变量的赋值在内，所有参数都必须对齐。避免对不同公式直接展开真值定义。 -/
private def alignExact (x y : Expr) : MetaM Unit := do
  let x ← inst x
  let y ← inst y
  if x == y then return
  let (l,r) ← if nameOf x == nameOf y then pure (x,y) else do
      pure (← coreForm x,← coreForm y)
  unless l.getAppFn.constName? == r.getAppFn.constName? && l.getAppNumArgs == r.getAppNumArgs do
    throwError "语法层或签名不同，请提供两端的翻译正确性定理"
  let a := l.getAppArgs
  let b := r.getAppArgs
  if !isSat l || a.size < 2 then unify l r; return
  for i in [:a.size-2] do unify a[i]! b[i]!
  unify a.back! b.back!
  unify a[a.size-2]! b[b.size-2]!

private def align (c : Ctx) (x y : Expr) : MetaM (Option Expr) := do
  if (← probe (alignExact x y)).isSome then return none
  let some a := sat? x | alignExact x y; return none
  let some b := sat? y | alignExact x y; return none
  unify a.model b.model
  unify a.width b.width
  unify a.code b.code
  let name := project ++ `Formula.closed_env_l
  unless (← getEnv).contains name do throwError "两侧赋值不一致"
  let app ← App.named name
  let some (f,g) := app.body.iff? | failure
  alignExact f x
  alignExact g y
  c.fill app
  return some (← discharge app c)

private structure Prefix where
  prev : Expr
  edges : Array Edge := #[]
  links : Array (Option Expr) := #[]

private def extendEdge (c : Ctx) (both : Bool) (p : Prefix) (s : Scheme) (rev _last : Bool) :
    MetaM Prefix := do
  let e ← Edge.open s rev
  if both && !e.both then throwError "仅有单向保持，无法得到双向等价"
  let converted ← align c p.prev e.src
  return ⟨e.dst, p.edges.push e, p.links.push converted⟩

/-- 纯语法翻译也只组合给定的引理，对单向定理不生成逆向边。 -/
def syntaxPath (c : Ctx) (goal : Goal) (routes : Routes)
    (resolve : MetaM Unit := pure ()) : MetaM Expr :=
    walk routes {prev := goal.left} (extendEdge c goal.iff) fun ⟨prev,edges,links⟩ => do
  let last ← align c prev goal.right
  resolve
  let mut proofs := #[]
  for e in edges, v in links do
    if let some f := v then proofs := proofs.push (true,f)
    c.fill e.app
    let h ← discharge e.app c
    trace[transfer] "语法传输 {e.app.fn}，反向 {e.rev}"
    let h ← if e.rev then mkAppM ``Iff.symm #[h] else pure h
    proofs := proofs.push (e.both,h)
  if let some f := last then proofs := proofs.push (true,f)
  if goal.iff then
    let mut a := proofs[0]!.2
    for (_,b) in proofs.extract 1 proofs.size do a ← mkAppM ``Iff.trans #[a,b]
    return a
  let run := fun z => do
    let mut e := z
    for (both,h) in proofs do
      e ← if both then mkAppM ``Iff.mp #[h,e] else pure (mkApp h e)
    pure e
  if let some e := goal.input? then return ← run e
  withLocalDeclD `h goal.left fun x => do mkLambdaFVars #[x] (← run x)

private def evalImage : Simp.Simproc := fun e => do
  unless e.isAppOfArity evalN 4 do return .continue
  let ρ := e.appFn!.appArg!
  unless ρ.isAppOfArity envMapN 5 do return .continue
  let args := ρ.getAppArgs
  let h := mkAppN (mkConst (zfc ++ `eval_image_env_l) ρ.getAppFn.constLevels!) (args.push e.appArg!)
  let some (_,lhs,rhs) := (← inferType h).eq? | return .continue
  unless ← isDefEq lhs e do return .continue
  return .done {expr := rhs, proof? := some h}

/-- 对变量项的求值经由映射交换。只使用该引理，不展开对象语言满足关系。 -/
private def evalRead (c : Ctx) (a : App) (want : Expr) : MetaM Expr := do
  let h ← a.check
  let some (_,got) := (← inst a.body).iff? | failure
  if let some p ← probe (c.alignValues got want h) then return p
  let n := zfc ++ `eval_image_env_l
  unless (← getEnv).contains n do throwError "读法的求值没有对应到 {want}"
  let ctx ← Simp.mkContext (config := {zeta := false})
  let (r,_) ← Simp.mainCore got ctx (methods := {pre := evalImage})
  c.alignValues r.expr want (← mkAppM ``Iff.trans #[h,← mkAppM ``Eq.to_iff #[← r.getProof]])

def mixedPath (c : Ctx) (goal : Goal) (routes : Routes) (name : Name) : MetaM Expr := do
  let source := isSat goal.left
  let want := if source then goal.right else goal.left
  let (r,resolve) ← openReading c name want
  let some (atSat,_) := r.body.iff? | failure
  let inner : Goal := if source then {goal with right := atSat,input? := none}
    else {goal with left := atSat,input? := none}
  let chain ← syntaxPath c inner routes resolve
  c.fill r
  let v ← evalRead c r want
  if goal.iff then
    if source then return ← mkAppM ``Iff.trans #[chain,v]
    return ← mkAppM ``Iff.trans #[← mkAppM ``Iff.symm #[v],chain]
  let apply := fun x => do
    if source then mkAppM ``Iff.mp #[v,chain.beta #[x]]
    else pure (chain.beta #[← mkAppM ``Iff.mpr #[v,x]])
  if let some h := goal.input? then return ← apply h
  withLocalDeclD `h goal.left fun x => do mkLambdaFVars #[x] (← apply x)

/-- 先试目标给出的正文名，再试语义谓词的已登记读法。 -/
def mixedNames (c : Ctx) (g : Goal) : MetaM (Array Name) := do
  if !c.reads.isEmpty then return c.reads
  let (raw,p) := if isSat g.left then (g.left,g.right) else (g.right,g.left)
  let mut names ← readingNames c p
  let n := nameOf raw.appArg!
  if n.isStr && n.getString!.endsWith "_m" then
    let r := n.getPrefix ++ Name.mkSimple ((n.getString!.dropEnd 2).toString ++ "_sat_l")
    if (← getEnv).contains r then names := #[r] ++ names.filter (· != r)
  return names

end YesMetaZFC.Tactic.Transfer
