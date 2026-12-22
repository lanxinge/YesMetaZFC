import YesMetaZFC.Tactic.Transfer.Along

/-! # 从两端语义到显式传输路径 -/
namespace YesMetaZFC.Tactic.Transfer
open Lean Meta

/-- 零元句子也有自由变量赋值。若没有现成的域元素，就在命题内消去模型的非空性。 -/
private def withDefaults (c : Ctx) (ms : List Expr) (k : Ctx → MetaM Expr) : MetaM Expr := do
  match ms with
  | [] => k c
  | m::ms =>
    let d ← domOf m
    if (← c.find d).isSome then return ← withDefaults c ms k
    withLocalDeclD `x d fun x => do
      let ctx := {c with pool := c.pool.add (c.key d) x}
      let proof ← withDefaults ctx ms k
      if !proof.containsFVar x.fvarId! then return proof
      let body ← mkLambdaFVars #[x] proof
      mkAppM ``Nonempty.elim #[mkProj (zfc ++ `Structure) 1 m,body]

private def proveNamed (c : Ctx) (goal : Goal) (a b : Reading) (routes : Routes) : MetaM Expr := do
  unify a.values.width b.values.width
  unify a.sat.code b.sat.code
  walk routes #[] (extendLink a b goal.iff) (prove c goal a b)

private def named (c : Ctx) (goal : Goal) (name : Name) (routes : Routes) : MetaM Expr := do
  let a ← read c name goal.left
  let b ← read c name goal.right
  if a.values.cells.isEmpty && (← getNatValue? a.values.width).getD 0 == 0 then
    return ← withDefaults c [a.sat.model,b.sat.model] fun ctx => do
      proveNamed ctx goal (← read ctx name goal.left) (← read ctx name goal.right) routes
  proveNamed c goal a b routes

private def explicitReading (f : Fact) : Bool :=
  if let some (a,b) := f.t.getForallBody.iff? then isSat a != isSat b else false

private def atomic (c : Ctx) (goal : Goal) (guides : Array Fact) : MetaM Expr := do
  if guides.isEmpty then throwError "请给出非空传输路径"
  let routes ← guides.mapM (schemes c)
  if routes.any Array.isEmpty then throwError "当前导入中缺少所需的传输定理"
  let left := isSat goal.left
  let right := isSat goal.right
  -- 指定两端的真实读法时，允许一个端点对应不同于另一端的编码。
  if (left || explicitReading guides[0]!) && (right || explicitReading guides.back!) then
    return ← syntaxPath c goal routes
  let mixed := left || right
  let mut names ← if mixed then mixedNames c goal else readingNames c goal.left
  if !mixed && nameOf goal.left != nameOf goal.right then
    for n in ← readingNames c goal.right do
      unless names.contains n do names := names.push n
  if names.isEmpty then throwError "未找到语义端的满足性读法，请用 reading 指定"
  let mut best := none
  for n in names do
    let state ← saveState
    try
      let v ← if mixed then mixedPath c goal routes n else named c goal n routes
      let v ← instantiateMVars v
      if v.hasMVar then throwError "传输后有未确定的模型、公式或证据"
      trace[transfer] "使用 {n}"
      if !c.pool.hasNames then return v
      return v.replace fun t => if t.isApp && !t.hasLooseBVars then c.pool.aliases.find? t else none
    catch ex =>
      state.restore
      if ex.isInterrupt || ex.isRuntime then throw ex
      trace[transfer.detail] "读法 {n} 失败 {ex.toMessageData}"
      if best.isNone then best := some ex.toMessageData
  throwError "无法完成模型传输。{best.getD m!"没有适用的读法"}"

private structure Endpoint where
  prop : Expr
  proof? : Option Expr := none

/-- 有界编码的语义有时只等价于欲传输的性质。只允许显式指定的双向读法，
在每个端点至多改写一次。不能借此翻转单向保持结论。 -/
private def expose (c : Ctx) (rules : Array Fact) (p : Expr) : MetaM Endpoint := do
  if isSat p then return {prop := p}
  for r in rules do
    let some (a,b) := r.t.getForallBody.iff? | continue
    if isSat a || isSat b then continue
    for rev in [false,true] do
      if nameOf (if rev then b else a) != nameOf p then continue
      if let some v ← probe do
          let app ← if r.e.isConst then App.named r.e.constName! else App.read r.e r.t
          let some (x,y) := app.body.iff? | failure
          unify (if rev then y else x) p
          c.fill app
          let h ← app.check
          let q ← inst (if rev then x else y)
          if q.hasExprMVar then failure
          let e ← if rev then mkAppM ``Iff.symm #[h] else pure h
          return Endpoint.mk q (some e)
        then return v
  return {prop := p}

private def wrap (goal : Goal) (a b : Endpoint) (t : Expr) : MetaM Expr := do
  if goal.iff then
    let u ← if let some h := a.proof? then mkAppM ``Iff.trans #[h,t] else pure t
    if let some h := b.proof? then return ← mkAppM ``Iff.trans #[u,← mkAppM ``Iff.symm #[h]]
    return u
  let run := fun h => do
    let x ← if let some v := a.proof? then mkAppM ``Iff.mp #[v,h] else pure h
    let y := t.beta #[x]
    if let some v := b.proof? then mkAppM ``Iff.mpr #[v,y] else pure y
  if let some h := goal.input? then return ← run h
  withLocalDeclD `h goal.left fun h => do mkLambdaFVars #[h] (← run h)


private inductive Op where
  | conj | disj | neg | imp | iff
  deriving BEq

private def op? (p : Expr) : Option Op :=
  if p.isAppOf ``And then some .conj
  else if p.isAppOf ``Or then some .disj
  else if p.isAppOf ``Not then some .neg
  else if p.isAppOf ``Iff then some .iff
  else if p.arrow?.isSome then some .imp
  else none

private def reflect (p : Expr) (op : Op) : MetaM Endpoint := do
  if op? p == some op then return {prop := p}
  let some s := sat? p | throwError "两端逻辑结构不符"
  let suffix := match op with
    | .conj => `satisfies_conj_iff
    | .disj => `satisfies_disj_iff
    | .neg => `satisfies_neg_iff
    | .imp => `satisfies_imp_iff
    | .iff => `satisfies_iff_iff
  let a ← App.named (project ++ `Formula ++ suffix)
  let some (l,r) := a.body.iff? | failure
  let some v := sat? l | failure
  unify v.model s.model
  unify v.width s.width
  unify v.env s.env
  unify v.code s.code
  return ⟨← inst r, some (← a.check)⟩

private def parts (op : Op) (p : Expr) : Expr × Expr :=
  match op with
  | .imp => (p.bindingDomain!,p.bindingBody!)
  | .neg => (p.appArg!,p.appArg!)
  | _ => (p.appFn!.appArg!,p.appArg!)

/-- 只按命题的外层联结词拆解。否定和蕴含前件反转方向，双条件的两个分量都须双向。
分量共享局部索引，不对子公式递归尝试传输引理的排列。 -/
private partial def logical (c : Ctx) (g : Goal) (guides : Array Fact) : MetaM Expr := do
  if guides.isEmpty then throwError "请给出非空传输路径"
  if explicitReading guides[0]! || explicitReading guides.back! then return ← atomic c g guides
  let some op := op? g.left <|> op? g.right | return ← atomic c g guides
  -- 已有命名读法时保留整个公式，这也保留了跨联结词共享的绑定和全称量词。
  if isSat g.left != isSat g.right then
    if !(← mixedNames c g).isEmpty then return ← atomic c g guides
  let some (a,b) ← probe (do pure (← reflect g.left op,← reflect g.right op))
    | return ← atomic c g guides
  let (l,r) := parts op a.prop
  let (x,y) := parts op b.prop
  let both := g.iff || op == .iff
  let rev := !both && (op == .neg || op == .imp)
  let first ← if rev then logical c ⟨x,l,none,false⟩ guides.reverse
    else logical c ⟨l,x,none,both⟩ guides
  if op == .neg then
    return ← wrap g a b (← mkAppM (if both then ``not_congr else ``mt) #[first])
  let second ← logical c ⟨r,y,none,both⟩ guides
  let t ← if op == .imp && !both then do
      withLocalDeclD `f a.prop fun f => withLocalDeclD `h x fun h => do
        mkLambdaFVars #[f,h] (second.beta #[mkApp f (first.beta #[h])])
    else do
      let n := match op with
        | .conj => if both then ``and_congr else ``And.imp
        | .disj => if both then ``or_congr else ``Or.imp
        | .imp => ``imp_congr
        | .iff => ``iff_congr
        | .neg => unreachable!
      mkAppM n #[first,second]
  let t ← if !g.iff && both then mkAppM ``Iff.mp #[t] else pure t
  wrap g a b t

def transfer (c : Ctx) (goal : Goal) (guides : Array Fact) : MetaM Expr := do
  let rules := c.hints.extract 0 (c.hints.size-guides.size)
  if !rules.any (·.t.getForallBody.isAppOf ``Iff) then return ← logical c goal guides
  let a ← expose c rules goal.left
  let b ← expose c rules goal.right
  if a.proof?.isNone && b.proof?.isNone then return ← logical c goal guides
  let a := if nameOf b.prop == nameOf goal.left && b.proof?.isSome && nameOf goal.left != nameOf goal.right then
      {prop := goal.left} else a
  let t ← logical c {left := a.prop, right := b.prop, iff := goal.iff} guides
  wrap goal a b t

open Lean Meta Elab Tactic

private def termValue (t : Term) (partialApp := false) : TacticM Expr := do
  let e ← withoutRecover <| elabTermForApply t (mayPostpone := false)
  let e ← instantiateMVars e
  if e.isMVar || e.hasSorry then throwErrorAt t "请提供已有证明或映射"
  if e.hasExprMVar then
    unless partialApp do throwErrorAt t "请固定该项的必要参数"
    return (← abstractMVars e (levels := false)).expr
  return e

/-- 追图参数与传输提示共享精化方式，未指定的局部参数抽象回量词。 -/
def readFact (t : Term) : TacticM Flow.Fact := do
  let e ← termValue t true
  return ⟨← instantiateMVars (← inferType e), e, none⟩

/-- 保留显式标注中的模型信息。Subtype.val 等投影本身的类型只记住载体。 -/
private def guideValue (t : Term) : TacticM Fact := do
  match t with
  | `(($f:term : $ty:term)) =>
    let u ← Term.elabType ty
    let v ← withoutRecover <| elabTermEnsuringType f (some u)
    let e ← instantiateMVars v
    if e.hasSorry || e.hasExprMVar then throwErrorAt t "映射仍有未确定的参数"
    return ⟨e,← inst u⟩
  | _ => Fact.of (← termValue t true)

def run (from? : Option Term) (via : Term) (hs : Array Term) (rd : Option Ident)
    (along := false) : TacticM Unit :=
    withMainContext do
  let g ← getMainGoal
  let mut target ← inst (← g.getType)
  while target.isLet do
    target := norm (target.letBody!.instantiate1 target.letValue!)
  let e ← withNewMCtxDepth do
    let goal : Goal ← if let some t := from? then do
        let v ← termValue t
        pure ⟨← inst (← inferType v),target,some v,false⟩
      else if let some (p,q) := target.iff? then pure ⟨p,q,none,true⟩
      else if let some (p,q) := target.arrow? then pure ⟨p,q,none,false⟩
      else throwError "目标应为等价或蕴含，也可用 from 提供源命题"
    let path := match via with
      | `([$ts,*]) => ts.getElems
      | _ => #[via]
    let reads ← rd.mapM fun r => realizeGlobalConstNoOverloadWithInfo r
    if along then
      let facts ← hs.mapM readFact
      let c ← Ctx.build (facts.map (·.proof))
      let maps ← path.reverse.mapM fun t => do pure (c.key (← termValue t))
      return ← Chase.Along.transfer {c with reads := reads.toArray} goal target maps facts
    let gs ← path.mapM guideValue
    let mut c ← Ctx.build ((← hs.mapM fun t => termValue t true) ++ gs.map (·.e))
    if let some r := reads then c := {c with reads := #[r]}
    transfer c goal gs
  unless ← g.checkedAssign e do throwError "传输生成的证明超出当前分支"
  replaceMainGoal []

/-- 沿显式给出的传输路径对齐模型、公式和赋值。 -/
syntax "transferₛ " (&"from " term:max)? &"via " term:max
  (" using " "[" term,* "]")? (&" reading " ident)? : tactic

/-- 按复合次序给出图对象。例如 [g, f] 先沿 f，再沿 g。 -/
syntax "transferₛ " (&"from " term:max)? &"along " term:max
  (" using " "[" term,* "]")? (&" reading " ident)? : tactic

elab_rules : tactic
| `(tactic| transferₛ $[from $h:term]? via $v:term $[using [$ts:term,*]]? $[reading $r:ident]?) =>
  run h v (ts.map (·.getElems) |>.getD #[]) r
| `(tactic| transferₛ $[from $h:term]? along $v:term $[using [$ts:term,*]]? $[reading $r:ident]?) =>
  run h v (ts.map (·.getElems) |>.getD #[]) r true

end YesMetaZFC.Tactic.Transfer
