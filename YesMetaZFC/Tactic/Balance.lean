import YesMetaZFC.Tactic.Flow
import YesMetaZFC.Tactic.ObtainDep
import YesMetaZFC.Tactic.Chase.Prove
import Lean.Elab.Tactic.ElabTerm
import Lean.Elab.App
import Lean.Meta.AbstractMVars
import Lean.Meta.Tactic.TryThis

/-! # 定理参数配平

只组合显式给出的项和局部证据，输出普通的定理应用。每个候选都可独立实例化。
调用者指定数学依赖，本模块处理参数顺序、共享变量和由类型决定的对象。

* `balance via [h]` 从给定读法取出局部证据，`balance [f] via [h]` 还可调用配平引理。
* `balance [f, g]` 要求完全闭合。可以写 `f (x := a)` 固定对象。
* `refine_balance [f, g]` 保留仍需给出的参数，可按原绑定名继续证明。
* `balance? [f, g]` 给出可重放的直接证明建议。用 `trace.balance` 查看连接方案。

固定命题用前向传播。有限的直接匹配转为自然连接，先取连接树，再尝试单列条件化
和宽度二消元。其余情况在给定的候选与深度预算内回溯。搜不到证明不意味着命题为假。
结论以谓词参数为首时，优先匹配同名同型的局部关系。局部函数只有列入参数表才会被应用。
类型类参数按 Lean 的常规方式合成。
-/

open Lean Meta Elab Tactic

register_option balance.maxSteps : Nat := {
  defValue := 1024
  descr := "配平时统一尝试和列值分支的合计上限"
}

register_option balance.maxDepth : Nat := {
  defValue := 12
  descr := "回溯时引理和局部全称证明的最大嵌套层数"
}

namespace YesMetaZFC.Tactic.Balance

initialize registerTraceClass `balance

/-- 一个引理的不同调用相互独立，包括用户只填了一部分参数的情形。 -/
private structure Rule where
  e : Expr
  t : Expr
  us : Array Name
  arity : Nat
  key : Option HeadIndex

private def head_key (t : Expr) : Option HeadIndex :=
  let h := t.getAppFn.consumeMData
  if h.isBVar || h.isMVar || h.isLet || h.isLambda then none else some t.toHeadIndex

/-- 若靠后的命名参数依赖前面的证据，普通偏应用会把省略的证据提升为
依赖此前所有参数的函数。只补到最后一个命名参数，仍由 Lean 精化应用。 -/
private def elab_rule (s : Term) : TacticM Expr := do
  if s.raw.isOfKind ``Parser.Term.app && s.raw[0].isIdent then
    let (fn, named, args, dots) ← Term.expandApp s.raw
    if !dots && !named.isEmpty then
      if let some f ← Term.resolveId? fn (withInfo := true) then
        let mut left := named.map (·.name)
        let mut t ← inferType f
        let mut n := 0
        while !left.isEmpty do
          let .forallE name _ b bi := t | break
          if left.contains name then left := left.erase name
          else if bi.isExplicit then n := n + 1
          t := b
        if left.isEmpty then
          let hole ← `(_)
          let args := args ++ Array.replicate (n - args.size) (.stx hole)
          return ← runTermElab <| Term.elabAppArgs f named args none false false
  elabTermForApply s (mayPostpone := false)

/-- 给偏应用中抽象出来的位置恢复原定理的参数名，便于按名继续证明。 -/
private def restore_names (e t : Expr) (n : Nat) : MetaM Expr := do
  if n == 0 then return t
  let b := e.getLambdaBody
  let f := b.getAppFn
  if f.hasLooseBVars then return t
  let mut ns := Array.replicate n none
  for x in b.getAppArgs, name in (← inferType f).getForallBinderNames do
    if let .bvar j := x then
      let i := e.getNumHeadLambdas - 1 - j
      if h : i < ns.size then ns := ns.set i (some name)
  return t.updateBinderNames ns.toList

private def read_rule (s : Term) : TacticM Rule := withRef s do
  let a ← withNewMCtxDepth do
    let e ← withoutRecover <| elab_rule s
    -- 点记号在接收者之前省略参数时，也可能产生依赖前面证明的函数占位。
    let e ← if s.raw.isIdent && e.isLambda && e.hasExprMVar then
        withoutRecover <| elabTermForApply (← `($s ..)) (mayPostpone := false)
      else pure e
    if e.hasSorry || e.isMVar then throwError "配平需要已给出的定理或项"
    abstractMVars e
  -- 无类型标注的 have 可能把已赋值的类型元变量保存在局部声明中。
  -- 先取出实际的全称式，再读参数个数和结论首符号。
  let type ← instantiateMVars (← inferType a.expr)
  let t ← restore_names a.expr type.consumeMData a.numMVars
  return ⟨a.expr, t, a.paramNames, t.getForallArity, head_key t.getForallBody⟩

private structure Fact where
  e : Expr
  t : Expr
  deriving Inhabited

/-- 只读定义右端的首符号；不展开公式正文。不同封装可能有同一个外层构造。 -/
private def outer (env : Environment) (t : Expr) (h : HeadIndex) : HeadIndex := Id.run do
  let .const c := h | return h
  let some (.defnInfo d) := env.find? c | return h
  let b := d.value.getLambdaBody
  if let .bvar i := b.getAppFn then
    let j := d.value.getNumHeadLambdas - i - 1
    if j < t.getAppNumArgs then return (head_key (t.getArg! j)).getD h
  return (head_key b).getD h

/-- 精确命中与按首符号筛选分开。局部函数作为整体证据，只有显式列出的函数才会应用。 -/
private structure Pool where
  facts : Std.HashMap HeadIndex (Array Fact) := {}
  related : Std.HashMap HeadIndex (Array Fact) := {}
  known : Std.HashMap Expr Expr := {}
  lets : Std.HashMap Expr Expr := {}
  roots : Array Rule
  rules : Array Rule
  byHead : Std.HashMap (Option HeadIndex) (Array Rule) := {}
  limit : Nat
  depth : Nat
  first : Nat
  keep : Bool := false
  positions : Std.HashMap (FVarId × Nat) (Array Fact) := {}

private def surface (t : Expr) : Expr :=
  let t := t.consumeMData
  if t.getAppFn.isLet then t.getAppFn.betaRev t.getAppRevArgs (useZeta := true)
  else t.headBeta

private def Pool.add (p : Pool) (env : Environment) (t v : Expr) : Pool :=
  let t := surface t
  let k := t.toHeadIndex
  let h := outer env t k
  let f : Fact := ⟨v, t⟩
  let related := if k == h then p.related
    else p.related.alter h fun fs => some ((fs.getD #[]).push f)
  { p with
    facts := p.facts.alter k fun fs => some ((fs.getD #[]).push f)
    related, known := p.known.insert t v }

private def read_pool (roots : Array Rule) (keep : Bool) : TacticM Pool := do
  let opts ← getOptions
  let env ← getEnv
  let mut p : Pool := {
    roots, keep, rules := #[], limit := balance.maxSteps.get opts
    depth := balance.maxDepth.get opts, first := (← getMCtx).mvarCounter }
  -- 已实例化的证据与局部假设走同一索引，列出的数据项仍可用来消歧。
  for r in roots do
    if r.arity == 0 && r.us.isEmpty && !r.t.hasMVar && (← isProp r.t) then
      if !p.known.contains r.t then p := p.add env r.t r.e
    else
      p := { p with
        rules := p.rules.push r
        byHead := p.byHead.alter r.key fun rs => some ((rs.getD #[]).push r) }
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if let some v := d.value? then
        let v := (← instantiateMVars v).consumeMData
        if v.isApp || v.isLambda then
          p := { p with lets := p.lets.insert v d.toExpr }
      let t ← instantiateMVars d.type
      if p.known.contains t then
        if ← isProp t then continue
      p := p.add env t d.toExpr
  return p

/-- 结论由待填谓词给出时，可用局部同名、同型的关系实例化引理的参数前缀。
先按实例化后的结论建立索引，失败时仍可使用原引理。缺少关系时不构造常值函数，
也不按名字猜对象或证明。 -/
private def Rule.local_relations (r : Rule) : MetaM Rule := do
  if !r.t.getForallBody.getAppFn.isBVar then return r
  withNewMCtxDepth do
    let us ← r.us.mapM fun _ => mkFreshLevelMVar
    let mut t := r.t.instantiateLevelParamsArray r.us us
    let mut xs := #[]
    let mut found := false
    while let .forallE n d b bi := t do
      if !bi.isExplicit && !bi.isInstImplicit && !found then
        let x ← mkFreshExprMVar d
        xs := xs.push x
        t := b.instantiate1 x
      else
        if !bi.isExplicit || !d.isForall || !d.getForallBody.isProp then break
        let some f := (← getLCtx).findFromUserName? n | return r
        if f.isImplementationDetail || n.isAnonymous || n.hasMacroScopes then return r
        unless ← withReducible <| isDefEq d (← instantiateMVars f.type) do return r
        xs := xs.push f.toExpr
        t := b.instantiate1 f.toExpr
        found := true
    if !found then return r
    t ← instantiateMVars t
    let some k := head_key t.getForallBody | return r
    let e ← instantiateMVars ((r.e.instantiateLevelParamsArray r.us us).beta xs)
    if t.hasMVar || e.hasMVar then return r
    return ⟨e, t, #[], t.getForallArity, some k⟩

/-- 当显式给出的项返回的是以全称式定义的谓词时，必要时才把它继续应用。
例如传递性本身仍是可传入的证据，也可以再接收两个成员关系。 -/
private def expose_arrows (p : Pool) : MetaM Pool := do
  let env ← getEnv
  let mut q := p
  let mut positions := p.positions
  for (_, fs) in p.facts do
    for f in fs do
      if !f.t.isApp then continue
      for x in f.t.getAppRevArgs, i in [:f.t.getAppNumArgs - 1] do
        if let .fvar v := x then
          positions := positions.alter (v,i) fun a => some ((a.getD #[]).push f)
  q := { q with positions }
  for r in p.roots do
    let some k := r.key | continue
    if outer env r.t.getForallBody k != .forallE || k == .forallE then continue
    let t ← forallTelescope r.t fun xs b => do
      mkForallFVars xs (← whnf b)
    if t.getForallArity <= r.arity then continue
    let rule := { r with t, arity := t.getForallArity, key := head_key t.getForallBody }
    q := { q with
      roots := q.roots.push rule
      rules := q.rules.push rule
      byHead := q.byHead.alter rule.key fun rs => some ((rs.getD #[]).push rule) }
  return q

/-- 参数已经确定的命题蕴含。只接受正文不依赖前面证明项的箭头。 -/
private structure Clause where
  f : Expr
  hyps : Array Expr
  out : Expr
  deriving Inhabited

private def fixed_clause (r : Rule) : MetaM (Option Clause) := do
  if !r.us.isEmpty || r.t.hasMVar || !(← isProp r.t) then return none
  let mut t := r.t
  let mut hyps := #[]
  while let .forallE _ d b bi := t do
    if b.hasLooseBVars || bi.isInstImplicit || !(← isProp d) then return none
    hyps := hyps.push d
    t := b
  return some ⟨r.e, hyps, t⟩

/-- 若整个问题只有命题字母和无依赖的蕴含，前向传播达到不动点就已判定。
逆向只走一次未满足的依赖边，报告无来源的前提；不为每条失败路径重搜。 -/
private def fixed_failure (p : Pool) (cs : Array Clause) (target : Expr)
    (facts : Std.HashMap Expr Expr) : MetaM Unit := do
  if p.keep || cs.size != p.rules.size || !target.isFVar || facts.contains target then return
  let mut parents : Std.HashMap Expr (List Clause) := {}
  for c in cs do
    if !c.out.isFVar || !c.hyps.all (·.isFVar) then return
    if (← c.out.fvarId!.getDecl).isLet then return
    parents := parents.insert c.out (c :: parents[c.out]?.getD [])
  -- 若某个局部谓词可能展开成命题字母，仍让统一器检查。
  for (k, fs) in p.facts do
    match k with
    | .sort | .forallE => continue
    | .fvar v => if (← v.getDecl).isLet then return
    | _ => if ← isProp fs[0]!.t then return
  let mut seen : Std.HashSet Expr := {}
  let mut todo := [target]
  let mut missing := #[]
  while let t :: rest := todo do
    todo := rest
    if seen.contains t || facts.contains t then continue
    if (← t.fvarId!.getDecl).isLet then return
    seen := seen.insert t
    if let some clauses := parents[t]? then
      for c in clauses do todo := c.hyps.toList ++ todo
    else missing := missing.push t
  if missing.isEmpty then throwError "balance 无法配平 {target}，存在没有独立证据的循环依赖"
  throwError "balance 无法配平 {target}，相关依赖中没有来源的前提为 {MessageData.joinSep (missing.toList.map MessageData.ofExpr) "、"}"

/-- 每个命题首次得到证明时，仅唤醒等待它的规则。所有依赖边各处理一次，
循环不能自行提供证据。相同中间结论直接指向第一次构造的证明项。 -/
private def propagate (p : Pool) (target : Expr) : MetaM (Option Expr × Pool) := do
  let cs ← p.rules.filterMapM fixed_clause
  if cs.isEmpty then return (none, p)
  let mut facts := p.known
  let mut watch : Std.HashMap Expr (List Nat) := {}
  let mut count := #[]
  let mut queue := #[]
  for c in cs, i in [:cs.size] do
    let mut k := 0
    for t in c.hyps do
      if facts.contains t then continue
      watch := watch.insert t (i :: watch[t]?.getD [])
      k := k+1
    count := count.push k
    if k == 0 then queue := queue.push i
  for j in [:cs.size] do
    if j >= queue.size then break
    let c := cs[queue[j]!]!
    if c.out != target && facts.contains c.out then continue
    let v := c.f.beta (c.hyps.map fun t => facts[t]!)
    if c.out == target then return (some v, p)
    facts := facts.insert c.out v
    for i in watch[c.out]?.getD [] do
      let k := count[i]! - 1
      count := count.set! i k
      if k == 0 then queue := queue.push i
  fixed_failure p cs target facts
  return (none, { p with known := facts })

/-- 每个待填位置保留原绑定名与来源，便于解释缺口。 -/
private structure Slot where
  id : MVarId
  inst : Bool
  parent : Expr
  path : List (Expr × Expr)

private def Rule.cuts (r : Rule) (t : Expr) : List Nat :=
  let n := r.arity - t.getForallArity
  if n == r.arity then [n] else [n, r.arity]

/-- 固定谓词后逐个比较实参。比较失败时连同此前得到的参数赋值一起回滚；
不把一个不匹配的谓词调用展开成整段集合论定义。 -/
private def same_args (s t : Expr) : MetaM Bool := do
  let saved ← Meta.saveState
  for x in s.getAppArgs, y in t.getAppArgs do
    if x != y then
      unless ← isDefEq x y do
        saved.restore
        return false
  return true

private def same (s t : Expr) : MetaM Bool := do
  if s == t then return true
  if ← withReducible <| isDefEq s t then return true
  withDefault do
    if s.isApp && s.getAppFn.isConst && s.getAppFn == t.getAppFn && s.getAppNumArgs == t.getAppNumArgs then
      return ← same_args s t
    if let some c := s.getAppFn.constName? then
      if t.isAppOf c then
        return ← withCanUnfoldPred (fun cfg info =>
          if info.name == c then pure false else canUnfoldDefault cfg info) <| isDefEq s t
      if outer (← getEnv) s (.const c) == t.toHeadIndex then
        if let some b ← unfoldDefinition? s then
          if b.getAppFn == t.getAppFn && b.getAppNumArgs == t.getAppNumArgs then
            if ← same_args b t then return true
    isDefEq s t

/-- 不能从 `eval ?ω ?ρ` 反解出项和环境时，暂存等式。
只有重新核对结论成立后才把整个应用交给调用者。 -/
private structure Pending where
  id : Option MVarId
  val : Expr
  result : Expr
  target : Expr

private def commit (id : Option MVarId) (e : Expr) : MetaM Bool := do
  let some g := id | return true
  if ← g.isAssignedOrDelayedAssigned then return ← same (mkMVar g) e
  g.checkedAssign e

private def resume (checks : List Pending) : MetaM (Option (List Pending)) := do
  let mut rest := []
  for c in checks do
    let b ← instantiateMVars c.result
    let t ← instantiateMVars c.target
    if b == c.result && t == c.target then
      rest := c :: rest
    else if ← same b t then
      unless ← commit c.id c.val do return none
    else if b.hasExprMVar || t.hasExprMVar then
      rest := { c with result := b, target := t } :: rest
    else return none
  return some rest

/-- 同首符号的结论先配齐可直接读出的参数，固定位置冲突立即剪枝。 -/
private def delay_match (b t : Expr) : MetaM Bool := do
  if !b.isApp || b.getAppNumArgs != t.getAppNumArgs || head_key b != head_key t then
    return false
  unless ← same b.getAppFn t.getAppFn do return false
  let mut wait := false
  for x in b.getAppArgs, y in t.getAppArgs do
    if ← same x y then continue
    if !(x.hasExprMVar || y.hasExprMVar) then return false
    wait := true
  return wait

private structure App where
  val : Expr
  args : Array Slot
  later : Option Pending

/-- 只有一份同头证据且没有候选引理产出该谓词时，直接把约束写回参数列。
不提前选择数据，不为此展开半透明定义；有竞争的前提留给连接或回溯。 -/
private def sole_fact (p : Pool) (x : MVarId) : MetaM Bool := do
  let t ← x.getType
  if !t.hasExprMVar || !t.isApp then return false
  let .const c _ := t.getAppFn | return false
  let k := HeadIndex.const c
  let some fs := p.facts[k]? | return false
  if fs.size != 1 || p.byHead.contains none || p.byHead.contains (some k) ||
      p.related.contains k || !p.positions.isEmpty then return false
  let u ← instantiateMVars t
  if !u.hasExprMVar || !(← isProp u) then return false
  let f := fs[0]!
  if ← withReducible <| isDefEq u f.t then
    x.assign f.e
    return true
  return false

/-- 先统一结论，再把同一参数列交给全部前提，保留尚未应用的全称结论。 -/
private def Rule.apply? (r : Rule) (p : Pool) (n : Nat) (t : Expr) (path : List (Expr × Expr))
    (id : Option MVarId := none) : MetaM (Option App) := do
  let us ← r.us.mapM fun _ => mkFreshLevelMVar
  let f := r.e.instantiateLevelParamsArray r.us us
  let u := r.t.instantiateLevelParamsArray r.us us
  let (xs, bs, b) ← forallMetaBoundedTelescope u n
  let val := f.beta xs
  let mut later := none
  if ← same b t then
    unless ← commit id val do return none
  else
    unless ← delay_match b t do return none
    later := some (⟨id, val, b, t⟩ : Pending)
  let mut args := #[]
  for x in xs, bi in bs do
    unless ← x.mvarId!.isAssignedOrDelayedAssigned do
      if bi.isExplicit then
        if ← sole_fact p x.mvarId! then continue
      args := args.push (⟨x.mvarId!, bi.isInstImplicit, f.getLambdaBody.getAppFn, (r.e, t) :: path⟩ : Slot)
  return some ⟨val, args, later⟩

private structure Need where
  index : Nat
  s : Slot
  t : Expr
  prop : Bool
  facts : Array Fact
  rules : Array Rule

private def Pool.candidates (p : Pool) (s : Slot) (t : Expr) : Array Rule := Id.run do
  let key := head_key t.getForallBody
  let mut rs := p.byHead[key]?.getD #[]
  if key.isSome then rs := rs ++ p.byHead.getD none #[]
  if rs.isEmpty then return rs
  -- 先用当前路径尚未出现的引理。递归调用要等共享参数确定后才展开。
  let (fresh, again) := rs.partition fun r => !s.path.any (·.1 == r.e)
  return if t.hasExprMVar then fresh else fresh ++ again

/-- 同一路径上重用同一规则之前，先检查不变参数能否落到证据上。
若 R 是刚性关系且只有一条产出规则，某个 R 前提原位保留了结论的一组参数，
沿这个前提下降的任意有限证明必以同样取值的局部证据结束。其他产出路线、
定义展开或尚未确定的参数都不作此剪枝。 -/
private def Pool.supports_repeat (p : Pool) (r : Rule) (t : Expr) : MetaM Bool := do
  let some k := r.key | return true
  if t.hasMVar || t.toHeadIndex != k || p.byHead.contains none ||
      (p.byHead.getD (some k) #[]).size != 1 || p.related.contains k then return true
  match k with
  | .fvar v => if (← v.getDecl).isLet then return true
  | .const c =>
    match (← getEnv).find? c with
    | some (.axiomInfo _) | some (.opaqueInfo _) | some (.inductInfo _) => pure ()
    | _ => return true
  | _ => return true
  let out := r.t.getForallBody
  let arity := out.getAppNumArgs
  if arity == 0 || t.getAppNumArgs != arity then return true
  let fs := p.facts.getD k #[]
  let mut u := r.t
  for i in [:r.arity] do
    let .forallE _ d b _ := u | break
    u := b
    if d.getAppFn != out.getAppFn || d.getAppNumArgs != arity then continue
    let lhs := (d.liftLooseBVars 0 (r.arity-i)).getAppArgs
    let rhs := out.getAppArgs
    let keep := (Array.range arity).filter fun j => lhs[j]! == rhs[j]!
    if keep.isEmpty then continue
    let ok ← fs.anyM fun f => do
      if f.t.hasMVar || f.t.getAppNumArgs != arity then return true
      keep.allM fun j => withNewMCtxDepth <| isDefEq (t.getArg! j) (f.t.getArg! j)
    unless ok do return false
  return true

/-- 有多个构造子的归纳类型上，局部常量与已给定构造子不能定义相等。
单构造子结构可能有 η 律，命题还须考虑证明无关性。 -/
private def ctor_clash (x y : Expr) : MetaM Bool := do
  let .fvar v := y | return false
  let .const c _ := x.getAppFn | return false
  let some (.ctorInfo d) := (← getEnv).find? c | return false
  let some (.inductInfo i) := (← getEnv).find? d.induct | return false
  if i.ctors.length < 2 || (← v.getDecl).isLet then return false
  return !(← isProof x)

/-- 相同谓词的固定参数先行筛选。例如左右两个模型各有一组对应的证据，
已经给定的末位标号可以直接排除另一组。局部定义和证明仍允许定义相等。 -/
private def compatible (t : Expr) (f : Fact) : MetaM Bool := do
  if t.isForall then
    if t.getForallArity != f.t.getForallArity then return false
    let env ← getEnv
    if let some a := head_key t.getForallBody then
      if let some b := head_key f.t.getForallBody then
        if a != b && outer env t.getForallBody a != outer env f.t.getForallBody b then return false
  if t.getAppNumArgs != f.t.getAppNumArgs then return true
  for x in t.getAppArgs, y in f.t.getAppArgs do
    if x == y then continue
    if x.isFVar && y.isFVar then
      unless (← x.fvarId!.getDecl).isLet || (← y.fvarId!.getDecl).isLet || (← isProof x) do
        return false
    if x.isLit && y.isLit then return false
    if x.isFVar && y.isApp then
      if ← ctor_clash y x then return false
    if y.isFVar && x.isApp then
      if ← ctor_clash x y then return false
  return true

/-- 先走同名接口。已知全部对象时，也可按定义体的外层与相同的末参数
找到另一封装（例如有序对成员关系和图的读出关系），仍由定义相等裁定。 -/
private def alternatives (p : Pool) (t : Expr) : MetaM (Array Fact) := do
  if t.hasExprMVar || t.isForall then return #[]
  let k := t.toHeadIndex
  let h := outer (← getEnv) t k
  let mut fs := if let .fvar .. := k then #[] else p.related[k]?.getD #[]
  if k != h then
    if let .fvar .. := h then return fs
    fs := fs ++ p.facts[h]?.getD #[]
    if t.isApp then
      for f in p.related[h]?.getD #[] do
        if f.t.isApp && f.t.appArg! == t.appArg! && f.t.toHeadIndex != k then
          fs := fs.push f
  return fs

/-- 不同封装可能没有同名首符号。第二轮按从右计的固定对象位置对齐，
只用它缩小候选范围；最终仍要核对完整类型。 -/
private def Pool.aligned (p : Pool) (t : Expr) : Array Fact := Id.run do
  let mut best := #[]
  for x in t.getAppRevArgs, i in [:t.getAppNumArgs - 1] do
    if let .fvar v := x then
      if let some fs := p.positions[(v,i)]? then
        if best.isEmpty || fs.size < best.size then best := fs
  return best.filter (·.t.toHeadIndex != t.toHeadIndex)

/-- 固定位置已经逐字相同的唯一证据优先。其余位置可能是很大的复合算子，
先让相邻前提确定其中的参数，常可免去整次约化。 -/
private def Need.direct (n : Need) : Bool := Id.run do
  if n.facts.size != 1 then return false
  let f := n.facts[0]!.t
  if n.t.getAppFn != f.getAppFn || n.t.getAppNumArgs != f.getAppNumArgs then return false
  for x in n.t.getAppArgs, y in f.getAppArgs do
    if !x.hasExprMVar && x != y then return false
  return true

/-- 沿最右未定实参比较已知的应用结构。`R (F (G ?x))` 比 `R (F ?x)`
多一个可供辨识的函数符号。同分时按绑定次序，不用临时名字的哈希。 -/
private def specificity : Expr → Nat
  | .app f a => if a.hasExprMVar then 1 + specificity a
                else if f.hasExprMVar then specificity f else 0
  | .mdata _ e => specificity e
  | _ => 0

/-- 同型数据暂不选取。先读能确定多项数据的稀有前提，最后再处理剩余的对象。 -/
private def Need.lt (a b : Need) : Bool :=
  let x := a.facts.size + a.rules.size
  let y := b.facts.size + b.rules.size
  if a.prop != b.prop then a.prop
  else if !a.prop && a.t.hasExprMVar != b.t.hasExprMVar then a.t.hasExprMVar
  else if x != y then x < y
  else if x == 1 && a.direct != b.direct then a.direct
  else if a.t.getAppNumArgs != b.t.getAppNumArgs then a.t.getAppNumArgs > b.t.getAppNumArgs
  else
    let u := specificity a.t
    let v := specificity b.t
    if u == v then a.index < b.index else u > v

private abbrev Known := Std.HashMap Expr Expr

private def scan (p : Pool) (todo : Array Slot) (known : Known) : MetaM (Array Need) := do
  let mut rest := #[]
  let mut reps : Std.HashMap Expr MVarId := {}
  for s in todo do
    if ← s.id.isAssignedOrDelayedAssigned then continue
    let decl ← s.id.getDecl
    let t := surface (← instantiateMVars decl.type)
    let prop ← isProp t
    if prop then
      -- 同一前提只做一次，未解时也共用同一个子目标。
      if let some id := reps[t]? then
        s.id.assign (mkMVar id)
        continue
      reps := reps.insert t s.id
    if !t.hasExprMVar then
      if prop then
        if let some v := known[t]? then
          let v ← instantiateMVars v
          if !v.hasExprMVar then
            s.id.assign v
            continue
      if s.inst then
        if let .some v ← trySynthInstance t then
          s.id.assign v
          continue
    let k := t.toHeadIndex
    let mut fs := p.facts[k]?.getD #[]
    if let .fvar .. := k then
      fs := fs ++ p.related[k]?.getD #[]
    else if let h@(.fvar ..) := outer (← getEnv) t k then
      fs := fs ++ p.facts[h]?.getD #[]
    if prop && fs.isEmpty && t.hasExprMVar then
      let h := outer (← getEnv) t k
      if h != k && h != .forallE && h != .const ``And && h != .const ``Exists then
        fs := p.facts[h]?.getD #[]
    if prop && fs.isEmpty && !p.positions.isEmpty && t.isApp then fs := p.aligned t
    if prop && !fs.isEmpty && (t.isForall || t.getAppArgs.any fun x => x.isFVar || x.isLit) then
      fs ← fs.filterM (compatible t)
    let mut rs := p.candidates s t
    if prop && rs.isEmpty && !p.positions.isEmpty then
      let h := outer (← getEnv) t k
      if h != k then rs := p.byHead.getD (some h) #[]
    rest := rest.push (⟨decl.index, s, t, prop, fs, rs⟩ : Need)
  return rest

/-! ## 共享参数的自然连接

每张表对应一个待证前提。列是尚未确定的参数，行是已有证据以及它给出的参数值。
若所有出现同一列的表在树中连通，则子树与外部只需在父边的公共列上一致。
-/
private structure Row where
  vals : Array Expr
  proof : Expr
  deriving Inhabited

private structure Table where
  id : MVarId
  cols : Array MVarId
  rows : Array Row
  deriving Inhabited

private structure Link where
  parent : Nat
  child : Nat
  left : Array Nat
  right : Array Nat
  deriving Inhabited

/-- 最大基数搜索。列第一次出现时，只更新含有该列的未访问表。
桶号是已见列数，过期项在取出时丢弃。父表必须同时覆盖当前表的全部已见列；
这正是逐列连通的条件。互不相交的分支用空键连到根。 -/
private def join_tree (ts : Array Table) (skip : Option MVarId := none) :
    Option (Array Link) := Id.run do
  let n := ts.size
  let mut occ : Std.HashMap MVarId (List Nat) := {}
  let mut index : Array (Std.HashMap MVarId Nat) := #[]
  let mut width := 0
  for t in ts, i in [:n] do
    let mut cols : Std.HashMap MVarId Nat := {}
    for x in t.cols, j in [:t.cols.size] do
      if skip == some x then continue
      occ := occ.insert x (i :: occ[x]?.getD [])
      cols := cols.insert x j
    width := max width cols.size
    index := index.push cols
  let mut bins : Array (List Nat) := Array.replicate (width + 1) []
  bins := bins.set! 0 (List.range n)
  let mut top := 0
  let mut prev := Array.replicate n 0
  let mut count := Array.replicate n 0
  let mut used := Array.replicate n false
  let mut seen : Std.HashSet MVarId := {}
  let mut tree := #[]
  for k in [:n] do
    let mut i := n
    while i == n do
      match bins[top]! with
      | [] =>
        if top == 0 then return none
        top := top - 1
      | j :: tail =>
        bins := bins.set! top tail
        if !used[j]! then i := j
    used := used.set! i true
    let p := prev[i]!
    let mut left := #[]
    let mut right := #[]
    for x in ts[i]!.cols, j in [:ts[i]!.cols.size] do
      if skip == some x then continue
      if seen.contains x then
        let some l := index[p]![x]? | return none
        left := left.push l
        right := right.push j
      else
        seen := seen.insert x
        for q in occ[x]?.getD [] do
          if used[q]! then continue
          let w := count[q]! + 1
          count := count.set! q w
          prev := prev.set! q i
          bins := bins.set! w (q :: bins[w]!)
          top := max w top
    if k > 0 then tree := tree.push (⟨p, i, left, right⟩ : Link)
  return some tree

private def Row.project (r : Row) (cols : Array Nat) : Array Expr :=
  cols.map fun i => r.vals[i]!

/-- 自叶向根做半连接；自根向叶只取一行。每条边只读父子两表，不生成笛卡尔积。 -/
private def pick_rows (tables : Array (Array Row)) (tree : Array Link) :
    Option (Array Row) := do
  let mut rows := tables
  for e in tree.reverse do
    let mut keys : Std.HashSet (Array Expr) := {}
    for r in rows[e.child]! do keys := keys.insert (r.project e.right)
    let ok := rows[e.parent]!.filter fun r => keys.contains (r.project e.left)
    guard (!ok.isEmpty)
    rows := rows.set! e.parent ok
  let first ← rows[0]![0]?
  let mut chosen := Array.replicate rows.size first
  for e in tree do
    let key := chosen[e.parent]!.project e.left
    let child ← rows[e.child]!.find? fun r => r.project e.right == key
    chosen := chosen.set! e.child child
  return chosen

/-- 直接出现的未知量才作为列。复杂的高阶匹配和非同形的候选交还给统一器。
同一列在一行内出现多次时，先核对行内等式。 -/
private def tabulate (cache : Std.HashMap (Expr × Nat) (Array Row)) (n : Need) : MetaM (Option Table) := do
  if !n.prop || !n.rules.isEmpty || !n.t.hasExprMVar ||
      !n.t.isApp || n.t.getAppFn.hasExprMVar then return none
  if n.facts.isEmpty && !n.t.getAppFn.isFVar then return none
  let args := n.t.getAppArgs
  let mut idx : Std.HashMap MVarId Nat := {}
  let mut cols := #[]
  let mut pos := #[]
  let mut repeated := #[]
  let mut fixed := #[]
  for a in args, j in [:args.size] do
    let a := a.consumeMData
    if let .mvar x := a then
      if let some i := idx[x]? then
        repeated := repeated.push (i, j)
      else
        if ← isProof a then return none
        idx := idx.insert x cols.size
        pos := pos.push j
        cols := cols.push x
    else if a.hasExprMVar then return none
    else fixed := fixed.push j
  if cols.isEmpty then return none
  if cols.size == args.size then
    if let some rows := cache[(n.t.getAppFn, cols.size)]? then return some ⟨n.s.id, cols, rows⟩
  let mut rows := #[]
  for f in n.facts do
    if f.t.hasExprMVar || f.t.getAppFn != n.t.getAppFn || f.t.getAppNumArgs != args.size then
      return none
    let ys := f.t.getAppArgs
    if fixed.any (fun j => args[j]! != ys[j]!) then return none
    let vals := pos.map fun j => ys[j]!.consumeMData
    if ← repeated.anyM (fun (i, j) => return !(← withNewMCtxDepth <| isDefEq vals[i]! ys[j]!)) then continue
    rows := rows.push (⟨vals, f.e⟩ : Row)
  return some ⟨n.s.id, cols, rows⟩

/-- 同一关系的不同出现若仅仅改了列名，直接共享原行数组。 -/
private def tables_of (ns : Array Need) : MetaM (Array Table) := do
  let mut cache : Std.HashMap (Expr × Nat) (Array Row) := {}
  let mut ts := #[]
  for n in ns do
    if let some t ← tabulate cache n then
      if t.cols.size == n.t.getAppNumArgs then
        cache := cache.insertIfNew (n.t.getAppFn, t.cols.size) t.rows
      ts := ts.push t
  return ts

/-- 只有刚性谓词和自由数据变量的匹配才可由空连接直接判负。
含局部定义、复杂项或证明无关性的情形，仍可能由定义相等补足。 -/
private def rigid (p : Pool) (ts : Array Table) : MetaM Bool := do
  for t in ts do
    let h := (← instantiateMVars (← t.id.getType)).getAppFn
    let .fvar f := h | return false
    if (← f.getDecl).isLet then return false
    if p.byHead.contains (some (.fvar f)) || p.byHead.contains none then return false
    for x in t.cols do
      let ty ← instantiateMVars (← x.getType)
      if ty.isConstOf ``Nat then continue
      let .fvar a := ty | return false
      if (← a.getDecl).isLet then return false
    for r in t.rows do
      for v in r.vals do
        let .fvar a := v | return false
        if (← a.getDecl).isLet then return false
  return true

/-- 固定一列就能打断所有环时，仅枚举这列在最短相关表中的不同值。
其余列仍由同一棵连接树处理。 -/
private def cut_tree (ts : Array Table) (first : MVarId) : Option (MVarId × Array Link) := Id.run do
  let mut freq : Std.HashMap MVarId Nat := {}
  let mut order := #[]
  for t in ts do
    for x in t.cols do
      if !freq.contains x then order := order.push x
      freq := freq.insert x (freq[x]?.getD 0 + 1)
  for x in order do
    if x == first || freq[x]! < 2 then continue
    if let some plan := join_tree ts (some x) then return some (x, plan)
  return none

private def pick_cut (ts : Array Table) (x : MVarId) (plan : Array Link) :
    Option (Array Row) := Id.run do
  let js := ts.map (·.cols.idxOf? x)
  let mut domain : Option (Array Expr) := none
  for t in ts, j in js do
    if let some i := j then
      if domain.all (·.size > t.rows.size) then
        domain := some (t.rows.map (·.vals[i]!))
  let mut seen : Std.HashSet Expr := {}
  for v in domain.getD #[] do
    if seen.contains v then continue
    seen := seen.insert v
    let mut rows := #[]
    for t in ts, j in js do
      match j with
      | some i => rows := rows.push (t.rows.filter (·.vals[i]! == v))
      | none => rows := rows.push t.rows
    if let some rs := pick_rows rows plan then return some rs
  return none

/-! ## 宽度至多二的消元

原图把同一前提中的未知量两两相连。消去度数不超过二的顶点时，
只在它的两个邻点之间补边；所得图是原图的子式。 -/
private abbrev Neighbors := Std.HashSet MVarId

private def narrow_order (ts : Array Table) : Option (Array MVarId) := Id.run do
  let mut g : Std.HashMap MVarId Neighbors := {}
  let mut vars := #[]
  for t in ts do
    if t.cols.size > 3 then return none
    for x in t.cols do
      if !g.contains x then vars := vars.push x
      g := g.alter x fun a =>
        some (t.cols.foldl (fun b y => if x == y then b else b.insert y) (a.getD {}))
  let mut queue := vars.toList.filter fun x => g[x]!.size ≤ 2
  let mut order := #[]
  while let x :: more := queue do
    queue := more
    let some adj := g[x]? | continue
    g := g.erase x
    order := order.push x
    for y in adj do
      g := g.modify y fun nb =>
        adj.fold (fun a z => if y == z then a else a.insert z) (nb.erase x)
      if g[y]!.size ≤ 2 then queue := y :: queue
  if g.isEmpty then return some order
  return none

private structure Factor where
  cols : Array MVarId
  rows : Std.HashSet (Array Expr)
  deriving Inhabited

/-- 消去 x 后，对每个存活的邻点赋值只记录一份 x 的见证。 -/
private structure Step where
  x : MVarId
  rest : Array MVarId
  witness : Std.HashMap (Array Expr) Expr
  deriving Inhabited

private def positions (xs ys : Array MVarId) : Array Nat :=
  ys.map (xs.idxOf ·)

/-- 取列数最多的约束作为起点。它至多缺一个邻点；
此时只在 x 值相同的两行之间配对，不枚举无关对象。 -/
private def eliminate (x : MVarId) (fs : List Factor) : Step := Id.run do
  let base := fs.foldl (fun a b =>
    if b.cols.size > a.cols.size || (b.cols.size == a.cols.size && b.rows.size < a.rows.size)
    then b else a) fs.head!
  let i := base.cols.idxOf x
  let mut cols := base.cols
  let mut more : Std.HashMap Expr (List Expr) := {}
  for f in fs do
    if let some y := f.cols.find? (!cols.contains ·) then
      cols := cols.push y
      let j := f.cols.idxOf x
      let k := f.cols.idxOf y
      for a in f.rows do more := more.insert a[j]! (a[k]! :: more[a[j]!]?.getD [])
      break
  let checks := fs.map fun f => (positions cols f.cols, f.rows)
  let rest := cols.eraseIdx! i
  let mut found : Std.HashMap (Array Expr) Expr := {}
  for a in base.rows do
    let candidates := if base.cols.size == cols.size then [a]
      else (more[a[i]!]?.getD []).map (a.push ·)
    for b in candidates do
      let key := b.eraseIdx! i
      if found.contains key then continue
      if checks.all (fun (js, rows) => rows.contains (js.map (b[·]!))) then
        found := found.insert key b[i]!
  return ⟨x, rest, found⟩

/-- 每张表只投到最先被消去的列。消元最多留下二元表；
逆序恢复各列，最后从原表读回真正的证明项。 -/
private def pick_narrow (ts : Array Table) (order : Array MVarId) : Option (Array Row) := do
  let mut rank : Std.HashMap MVarId Nat := {}
  for x in order, i in [:order.size] do rank := rank.insert x i
  let bucket := fun (xs : Array MVarId) =>
    xs.foldl (fun i x => min i rank[x]!) order.size
  let mut jobs : Array (List Factor) := Array.replicate order.size []
  for t in ts do
    if t.cols.isEmpty then continue
    let i := bucket t.cols
    let rows := t.rows.foldl (fun (s : Std.HashSet _) a => s.insert a.vals) {}
    jobs := jobs.set! i (⟨t.cols, rows⟩ :: jobs[i]!)
  let mut steps := #[]
  for x in order, i in [:order.size] do
    let s := eliminate x jobs[i]!
    guard (!s.witness.isEmpty)
    steps := steps.push s
    if !s.rest.isEmpty then
      let j := bucket s.rest
      let f : Factor := ⟨s.rest, .ofList s.witness.keys⟩
      jobs := jobs.set! j (f :: jobs[j]!)
  let mut values : Std.HashMap MVarId Expr := {}
  for s in steps.reverse do
    let v ← s.witness[s.rest.map (values[·]!)]?
    values := values.insert s.x v
  ts.mapM fun t => t.rows.find? fun r => r.vals == t.cols.map (values[·]!)

private structure Gap where
  proof : Expr
  needs : Array Need
  state : Meta.SavedState
  conflict : Bool

private structure Run where
  steps : Nat := 0
  deep : Bool := false
  cycle : Bool := false
  leaves : Nat := 0
  best : Option Gap := none

private abbrev Search := StateRefT Run MetaM

private def tick (p : Pool) : Search Bool := do
  if (← get).steps >= p.limit then return false
  modify fun s => { s with steps := s.steps + 1 }
  return true

/-! ## 稠密约束的支持传播

仅在连接树和低宽度消元均不适用时进入这里。对每个「列、值」记录
它出现在哪些行中。某张相关表失去该值的最后一行，其他表的同值行也必须删除。 -/
private abbrev Cell := MVarId × Expr

private structure Reduced where
  tables : Array Table
  split : Option (MVarId × Array Expr)
  deriving Inhabited

private def Table.project (t : Table) (rows : Array Row) (keep : Array Nat) : Table :=
  if keep.size == t.cols.size then { t with rows }
  else { t with
    cols := keep.map (t.cols[·]!)
    rows := rows.map fun r => { r with vals := r.project keep } }

/-- 每个值最多入队一次，每行最多删除一次。只在仍有多个取值时保留该列。
分支先取候选最少的列，同数时取关联前提最多的列。 -/
private def prune (ts : Array Table) : Option Reduced := Id.run do
  let mut degree : Std.HashMap MVarId Nat := {}
  let mut index : Std.HashMap Cell (List (Nat × Nat)) := {}
  let mut count : Std.HashMap (Nat × Cell) Nat := {}
  let mut support : Std.HashMap Cell Nat := {}
  let mut cells := #[]
  for t in ts, i in [:ts.size] do
    for x in t.cols do degree := degree.insert x (degree[x]?.getD 0 + 1)
    for r in t.rows, j in [:t.rows.size] do
      for x in t.cols, v in r.vals do
        let c := (x, v)
        let k := count[(i,c)]?.getD 0
        if k == 0 then
          if !support.contains c then cells := cells.push c
          support := support.insert c (support[c]?.getD 0 + 1)
        count := count.insert (i,c) (k+1)
        index := index.insert c ((i,j) :: index[c]?.getD [])
  let mut queue := []
  let mut lost : Std.HashSet Cell := {}
  for c in cells do
    if support[c]! < degree[c.1]! then
      queue := c :: queue
      lost := lost.insert c
  let mut dead : Std.HashSet (Nat × Nat) := {}
  while let c :: rest := queue do
    queue := rest
    for (i,j) in index[c]! do
      if dead.contains (i,j) then continue
      dead := dead.insert (i,j)
      let t := ts[i]!
      for x in t.cols, v in t.rows[j]!.vals do
        let y := (x,v)
        if lost.contains y then continue
        let k := count[(i,y)]! - 1
        count := count.insert (i,y) k
        if k == 0 then
          queue := y :: queue
          lost := lost.insert y
  let mut domains : Std.HashMap MVarId (Array Expr) := {}
  for c in cells do
    if lost.contains c then continue
    domains := domains.alter c.1 fun vs => some ((vs.getD #[]).push c.2)
  let mut best := none
  let mut tables := #[]
  for t in ts, i in [:ts.size] do
    let mut keep := #[]
    for x in t.cols, k in [:t.cols.size] do
      let some values := domains[x]? | return none
      if values.size < 2 then continue
      keep := keep.push k
      if let some (y, old) := best then
        if old.size < values.size || (old.size == values.size && degree[y]! ≥ degree[x]!) then
          continue
      best := some (x, values)
    let mut rows := #[]
    for r in t.rows, j in [:t.rows.size] do
      unless dead.contains (i,j) do rows := rows.push r
    if rows.isEmpty then return none
    tables := tables.push (t.project rows keep)
  return some ⟨tables, best⟩

private def Table.fix (t : Table) (x : MVarId) (v : Expr) : Table := Id.run do
  let some j := t.cols.idxOf? x | return t
  let keep := (Array.range t.cols.size).eraseIdx! j
  return t.project (t.rows.filter (·.vals[j]! == v)) keep

private inductive Selection where
  | unknown
  | impossible
  | witness (rs : Array Row)
  deriving Inhabited

private def Selection.ofRows : Option (Array Row) → Selection
  | some rs => .witness rs
  | none => .impossible

private def select_rows (ts : Array Table) : MetaM Selection := do
  if ts.any (·.rows.isEmpty) then return .impossible
  if let some plan := join_tree ts then
    trace[balance] "连接树，{ts.size} 个前提，{ts.foldl (fun k t => k+t.rows.size) 0} 行"
    return .ofRows (pick_rows (ts.map (·.rows)) plan)
  let some x := ts.findSome? (·.cols[0]?) | return .unknown
  if let some plan := join_tree ts (some x) then
    trace[balance] "固定一列后连接，{ts.size} 个前提"
    return .ofRows (pick_cut ts x plan)
  if let some order := narrow_order ts then
    trace[balance] "宽度二消元，{ts.size} 个前提，{order.size} 列"
    return .ofRows (pick_narrow ts order)
  -- 二元约束图若删除一个顶点就能成林，则原图宽度至多二，已由上一步覆盖。
  if ts.all (·.cols.size ≤ 2) then return .unknown
  if let some (y, plan) := cut_tree ts x then
    trace[balance] "固定一列后连接，{ts.size} 个前提"
    return .ofRows (pick_cut ts y plan)
  return .unknown

/-- 稠密情形先试一次逐列收缩，不创建回溯树。每列取所有相关表仍共同
支持的一个值。只要作过非唯一选择，失败就仅表示需要换路。 -/
private def contract (ts : Array Table) : Selection := Id.run do
  let mut occ : Std.HashMap MVarId (List (Nat × Nat)) := {}
  let mut vars := #[]
  for t in ts, i in [:ts.size] do
    for x in t.cols, j in [:t.cols.size] do
      if !occ.contains x then vars := vars.push x
      occ := occ.insert x ((i,j) :: occ[x]?.getD [])
  let mut rows := ts.map (·.rows)
  let mut forced := true
  for x in vars do
    let (i,j) :: rest := occ[x]! | return .unknown
    let mut vals := rows[i]!.map (·.vals[j]!)
    for (k,l) in rest do
      let keys := rows[k]!.foldl (fun (s : Std.HashSet Expr) r => s.insert r.vals[l]!) {}
      vals := vals.filter keys.contains
      if vals.isEmpty then return if forced then .impossible else .unknown
    let some v := vals[0]? | return .unknown
    if forced && vals.any (· != v) then forced := false
    for (k,l) in occ[x]! do
      rows := rows.set! k (rows[k]!.filter (·.vals[l]! == v))
  return .witness (rows.map (·[0]!))

/-- 在所有剩余关系中同时交换两个值，若每一行仍在原表中，
交换就是解集上的对合。一侧已判空时可以严格排除另一侧。 -/
private def swappable (ts : Array Table) (a b : Expr) : Bool := Id.run do
  let swap := fun x => if x == a then b else if x == b then a else x
  for t in ts do
    let set := t.rows.foldl (fun (s : Std.HashSet _) r => s.insert r.vals) {}
    for r in t.rows do
      if !set.contains (r.vals.map swap) then return false
  return true

/-- 只对剩余的自由数据列分支。每个分支重新传播支持，一旦可消元就不再枚举。 -/
private partial def split_columns (p : Pool) (ts : Array Table) : Search Selection := do
  let some s := prune ts | return .impossible
  match ← select_rows s.tables with
  | .unknown =>
    let some (x, vs) := s.split | return .unknown
    let mut failed := none
    for v in vs do
      if let some u := failed then
        if swappable s.tables u v then continue
      unless ← tick p do return .unknown
      match ← split_columns p (s.tables.map (·.fix x v)) with
      | .impossible => failed := some v
      | answer => return answer
    return .impossible
  | answer => return answer

private inductive Joined where
  | skip
  | conflict
  | picked (ids : Std.HashSet MVarId)

private def replay_rows (ts : Array Table) (rs : Array Row) : MetaM Joined := do
  let saved ← Meta.saveState
  for t in ts, r in rs do
    let target ← instantiateMVars (← t.id.getType)
    unless ← same target (← inferType r.proof) do
      saved.restore
      return .skip
    unless ← commit t.id r.proof do
      saved.restore
      return .skip
  return .picked (ts.foldl (fun ids t => ids.insert t.id) {})

/-- 连接表只负责选证据。将所选行重新交给统一器，检查所有依赖与宇宙层。 -/
private def try_join (p : Pool) (ns : Array Need) : Search Joined := do
  if !(ns.any fun n => n.prop && n.t.hasExprMVar && n.facts.size > 1 && n.rules.isEmpty) then
    return .skip
  let ts ← tables_of ns
  if ts.size < 2 || ts.all (·.rows.size < 2) then return .skip
  let result ← select_rows ts
  let result ← match result with
    | .unknown => do
      match contract ts with
      | .unknown =>
        unless ← rigid p ts do return .skip
        trace[balance] "传播列值支持，{ts.size} 个前提"
        split_columns p ts
      | a => pure a
    | a => pure a
  let .witness rs := result |
    match result with
    | .impossible =>
      -- 表无完整交集时，精化模式继续从已有证据锁定能填的列。
      if p.keep then return .skip
      return if ← rigid p ts then .conflict else .skip
    | _ => return .skip
  replay_rows ts rs

/-- 同一个首符号不代表同一种数据。比如两个不同长度的向量，只有一个可以填入。
若仍有两个合型的值，则保留参数让其他前提或用户决定。 -/
private def data_candidates (p : Pool) (n : Need) : Search (Array Fact) := do
  if !n.rules.isEmpty then return #[]
  if n.facts.size < 2 then return n.facts
  let mut choice := #[]
  for f in n.facts do
    if n.t != f.t then
      unless ← tick p do return #[]
      unless ← liftMetaM <| withoutModifyingState (same n.t f.t) do continue
    if !choice.isEmpty then return #[]
    choice := choice.push f
  return choice

private def record_gap (proof : Expr) (ns : Array Need) (conflict := false) : Search Unit := do
  modify fun s => { s with leaves := s.leaves + 1 }
  if let some old := (← get).best then
    if old.needs.size ≤ ns.size then return
  let g : Gap := ⟨proof, ns, ← Meta.saveState, conflict⟩
  modify fun s => { s with best := some g }

/-- 只在不能直接传入整个全称证明时，打开一层参数上下文。
局部配平必须完整闭合，不能把新上下文里的未解变量带回外层。 -/
private def under_binders (p : Pool) (t : Expr) (path : List (Expr × Expr))
    (go : Pool → Expr → Slot → Search Bool) : Search (Option Expr) := do
  if t.hasExprMVar || path.length >= p.depth then return none
  let t ← if t.isAppOf ``Not then whnf t else pure t
  unless t.isForall do return none
  let saved ← Meta.saveState
  let old ← get
  let result ← forallTelescope t fun xs b => do
    let mut q := p
    for x in xs do q := q.add (← getEnv) (← inferType x) x
    -- 新引入的命题也可以作为整条蕴含链的起点。
    if b.isFVar then
      let (answer, _) ← propagate { q with keep := true } b
      if let some e := answer then
        return some (← mkLambdaFVars xs e (etaReduce := true))
    let v ← mkFreshExprMVar b
    let s : Slot := ⟨v.mvarId!, false, v, (v,t) :: path⟩
    if ← go q v s then
      let e ← instantiateMVars v
      unless e.hasExprMVar do
        return some (← mkLambdaFVars xs e (etaReduce := true))
    return none
  modify fun r => { r with best := old.best, leaves := old.leaves }
  if result.isNone then saved.restore
  return result

/-- 共用一张待解参数表。引理加入的前提与原来的前提交错推进，
一个参数上的选择只有在其余前提同时成立时才提交。 -/
private partial def solve (p : Pool) (proof : Expr) (todo : Array Slot) (known : Known)
    (gaps : Array Need := #[]) (checks : List Pending := []) : Search Bool := do
  let ns ← scan p todo known
  let some pendingChecks ← resume checks | return false
  if pendingChecks.length < checks.length then
    return ← solve p proof todo known gaps pendingChecks
  if ns.isEmpty && !pendingChecks.isEmpty then return false
  if ns.isEmpty && gaps.isEmpty then return true
  let snap ← Meta.saveState
  match ← try_join p ns with
  | .conflict =>
    if pendingChecks.isEmpty then record_gap proof (gaps ++ ns) true
    return false
  | .picked ids =>
    let rest := ns.filter fun n => !ids.contains n.s.id
    let independent ← rest.allM fun n => if n.t.hasExprMVar then n.s.id.isAssigned else pure true
    if ← solve p proof (rest.map (·.s)) known gaps pendingChecks then return true
    -- 剩余前提若与这些列无关，改选表中其他行也无助于填补缺口。
    if pendingChecks.isEmpty && independent then return false
    snap.restore
  | .skip => pure ()
  let mut blocked := gaps
  let mut pending := ns
  for n in ns.qsort Need.lt do
    if (← get).steps >= p.limit then break
    let s := n.s
    let t := n.t
    if (head_key t).isNone then continue
    let rest := (pending.filter (·.s.id != s.id)).map (·.s)
    let saved ← Meta.saveState
    let mut matched := false
    if n.prop || n.rules.isEmpty then
      for alt in [false, true] do
        if alt && (!n.prop || t.hasExprMVar || !n.rules.isEmpty) then break
        let fs ← if alt then alternatives p t
          else if n.prop then pure n.facts else data_candidates p n
        for f in fs do
          unless ← tick p do break
          if ← same t f.t then
            s.id.assign f.e
            -- 两个封装经统一核实后，本分支可以直接按新接口复用同一份证据。
            let u ← instantiateMVars t
            let reuse := n.prop && u != f.t && !u.hasMVar && !known.contains u
            let env ← getEnv
            let q := if reuse then p.add env u f.e else p
            let next := if reuse then known.insert u f.e else known
            if ← solve q proof rest next blocked pendingChecks then return true
            matched := true
          saved.restore
          if matched && !t.hasExprMVar then return false
    if n.prop && (← s.path.anyM fun a => return (← instantiateMVars a.2) == t) then
      modify fun r => { r with cycle := true }
      return false
    if !n.rules.isEmpty then
      if s.path.length >= p.depth then
        modify fun r => { r with deep := true }
      else
        for r in n.rules do
          if s.path.any (·.1 == r.e) then
            unless ← p.supports_repeat r t do continue
            -- 重新展开不能抹掉当前较浅的解。等量缺口优先保留调用者的原参数。
            if p.keep && pendingChecks.isEmpty && !t.hasExprMVar then
              record_gap proof (blocked ++ pending)
          for k in r.cuts t do
            unless ← tick p do break
            if let some a ← r.apply? p k t s.path s.id then
              let known := if n.prop && !t.hasExprMVar && a.later.isNone then
                known.insert t a.val else known
              let cs := a.later.toList ++ pendingChecks
              let before := (← get).leaves
              if ← solve p proof (rest ++ a.args) known blocked cs then return true
              if (← get).leaves > before then matched := true
            saved.restore
    if n.prop && (t.isForall || t.isAppOf ``Not) then
      let v? ← under_binders p t s.path fun q v a => solve q v #[a] q.known
      if let some v := v? then
        if ← commit s.id v then
          if ← solve p proof rest known blocked pendingChecks then return true
          matched := true
        saved.restore
    if matched then return false
    if n.prop && !p.keep && n.facts.isEmpty && n.rules.isEmpty && !t.isForall &&
        !p.byHead.contains (head_key t.getForallBody) && !p.byHead.contains none then
      if pendingChecks.isEmpty then record_gap proof #[n]
      return false
    if !t.hasExprMVar then
      blocked := blocked.push n
      pending := pending.filter (·.s.id != s.id)
  if pendingChecks.isEmpty then record_gap proof (blocked ++ pending)
  return false

private def assemble (p : Pool) (target : Expr) : Search (Option Expr) := do
  if p.roots.isEmpty then return if ← isProp target then p.known[target]? else none
  for r in p.roots do
    if r.us.isEmpty && r.t == target then return some r.e
  let (answer, p) ← propagate p target
  if answer.isSome then return answer
  let head := head_key target.getForallBody
  let (direct, other) := p.roots.partition fun r => r.key == head
  for r in direct ++ other do
    for n in r.cuts target do
      unless ← tick p do return none
      let saved ← Meta.saveState
      if let some a ← r.apply? p n target [] then
        if ← solve p a.val a.args p.known #[] a.later.toList then
          return some (← instantiateMVars a.val)
      saved.restore
  under_binders p target [] fun q v a => solve q v #[a] q.known

private def explain (p : Pool) (r : Run) : MetaM MessageData := do
  let mut msg : MessageData := "balance 未能配平给定的定理"
  if r.steps >= p.limit then
    msg := msg ++ m!"，达到候选上限 balance.maxSteps = {p.limit}"
  if r.deep then
    msg := msg ++ m!"，达到嵌套上限 balance.maxDepth = {p.depth}"
  let some g := r.best |
    if r.cycle then return msg ++ m!"，出现循环依赖"
    else if r.steps >= p.limit || r.deep then return msg ++ m!"，尚不能判断证据是否齐全"
    else return msg ++ m!"，没有匹配目标的结论"
  if g.conflict then
    return msg ++ m!"，局部证据对共享参数没有一致取值"
  for n in g.needs do
    let raw := (← n.s.id.getDecl).userName
    let name := if raw.hasMacroScopes || raw.isAnonymous then "前提" else raw.toString
    let why := if !n.prop && n.t.isForall && n.t.getForallBody.isProp then "需明确关系参数"
      else if !n.prop && n.facts.size > 1 then "数据有歧义" else "缺少"
    msg := msg ++ m!"\n  {n.s.parent} {why} {name} : {← instantiateMVars n.t}"
  return msg

/-- 内核项可以直接共享子表达式。打印成文本前，额外把多次使用的子证明
按依赖次序命名，避免多层复用在建议中展开成指数大小的树。 -/
private structure Uses where
  seen : Std.HashSet Expr := {}
  shared : Std.HashSet Expr := {}
  order : Array Expr := #[]

private partial def Uses.visit (e : Expr) : StateM Uses Unit := do
  if !e.isApp then return
  if (← get).seen.contains e then
    modify fun a => { a with shared := a.shared.insert e }
    return
  modify fun a => { a with seen := a.seen.insert e }
  for x in e.getAppArgs do Uses.visit x
  modify fun a => { a with order := a.order.push e }

private partial def readable (e : Expr) : MetaM Expr := do
  if e.isLambda then
    return ← lambdaTelescope e fun xs b => do mkLambdaFVars xs (← readable b)
  let (_, u) := (Uses.visit e).run {}
  if u.shared.isEmpty then return e
  let mut ctx ← getLCtx
  let mut vars := #[]
  let mut sub : Std.HashMap Expr Expr := {}
  for v in u.order do
    if !u.shared.contains v then continue
    unless ← isProof v do continue
    let id ← mkFreshFVarId
    let t := (← inferType v).replace fun x => sub[x]?
    let val := v.replace fun x => sub[x]?
    let name := (`h).appendIndexAfter (vars.size+1)
    ctx := ctx.mkLetDecl id name t val (nondep := true)
    vars := vars.push (mkFVar id)
    sub := sub.insert v (mkFVar id)
  return ctx.mkLambda vars (e.replace fun x => sub[x]?)

/-- 复用局部的环境、赋值和见证。精确折回后，只对最外层的构造子实参
额外尝试 η 等价的局部定义，不遍历定义正文，也不修改未解参数。 -/
private def fold_lets (p : Pool) (e : Expr) : MetaM Expr := do
  if p.lets.isEmpty then return e
  -- 大多数证明一次精确替换即可。嵌套别名则由子项向外折回。
  let first := e.replace fun x => p.lets[x]?
  let e ← if first == e || p.lets.size == 1 then pure first else
    Core.transform first (post := fun x => return .done (p.lets[x]?.getD x))
  if !e.isApp then return e
  let mut args := e.getAppArgs
  let mut changed := false
  for x in args, j in [:args.size] do
    if !x.isApp || x.hasMVar then continue
    let .const c _ := x.getAppFn | continue
    let some (.ctorInfo _) := (← getEnv).find? c | continue
    for (v, y) in p.lets do
      if v.isAppOf c && !v.hasMVar then
        if ← withNewMCtxDepth <| withReducible <| isDefEq x v then
          args := args.set! j y
          changed := true
          break
  return if changed then mkAppN e.getAppFn args else e

/-- 只为显示建议省去可推回的计算项。先试单个命名证据，再试位置参数；
每种短写都必须在原始目标上由 `exact` 重新精化成功。 -/
private def suggest_short (saved : Tactic.SavedState) (e : Expr) : TacticM Bool := do
  let .const c _ := e.getAppFn | return false
  if !e.isApp then return false
  let id := mkIdent (← unresolveNameGlobalAvoidingLocals c)
  let mut ty ← inferType e.getAppFn
  let mut args : Array Term := #[]
  let mut named := #[]
  let mut omitted := false
  for x in e.getAppArgs do
    let .forallE n _ b bi := ty | return false
    ty := b
    if !bi.isExplicit then continue
    if let .fvar f := x then
      let a := mkIdent (← f.getUserName)
      named := named.push (n, a)
      args := args.push a
    else if x.isAppOf ``Eq.refl then
      -- 自反证明的两端可由应用恢复。仍须连同省略项在原目标上重放。
      args := args.push (mkIdent `rfl)
    else
      if ← isProof x then return false
      args := args.push (← `(_))
      omitted := true
  if args.isEmpty then return false
  if omitted && named.size == 1 then
    let (n, a) := named[0]!
    if !n.isAnonymous && !n.hasMacroScopes then
      let tac ← `(tactic| exact $id:ident ($(mkIdent n):ident := $a:ident))
      if ← TryThis.isValidTactic saved tac then
        TryThis.addSuggestion (← getRef) tac
        return true
  let tac ← `(tactic| exact $id:ident $args*)
  if ← TryThis.isValidTactic saved tac then
    TryThis.addSuggestion (← getRef) tac
    return true
  return false

private inductive Mode where
  | close | refine | suggest
  deriving BEq

private def run_balance (mode : Mode) (ts : Array Term) (fallback := true) : TacticM Unit := withMainContext do
  let saved ← Tactic.saveState
  try
    let goal ← getMainGoal
    let target := surface (← instantiateMVars (← goal.getType))
    let roots ← ts.mapM read_rule
    let mut rules := roots
    let mut bound := false
    for a in roots, i in [:roots.size] do
      if a.key.isSome then continue
      let b ← a.local_relations
      if b.key.isSome then
        rules := rules.set! i b
        bound := true
    let p ← read_pool rules (mode == .refine)
    let (answer, r) ← (assemble p target).run {}
    let retry := answer.isNone && r.steps < p.limit &&
      (bound || !(p.roots.size == 1 && r.best.any (·.conflict)))
    let (answer, r) ← if retry then do
        let q ← if bound then read_pool roots p.keep else pure p
        let q ← expose_arrows q
        let env ← getEnv
        let newArgs := r.best.any fun g => g.needs.any fun n =>
          let k := n.t.toHeadIndex
          let h := outer env n.t k
          n.prop && ((n.facts.isEmpty && !(q.aligned n.t).isEmpty) ||
            (k != h && q.byHead.contains (some h)))
        if !bound && q.roots.size == p.roots.size && !newArgs then pure (answer, r)
        else (assemble q target).run r
      else pure (answer, r)
    let proof ← match answer, r.best with
      | some proof, _ => pure proof
      | none, gap => do
        if mode == .refine then
          if let some g := gap then
            g.state.restore
            pure (← instantiateMVars g.proof)
          else throwError (← explain p r)
        else if !fallback then
          if let some g := gap then g.state.restore
          throwError (← explain p r)
        else
          -- 仅在配平失败时回退到追图引擎，成功路径无额外开销。
          let err ← do
            if let some g := gap then g.state.restore
            explain p r
          saved.restore
          let fallback ← try
              let facts ← withNewMCtxDepth do
                roots.filterMapM fun a =>
                  if a.us.isEmpty then pure (some ⟨a.t, a.e, none⟩) else pure none
              let (pr, _) ← withNewMCtxDepth <| Chase.proveGoal target facts
              if pr.hasExprMVar || pr.hasSorry then failure
              pure (Except.ok pr)
            catch ex =>
              if ex.isRuntime || ex.isInterrupt then throw ex
              pure (Except.error ex.toMessageData)
          match fallback with
          | .ok pr => pure pr
          | .error diag => throwError "{err}\n追图回退：{diag}"
    trace[balance] "尝试 {r.steps} 次，遇到 {r.leaves} 个部分配平分支"
    let proof ← fold_lets p proof
    let ids ← filterOldMVars (← getMVarsNoDelayed proof) p.first
    if mode != .refine && !ids.isEmpty then
      throwError "balance 仍有未确定的参数：{ids.map mkMVar}"
    if mode == .suggest then
      unless ← suggest_short saved proof do
        let v ← readable proof
        try TryThis.addExactSuggestion (← getRef) v (checkState? := some saved)
        catch _ =>
          withOptions (pp.explicit.set · true) do
            TryThis.addExactSuggestion (← getRef) v
              (checkState? := some saved) (tacticErrorAsInfo := true)
    unless ← goal.checkedAssign proof do throwError "balance 生成的项依赖当前目标"
    replaceMainGoal (← sortMVarIdArrayByIndex ids).toList
  catch ex =>
    saved.restore
    throw ex

/-- 用局部证据与显式引理配平目标的全部参数。 -/
elab &"balance" "[" ts:term,* "]" : tactic => run_balance .close ts.getElems

/-- 在配平后把仍需提供的前提交还为子目标。 -/
elab &"refine_balance" "[" ts:term,* "]" : tactic => run_balance .refine ts.getElems

/-- 显示全配平后的直接证明项。 -/
elab &"balance?" "[" ts:term,* "]" : tactic => run_balance .suggest ts.getElems

/-- 供 `balance via` 内部探测使用，不触发追图回退。 -/
elab &"balance_probe" "[" ts:term,* "]" : tactic => run_balance .close ts.getElems false

end YesMetaZFC.Tactic.Balance

/-! # 用原库的配平和打包语法处理已选中的表达式 -/
namespace YesMetaZFC.Tactic.Flow
open Lean Meta Elab Tactic

private def builders : Builders where
  balance args := do return (← `(tactic| balance_probe [$args,*])).raw
  pack args := `(pack⟨$args,*⟩)

def derive := searchWith builders

def tryGoal (p : Pool) (ts : Array Term) (g : MVarId) : TacticM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless ← isProp t do return false
  let (ans,r) ← derive p ts t
  trace[balance.flow] "输入 {p.size}，前向 {r.fired}，候选 {r.visits}，连接 {r.joined}，派生 {r.emitted}，消去 {r.opened}，配平 {r.native}"
  let some e := ans | return false
  unless ← g.checkedAssign e do throwError "证据含有当前目标"
  return true

def close (ts via : Array Term) : TacticM Unit := withMainContext do
  let p ← index via
  unless ← tryGoal p ts (← getMainGoal) do
    -- 仅在局部配平失败时回退到追图引擎，成功路径无额外开销。
    let g ← getMainGoal
    let target ← instantiateMVars (← g.getType)
    let saved ← Tactic.saveState
    let fallback ← try
        unless ← isProp target do failure
        let (pr, _) ← withNewMCtxDepth do
          let mut facts := #[]
          for t in ts ++ via do
            try facts := facts.push (← Transfer.readFact t)
            catch _ => pure ()
          Chase.proveGoal target facts
        if pr.hasExprMVar || pr.hasSorry then failure
        unless ← g.checkedAssign pr do failure
        pure (Except.ok ())
      catch ex =>
        saved.restore
        if ex.isRuntime || ex.isInterrupt then throw ex
        pure (Except.error ex.toMessageData)
    match fallback with
    | .ok () => pure ()
    | .error diag =>
      throwError "给出的读法与局部证据尚不足以配平目标。可用 trace.balance.flow 查看访问量\n追图回退：{diag}"
  replaceMainGoal []

elab &"balance" &"via" "[" vs:term,* "]" : tactic =>
  close #[] vs.getElems

elab &"balance" "[" ts:term,* "]" &"via" "[" vs:term,* "]" : tactic =>
  close ts.getElems vs.getElems

end YesMetaZFC.Tactic.Flow
