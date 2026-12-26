import YesMetaZFCMathlib.Prove
import YesMetaZFC.Tactic.Flow.Index

/-! # 从目标和局部证据恢复模型及集合读法

先按目标固定可见的对象，再沿像集和函数图的条件恢复各端点。不同解之间只共享只读索引。
-/
namespace YesMetaZFC.Tactic.Shallow
open Lean Meta Elab Tactic SetTheory SetTheory.Shallow

initialize registerTraceClass `shallow

private def enrich (base : Flow.Pool) : MetaM Flow.Pool := do
  let mut p := base
  for fact in base.rows do
    if fact.type.isAppOf ``And then p := p.add fact.type fact.proof true
  for fact in p.rows do
    let t := fact.type
    if t.isAppOf ``Structure.Models then
      let e := mkProj ``And 0 fact.proof
      p := p.add (← inferType e) e
    if t.isAppOf ``Part_d then
      let e := mkProj ``And 0 fact.proof
      p := p.add (← inferType e) e
    if t.isAppOf ``Structure.IsSetBijectionFromTo then
      let top := mkProj ``And 0 fact.proof
      let onto := mkProj ``And 1 fact.proof
      p := p.add (← inferType top) top
      p := p.add (← inferType onto) onto
  for fact in p.rows do
    if fact.type.isAppOf ``Structure.IsSetInjectionFromTo then
      for i in [:2] do
        let e := mkProj ``And i fact.proof
        p := p.add (← inferType e) e
  -- 按图对象连接端点和边，只在同一模型和同一编码下补出直接投影。
  let mut functions : Std.HashMap Expr (List Flow.Fact) := {}
  for f in p.rows do
    if f.type.isAppOfArity ``Structure.IsSetFunctionFromTo 6 then
      functions := functions.alter f.type.getAppArgs[3]! fun xs => some (f :: xs.getD [])
    if f.type.isAppOf ``Pre_d then
      let e := mkProj ``And 0 f.proof
      p := p.add (← inferType e) e
  for f in p.rows do
    let edge := f.type.isAppOfArity ``Structure.PairMember 6
    unless edge || f.type.isAppOfArity ``Structure.IsRangeOf 5 do continue
    for fn in functions.getD f.type.appArg! [] do
      unless fn.type.getAppArgs.extract 0 3 == f.type.getAppArgs.extract 0 3 do continue
      let facts := if edge then
          #[``Structure.IsSetFunctionFromTo.input_mem_of_pairMember,
            ``Structure.IsSetFunctionFromTo.output_mem_of_pairMember]
        else #[``range_image_l]
      for lemmaName in facts do
        let e ← mkAppM lemmaName #[fn.proof,f.proof]
        p := p.add (p.key (← inferType e)) e
  return p

private def context (only : Option (Array Term)) : TacticM Flow.Pool := do
  let some hints := only | return ← enrich (← Flow.localIndex)
  let mut p : Flow.Pool := {}
  for h in hints do
    let v ← elabTerm h none
    let t ← instantiateMVars (← inferType v)
    unless ← isProp t do throwErrorAt h "需要具体证据"
    if v.hasExprMVar || v.hasSorry then throwErrorAt h "证据不能含有未解参数或占位符"
    p := p.add t v
  enrich p

private def objects (p : Plan) : MetaM Bindings := do
  let m ← mkFreshExprMVar (mkConst ``Structure [← mkFreshLevelMVar])
  let dom ← mkAppM ``Structure.Domain #[m]
  let mut xs : Row := {}
  for i in p.globals do
    let k := p.reference i
    xs := xs.insert i (← if k < i then pure xs[k]! else mkFreshExprMVar dom .natural (p.label i))
  let mut interp := none
  if p.usesPair then
    let c ← mkFreshExprMVar (mkConst ``Definitional.Project.OrderedPairConvention)
    let t ← mkAppM ``Definitional.Project.OrderedPairConvention.Interpretation #[c,m]
    interp := some (← mkFreshExprMVar t)
  return ⟨m,interp,xs⟩

private structure Query where
  ty : Expr
  hole : Expr
  deriving Inhabited

private inductive Bundle where
  | simple | injection (f : Nat) | bijection (f : Nat)

private structure Problem where
  plan : Plan
  context : Flow.Pool
  env : Bindings
  facts : Array (Array Expr)
  hypotheses : Array Expr
  pending : Array Query
  bundle : Bundle
  build : Bool

/-- 原生定理可能要求“单射且满射”这样的合取，局部证据通常分别出现在不同字段里。 -/
private partial def obligations (t : Expr) : MetaM (Expr × Array Query) := do
  if let some (a,b) := t.and? then
    let (l,ls) ← obligations a
    let (r,rs) ← obligations b
    return (← mkAppM ``And.intro #[l,r], ls ++ rs)
  let h ← mkFreshExprMVar t
  return (h,#[⟨t,h⟩])

private def newProblem (p : Plan) (ctx : Flow.Pool) (target : Expr) : MetaM Problem := do
  let b ← objects p
  let bundle : Bundle := match p.goal with
    | .inj f => if target.isAppOf ``Structure.IsSetInjectionFromTo then .injection f else .simple
    | .conj (.inj f) (.surj g) =>
      if f == g && target.isAppOf ``Structure.IsSetBijectionFromTo then .bijection f else .simple
    | _ => Bundle.simple
  let bundled (name : Name) (f : Nat) := do
    let some v := b.interp | throwError "缺少有序对解释"
    mkAppM name #[v,b.values[f]!,b.values[p.domain f]!,b.values[p.codomain f]!]
  let ty ← match bundle with
    | .simple => (p.statement p.goal).meaning b
    | .injection f => bundled ``Structure.IsSetInjectionFromTo f
    | .bijection f => bundled ``Structure.IsSetBijectionFromTo f
  let build := !(← isDefEq ty target)
  if build then
    unless !p.witnesses.isEmpty && (← isDefEq (← p.output.meaning b) target) do
      throwError "{p.source} 的模型结论与目标不匹配\n要求 {ty}\n实际 {target}"
  let mut qs := #[]
  let mut facts := #[]
  for i in [:p.nodes.size] do
    let mut fs := #[]
    let guards := if build && p.nodes[i]!.op != .input then #[] else p.conditions i
    for a in guards do
      let t ← a.meaning b
      let h ← mkFreshExprMVar t
      fs := fs.push h
      qs := qs.push (⟨t,h⟩ : Query)
    facts := facts.push fs
  let mut hs := #[]
  for a in p.assumptions, i in [:p.assumptions.size] do
    if build && (p.premises true).contains i then continue
    let t ← (p.statement a).meaning b
    let (h,needs) ← obligations t
    hs := hs.push h
    qs := qs ++ needs
  return ⟨p,ctx,b,facts,hs,qs,bundle,build⟩

/-- 优先用已经固定输出的运算条件，不先猜测未知的底集和函数。 -/
private def priority (t : Expr) : Nat := Id.run do
  let args := t.getAppArgs
  let mut fixed := 0
  let mut missing := 0
  for a in args do
    if a.hasExprMVar then missing := missing + 1 else fixed := fixed + 1
  if missing == 0 then return 1000
  if t.isAppOf ``Structure.MemberSubset || t.isAppOf ``Structure.mem then
    return if missing == 1 then 25 else 0
  return 10 + 10 * fixed - missing

private def chooseQuery (qs : Array Query) : MetaM Nat := do
  let mut best := 0
  let mut score := 0
  for q in qs, i in [:qs.size] do
    let w := priority (← instantiateMVars q.ty)
    if w > score then
      best := i
      score := w
  return best

private def candidates (p : Flow.Pool) (t : Expr) : List Flow.Fact := Id.run do
  let key := p.key t
  if let some h := p.known.find? key then return [⟨key,h,none⟩]
  let same := (p.facts.all.findD (Flow.head key) {}).rev
  let raw := if key.isAppOf ``Structure.MemberSubset then p.quantified.findD 2 []
             else if key.isAppOf ``Image_d || key.isAppOf ``Preimage_d || key.isAppOf ``Inter_d ||
                 key.isAppOf ``Diff_d || key.isAppOf ``Empty_d || key.isAppOf ``Structure.IsUnionOfTwo ||
                 key.isAppOf ``Structure.IsSingletonOf || key.isAppOf ``Structure.IsDisjoint then
               p.quantified.findD 1 []
             else if key.isAppOf ``Comp_d then p.quantified.findD 2 []
             else if key.isForall then p.quantified.findD key.getForallArity [] else []
  return same ++ raw

private structure Answer where
  bindings : Array Expr
  proof : Expr

private def Problem.indices (q : Problem) :=
  if q.build then q.plan.inputs else q.plan.globals

/-- 采用与闭句相同的构造脚本，输入对象、守卫及最初的前提来自当前证明。 -/
private def construct (q : Problem) (law : Expr) (vs : Array Expr) (facts : Array (Array Expr))
    (hs : Array Expr) : MetaM Expr := do
  let p := q.plan
  let name := mkIdent `srLaw
  let mut vars := [(name.getId,law)]
  for i in p.inputs, v in vs do
    vars := ((p.id i).getId,v) :: vars
    for x in p.guards i, h in facts[i]! do vars := (x.getId,h) :: vars
  for i in p.premises false, h in hs do vars := ((premiseName i).getId,h) :: vars
  let proof ← liftMacroM (p.modelProof (mkIdent p.source) name true)
  checkScript proof (← instantiateMVars (← p.output.meaning q.env)) vars

private def basisOf (s : Basis) : Expr := mkConst <| match s with
  | .ext => ``Basis.ext
  | .pair => ``Basis.pair
  | .kp => ``Basis.kp
  | .zf => ``Basis.zf
  | .zfc => ``Basis.zfc
  | .inaccOmega => ``Basis.inaccOmega

private def lower (a b : Basis) (h : Expr) : MetaM Expr := do
  if a == b then return h
  let le ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit a.level,mkNatLit b.level])
  mkAppM ``Basis.models_l #[basisOf a,basisOf b,le,h]

private def finish (q : Problem) : MetaM Answer := do
  let vs ← q.indices.mapM fun i => instantiateMVars q.env.values[i]!
  for x in vs do
    if x.hasExprMVar then throwError "未能唯一确定对象 {x}"
  let m ← instantiateMVars q.env.model
  let ext ← mkAppM ``Extensional #[m]
  let h := (candidates q.context ext).find? fun f => f.type == q.context.key ext
  let facts ← q.facts.mapM fun fs => fs.mapM instantiateMVars
  let mut law := none
  let mut k := none
  let mut z := none
  let mut zf := none
  for r in q.context.rows do
    if !r.type.isAppOf ``Structure.Models || r.type.appFn!.appArg! != q.context.key m then continue
    let t := r.type.appArg!
    if q.build && law.isNone then
      for base in [Basis.ext,.pair,.kp,.zf,.zfc,.inaccOmega] do
        if base.level < q.plan.strength.level then continue
        if ← isDefEq (← mkAppM ``Basis.theory_m #[basisOf base]) t then
          law := some (← lower q.plan.strength base r.proof)
          break
    if t.isConstOf ``KP then k := some r.proof
    if t.isConstOf ``ZF then
      zf := some r.proof
      k := some (← mkAppM ``ZF.modelsKP #[r.proof])
    if t.isConstOf ``ZFC && (← getEnv).contains `YesMetaZFC.SetTheory.ZFC.models_zf_l then
      z := some r.proof
      k := some (← mkAppM ``ZF.modelsKP #[← mkAppM `YesMetaZFC.SetTheory.ZFC.models_zf_l #[r.proof]])
  let hs ← q.hypotheses.mapM instantiateMVars
  let proof ← if q.build then do
      let some base := law | throwError "构造新见证需要 {m} 满足 {q.plan.strength.title} 或更强的背景"
      construct q base vs facts hs
    else do
      let b ← q.plan.interpret m vs facts (h.map (·.proof)) k z zf (← q.env.interp.mapM instantiateMVars)
      b.prove hs
  let proof ← match q.bundle with
    | .simple => pure proof
    | .injection f => mkAppM ``And.intro #[facts[f]![0]!,proof]
    | .bijection f => do
      let inj ← mkAppM ``And.intro #[facts[f]![0]!,mkProj ``And 0 proof]
      mkAppM ``And.intro #[inj,mkProj ``And 1 proof]
  let mut keys := vs.map q.context.key
  if let some i := q.env.interp then keys := keys.push (q.context.key (← instantiateMVars i))
  return ⟨keys,proof⟩

private structure Results where
  answers : Array Answer := #[]
  best : Option (Nat × MessageData) := none

private def Results.failed (r : Results) (n : Nat) (msg : MessageData) : Results :=
  if r.best.any (·.1 <= n) then r else {r with best := some (n,msg)}

private partial def solve (q : Problem) (pending : Array Query) (r : Results) : MetaM Results := do
  if pending.isEmpty then
    let a ← finish q
    for b in r.answers do
      if a.bindings == b.bindings then return r
      if ← withoutModifyingState ((a.bindings.zip b.bindings).allM fun (x,y) => isDefEq x y) then
        return r
    return {r with answers := r.answers.push a}
  let i ← chooseQuery pending
  let need := pending[i]!
  let t ← instantiateMVars need.ty
  let saved ← saveState
  if !t.hasExprMVar && t.isAppOfArity ``Structure.MemberSubset 3 then
    if ← isDefEq t.appArg! t.appFn!.appArg! then
      need.hole.mvarId!.assign (← mkAppM ``self_subset_l #[t.appArg!])
      return ← solve q (pending.eraseIdx! i) r
  let mut out := r
  let mut matched := false
  for f in candidates q.context t do
    saved.restore
    if ← isDefEq t f.type then
      matched := true
      need.hole.mvarId!.assign f.proof
      out ← solve q (pending.eraseIdx! i) out
      if out.answers.size > 1 || !t.hasExprMVar then break
  saved.restore
  if !matched then
    let msg ← addMessageContext m!"缺少模型证据 {t}"
    return out.failed pending.size msg
  return out

private def matchGoal (p : Plan) (target : Expr) (ctx : Flow.Pool) : TacticM Expr := do
  withNewMCtxDepth do
    let problem ← newProblem p ctx target
    let result ← solve problem problem.pending {}
    let some a := result.answers[0]? | do
      let msg := result.best.map Prod.snd |>.getD m!"缺少集合或函数图的读法"
      throwError "{p.source} 反射失败。{msg}"
    if let some b := result.answers[1]? then
      for x in a.bindings, y in b.bindings, i in [:a.bindings.size] do
        unless ← isDefEq x y do
          let slot := if i < problem.indices.size then p.label problem.indices[i]! else `I
          throwError "{p.source} 的参数 {slot} 有歧义，候选为 {x} 和 {y}。请用 only [...] 指定证据"
    for x in a.bindings, i in problem.indices do
      trace[shallow] "{p.source} 的 {p.label i} 取 {x}"
    return a.proof

def reflectGoal (p : Plan) (target : Expr) (hints : Option (Array Term)) : TacticM Expr := do
  let ctx ← context hints
  if !p.direct then return ← matchGoal p target ctx
  let saved ← saveState
  try matchGoal p target ctx
  catch ex =>
    if ex.isRuntime || ex.isInterrupt then throw ex
    saved.restore
    -- 纯集合定律也可能用于显式有界量词。仅在全域读法不合适时退回单点表示。
    try matchGoal {p with direct := false} target ctx
    catch bounded =>
      if bounded.isRuntime || bounded.isInterrupt then throw bounded
      throwError "{ex.toMessageData}\n尝试有界读法时，{bounded.toMessageData}"

/-- 仅指定定理名；若模型、编码或载体有多解，可显式圈定使用的局部证据。 -/
syntax "reflectₛ " (&"using ")? ident (&" only " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| reflectₛ $[using%$_]? $id:ident $[only [$hs:term,*]]?) => withMainContext do
    let p ← inspectTheorem (← realizeGlobalConstNoOverloadWithInfo id)
    let goal ← getMainGoal
    let t ← instantiateMVars (← goal.getType)
    let h ← reflectGoal p t (hs.map (·.getElems))
    unless ← goal.checkedAssign h do throwError "反射证明未能匹配当前目标 {t}"
    replaceMainGoal []

end YesMetaZFC.Tactic.Shallow
