import YesMetaZFC.Tactic.Witness.Construction

/-! # 模型内映射和标准集合的共同构造依据 -/

namespace YesMetaZFC.SetTheory.Witness
open Lean Meta Elab Tactic

declare_syntax_cat witnessMap
syntax term:max " ↪ " term:max : witnessMap
syntax term:max " ↦ " term:max (" ∈ " term:max)? : witnessMap
syntax "invₛ" "(" term ")" : witnessMap

/-- 从原图证据中挑选要求的性质。双射可以按需投影为单射、函数。 -/
inductive MapKind where
  | function | injection | bijection
  deriving BEq, Hashable, Inhabited

def MapKind.evidence (k : MapKind) (d : Fact) : Option Expr :=
  match k with
  | .function => d.function?
  | .injection =>
    if d.type.isAppOf ``SetTheory.Structure.IsSetBijectionFromTo then some (mkProj ``And 0 d.val)
    else if d.type.isAppOf ``SetTheory.Structure.IsSetInjectionFromTo then some d.val
    else none
  | .bijection => if d.type.isAppOf ``SetTheory.Structure.IsSetBijectionFromTo then some d.val else none

structure MapFact where
  code : Coding
  (src dst proof : Expr)
  deriving Inhabited

/-- 同一图的两份证明只有在编码和两个端点都相合时才可以互换。 -/
def MapFact.matches (i : Index) (p q : MapFact) : MetaM Bool := do
  return (← i.agree p.code.interp q.code.interp) && (← i.agree p.src q.src) && (← i.agree p.dst q.dst)

def Ctx.readMap? (c : Ctx) (k : MapKind) (F : Expr) (d : Fact) (explicit := false) : MetaM (Option MapFact) := do
  let some h := k.evidence d | return none
  let a := d.type.getAppArgs
  let agree := if explicit then checkArgument else c.i.agree
  unless (← agree a[3]! F) && (← agree a[0]! c.b.m) do return none
  if let some C := c.hint then
    unless ← agree C.interp a[2]! do return none
  return some ⟨⟨a[1]!,a[2]!⟩,a[4]!,a[5]!,h⟩

def Ctx.mapFact (c : Ctx) (k : MapKind) (ref : Term) (F : Expr)
    (arg : Option Term) (src : Option Expr := none) : TacticM MapFact := do
  let rows ← match arg with
    | some e => do
      let p ← c.i.read e
      pure #[Fact.mk p (← expose (← instantiateMVars (← inferType p)))]
    | none => pure c.i.anchors
  let mut found : Option MapFact := none
  for d in rows do
    let some row ← c.readMap? k F d arg.isSome | continue
    if let some X := src then
      unless ← c.i.agree X row.src do continue
    if let some prev := found then
      unless ← prev.matches c.i row do throwErrorAt ref "映射 {F} 的证据不唯一，请用 via 指定"
    else found := some row
  let some answer := found | throwErrorAt ref "缺少映射 {F} 在指定模型、编码和定义域下的相应证据"
  return answer

def Ctx.subsetProof (c : Ctx) (Y : Expr) (arg : Option Term) : TacticM Expr := do
  let b := c.b
  let body := mkForall `_ .default (b.mem (mkBVar 0) b.src) (b.mem (mkBVar 1) Y)
  let goal := mkForall `x .default b.dom body
  if let some e := arg then return ← c.i.read e goal
  if ← c.i.agree b.src Y then
    return mkLambda `x .default b.dom (mkLambda `hx .default body.bindingDomain! (mkBVar 0))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := d.type
    unless t.isForall || t.isAppOf ``SetTheory.Structure.MemberSubset do continue
    if t.hasExprMVar then continue
    if ← withNewMCtxDepth <| isDefEq t goal then return d.toExpr
  throwError "请用 via 给出 {b.src} 包含于 {Y} 的证据"

private def Ctx.memberProof (c : Ctx) (y : Expr) (Y : Option Expr) (arg : Option Term) :
    TacticM (Expr × Expr) := do
  let rows ← match arg with
    | some e => do
      let h ← c.i.read e (Y.map (c.b.mem y))
      pure #[Fact.mk h (← expose (← instantiateMVars (← inferType h)))]
    | none => pure c.i.atomic
  let mut found : Option (Expr × Expr) := none
  for d in rows do
    unless d.type.isAppOfArity ``SetTheory.Structure.mem 3 do continue
    let a := d.type.getAppArgs
    unless (← c.i.agree a[0]! c.b.m) && (← c.i.agree a[1]! y) do continue
    if let some target := Y then
      unless ← c.i.agree target a[2]! do continue
    if let some (prev,_) := found then
      unless ← c.i.agree prev a[2]! do throwError "常值 {y} 的陪域不唯一，请用 ∈ 或 via 指定"
    else found := some (a[2]!,d.val)
  let some answer := found | throwError "缺少常值 {y} 属于陪域的证据"
  return answer

private def Ctx.mapCode (c : Ctx) (x : Term) : TacticM Coding := do
  if let some code := c.hint then return code
  c.i.pick c.b (← c.i.codings c.b) none x none none

def mapCtx (x : Term) (hint theory : Option Term) : TacticM (Ctx × Expr) := do
  let c ← contextFor x hint
  let caps ← if theory.isSome then c.i.facts c.b.m theory else pure c.f
  let some z := caps.getZF c.b | throwErrorAt x "映射构造需要该模型的 ZF 证据"
  return (c,z)

def makeMap (s : TSyntax `witnessMap) (edge : Bool) (hint : Option Term) (args : Array Term) :
    TacticM Expr := do
  let (theory,args) := if args.size == 2 then (args[0]?,args.extract 1 2) else (none,args)
  let a := args[0]?
  match s with
  | `(witnessMap| $X:term ↪ $Y:term) =>
    if edge || args.size > 1 then throwErrorAt s "包含单射需要两个名字，via 可指定包含证据"
    let (c,z) ← mapCtx X hint theory
    let I ← c.mapCode X
    let t ← c.i.read Y c.b.dom
    let h ← c.subsetProof t a
    return c.b.app ``ZF.exists_inclusionInjection #[z,I.conv,I.interp,c.b.src,t,h]
  | `(witnessMap| $X:term ↦ $v:term $[∈ $Y:term]?) =>
    unless edge && args.size <= 1 do throwErrorAt s "常值函数需要三个名字，via 可指定常值的成员证据"
    let (c,z) ← mapCtx X hint theory
    let I ← c.mapCode X
    let y ← c.i.read v c.b.dom
    let (t,h) ← c.memberProof y (← Y.mapM fun q => c.i.read q c.b.dom) a
    return c.b.app ``ZF.exists_constantFunction #[z,I.conv,I.interp,c.b.src,t,y,h]
  | `(witnessMap| invₛ($F:term)) =>
    if args.size > 1 then throwErrorAt s "逆图只需要一份双射证据"
    let (c,z) ← mapCtx F hint theory
    let f ← c.mapFact .bijection F c.b.src a
    let name := if edge then ``ZF.exists_inverseBijectionWithPairs else ``ZF.exists_inverseBijection
    return c.b.app name #[z,f.code.conv,f.code.interp,c.b.src,f.src,f.dst,f.proof]
  | _ => throwUnsupportedSyntax

/-- 定理只在命题中消去，给出的两个或三个模式决定保留哪些字段。 -/
def takeMap (f h : TSyntax `rcasesPat) (r : Option (TSyntax `rcasesPat)) (proof : Expr) :
    TacticM Unit := do
  let p ← Term.exprToSyntax proof
  if let some k := r then
    evalTactic (← `(tactic| obtain_dep ⟨$f:rcasesPat, $h:rcasesPat, $k:rcasesPat⟩ := $p))
  else evalTactic (← `(tactic| obtain_dep ⟨$f:rcasesPat, $h:rcasesPat⟩ := $p))

def takeStandard (D h : Ident) (proof : Expr) : TacticM Unit := do
  if D.getId == h.getId then throwErrorAt h "见证与证据需要不同名字"
  let p ← Term.exprToSyntax proof
  evalTactic (← `(tactic| obtain_dep ⟨$D:ident, $h:ident⟩ := $p))

def standardGraph (D h : Ident) (F : Term) (part interp via? : Option Term) :
    TacticM Unit := withMainContext do
  let c ← contextFor F interp
  let b := c.b
  let some z := (← c.i.facts b.m via?).getZF b | throwErrorAt F "需要该模型的 ZF 证据"
  let I ← match c.hint with
    | some I => pure I
    | none => c.i.pick b (← c.i.codings b) none F none (if part.isSome then some b.src else none)
  let proof ← match part with
    | some s => do
      let a ← c.i.read s b.dom
      pure (b.app ``ZF.exists_restriction #[z,I.conv,I.interp,b.src,a])
    | none => pure (b.app ``ZF.exists_identityBijection #[z,I.conv,I.interp,b.src])
  takeStandard D h proof

def runSuccessor (D h : Ident) (X : Term) (e : Option Term) : TacticM Unit := withMainContext do
  let c ← contextFor X none
  let some k := (← c.i.facts c.b.m e).getKP c.b | throwErrorAt X "需要该模型的 KP 证据"
  takeStandard D h (c.b.app ``KP.exists_successor #[k,c.b.src])

/-- 自然数存在定理的证明本身使用基础构造器，故在调用时核实上层定理已经导入。 -/
def runOmega (D h : Ident) (M : Term) (e : Option Term) : TacticM Unit := withMainContext do
  let thm := `YesMetaZFC.SetTheory.ZF.exists_omega
  unless (← getEnv).contains thm do
    throwErrorAt M "构造模型内的 ω 需要先导入 YesMetaZFC.Tactic.Witness.Standard"
  let i ← indexCtx (← getLCtx) (← getRef)
  let m ← i.read M
  let facts ← i.facts m e
  let z ← match facts.zf, facts.zfc with
    | some z, _ => pure z
    | _, some c => mkAppM ``ZFC.models_zf_l #[c]
    | _, _ => throwErrorAt M "需要该模型的 ZF 证据"
  takeStandard D h (← mkAppM thm #[z])

end YesMetaZFC.SetTheory.Witness
