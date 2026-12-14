import YesMetaZFC.Tactic.Witness

/-!
# 模型内的映射

包含、常值、复合与逆图共用有序对解释和局部证据索引。复合按纸面顺序写成 g ∘ f，
证据按作用顺序提供。只给两个名字的复合要求单射，第三个名字用来取得普通函数的逐点刻画。
-/

namespace YesMetaZFC.SetTheory.Witness
open Lean Elab Meta Tactic

declare_syntax_cat witnessMap
syntax term:max " ↪ " term:max : witnessMap
syntax term:max " ↦ " term:max (" ∈ " term:max)? : witnessMap
syntax term:max " ∘ " term:max : witnessMap
syntax "invₛ" "(" term ")" : witnessMap

/-- 从原图证据中挑选要求的性质。双射可以按需投影为单射、函数。 -/
private inductive Kind where
  | function | injection | bijection

private def Kind.evidence (k : Kind) (d : Fact) : Option Expr :=
  match k with
  | .function => d.function?
  | .injection =>
    if d.type.isAppOf ``SetTheory.Structure.IsSetBijectionFromTo then some (mkProj ``And 0 d.val)
    else if d.type.isAppOf ``SetTheory.Structure.IsSetInjectionFromTo then some d.val
    else none
  | .bijection => if d.type.isAppOf ``SetTheory.Structure.IsSetBijectionFromTo then some d.val else none

private structure MapFact where
  code : Coding
  (src dst proof : Expr)

/-- 只接受同模型、同图和同编码的证据。不同陪域都匹配时交由作者消歧。 -/
private def Ctx.mapFact (c : Ctx) (k : Kind) (ref : Term) (F : Expr)
    (arg : Option Term) (src : Option Expr := none) : TacticM MapFact := do
  let rows ← match arg with
    | some e => do
      let p ← c.i.read e
      pure #[Fact.mk p (← expose (← instantiateMVars (← inferType p)))]
    | none => pure c.i.anchors
  let mut found : Option MapFact := none
  for d in rows do
    let some h := k.evidence d | continue
    let a := d.type.getAppArgs
    unless (← c.i.agree a[3]! F) && (← c.i.agree a[0]! c.b.m) do continue
    if let some C := c.hint then
      unless ← c.i.agree C.interp a[2]! do continue
    if let some X := src then
      unless ← c.i.agree X a[4]! do continue
    if let some prev := found then
      unless (← c.i.agree prev.src a[4]!) && (← c.i.agree prev.dst a[5]!) &&
          (← c.i.agree prev.code.interp a[2]!) do
        throwErrorAt ref "映射 {F} 的证据不唯一，请用 via 指定"
    else
      found := some ⟨⟨a[1]!,a[2]!⟩,a[4]!,a[5]!,h⟩
  let some answer := found | throwErrorAt ref "缺少映射 {F} 在指定模型、编码和定义域下的相应证据"
  return answer

private def Ctx.subsetProof (c : Ctx) (Y : Expr) (arg : Option Term) : TacticM Expr := do
  let b := c.b
  let body := mkForall `_ .default (b.mem (mkBVar 0) b.src) (b.mem (mkBVar 1) Y)
  let goal := mkForall `x .default b.dom body
  if let some e := arg then return ← c.i.read e goal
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

private def mapCtx (x : Term) (hint theory : Option Term) : TacticM (Ctx × Expr) := do
  let c ← contextFor x hint
  let caps ← if theory.isSome then c.i.facts c.b.m theory else pure c.f
  let some z := caps.getZF c.b | throwErrorAt x "映射构造需要该模型的 ZF 证据"
  return (c,z)

private def makeMap (s : TSyntax `witnessMap) (edge : Bool) (hint : Option Term) (args : Array Term) :
    TacticM Expr := do
  let arity := match s with
    | `(witnessMap| $_:term ∘ $_:term) => 2
    | _ => 1
  let (theory,args) := if args.size == arity+1 then (args[0]?,args.extract 1 args.size) else (none,args)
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
  | `(witnessMap| $G:term ∘ $F:term) =>
    unless args.isEmpty || args.size == 2 do throwErrorAt s "用 via 依次指定内、外两个映射的证据"
    let (c,z) ← mapCtx F hint theory
    let g ← c.i.read G c.b.dom
    let kind := if edge then Kind.function else Kind.injection
    let p ← c.mapFact kind F c.b.src a
    let q ← ({c with hint := some p.code} : Ctx).mapFact kind G g args[1]? p.dst
    let name := if edge then ``ZF.exists_compositionFunction else ``ZF.exists_compositionInjection
    return c.b.app name #[z,p.code.conv,p.code.interp,c.b.src,g,p.src,p.dst,q.dst,p.proof,q.proof]
  | _ => throwUnsupportedSyntax

syntax "obtainₛ " rcasesPat ", " rcasesPat (", " rcasesPat)? " := " "⟪" witnessMap "⟫"
  (" using " term:max)? (&" via " term,+)? : tactic

elab_rules : tactic
| `(tactic| obtainₛ $f:rcasesPat, $h:rcasesPat $[, $r:rcasesPat]? := ⟪$s:witnessMap⟫
      $[using $I:term]? $[via $args:term,*]?) => withMainContext do
  let proof ← makeMap s r.isSome I (args.map (·.getElems) |>.getD #[])
  let p ← Term.exprToSyntax proof
  if let some k := r then
    evalTactic (← `(tactic| obtain_dep ⟨$f:rcasesPat, $h:rcasesPat, $k:rcasesPat⟩ := $p))
  else evalTactic (← `(tactic| obtain_dep ⟨$f:rcasesPat, $h:rcasesPat⟩ := $p))

end YesMetaZFC.SetTheory.Witness
