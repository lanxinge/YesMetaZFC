import YesMetaZFC.Tactic.Witness.Function

/-! # 模型内的有限映射复合

按实际作用顺序读取各段。前向只保留可达的编码及端点，反向确定唯一相容的解释。
从最外两段开始构造，向内逐段扩展存在式。中间图不进入调用者作用域。
-/
namespace YesMetaZFC.SetTheory.Witness
open Definitional.Project
universe u

section
variable {M : Structure.{u}} {C : OrderedPairConvention} {I : C.Interpretation M}
    {A B D F : M.Domain}

/-- 中间值已由内层图保证属于中间集合，因此只在最外侧保留原定义域条件。 -/
private theorem prepend_function_l (Z : M.Models ZF) (f : Structure.IsSetFunctionFromTo I F A B)
    {R : M.Domain → M.Domain → Prop}
    (tail : ∃ G, Structure.IsSetFunctionFromTo I G B D ∧
      ∀ y z, Structure.PairMember I y z G ↔ M.mem y B ∧ R y z) :
    ∃ H, Structure.IsSetFunctionFromTo I H A D ∧
      ∀ x z, Structure.PairMember I x z H ↔
        M.mem x A ∧ ∃ y, Structure.PairMember I x y F ∧ R y z := by
  obtain_dep ⟨G, g, read⟩ := tail
  obtain_dep ⟨H, h, graph⟩ := ZF.exists_compositionFunction Z I f g
  refine ⟨H, h, fun x z => (graph x z).trans (and_congr Iff.rfl ?_)⟩
  constructor
  · rintro ⟨y, xy, yz⟩
    exact ⟨y, xy, ((read y z).mp yz).2⟩
  · rintro ⟨y, xy, yz⟩
    exact ⟨y, xy, (read y z).mpr ⟨f.output_mem_of_pairMember xy, yz⟩⟩

private theorem prepend_injection_l (Z : M.Models ZF) (f : Structure.IsSetInjectionFromTo I F A B)
    (tail : ∃ G, Structure.IsSetInjectionFromTo I G B D) :
    ∃ H, Structure.IsSetInjectionFromTo I H A D :=
  tail.elim fun _ g => ZF.exists_compositionInjection Z I f g

private theorem prepend_bijection_l (Z : M.Models ZF) (f : Structure.IsSetBijectionFromTo I F A B)
    (tail : ∃ G, Structure.IsSetBijectionFromTo I G B D) :
    ∃ H, Structure.IsSetBijectionFromTo I H A D :=
  tail.elim fun _ g => ZF.exists_compositionBijection Z I f g

private theorem restrict_injection_l {G S : M.Domain} (r : Structure.IsRestrictionOf I G F S)
    (f : Structure.IsSetInjectionFromTo I F A B) (sub : M.MemberSubset S A) :
    Structure.IsSetInjectionFromTo I G S B :=
  ⟨r.isSetFunctionFromTo f.1 sub, fun x y z hx hy =>
    f.2 x y z ((r.2 x z).mp hx).2 ((r.2 y z).mp hy).2⟩
end

open Lean Elab Meta Tactic

private def follows (i : Index) (p q : MapFact) : MetaM Bool := do
  return (← i.agree p.code.interp q.code.interp) && (← i.agree p.dst q.src)

/-- 在无歧义的常见情形只核对相邻端点。多个分支共享同一落点时合并其可达性。 -/
private def advance (i : Index) (prev rows : Array MapFact) : MetaM (Array MapFact) := do
  if prev.isEmpty then return rows
  if prev.size == 1 then return ← rows.filterM (follows i prev[0]!)
  let mut ends : Std.HashSet (Expr × Expr) := {}
  for p in prev do ends := ends.insert (i.root p.code.interp,i.root p.dst)
  rows.filterM fun q => do
    if ends.contains (i.root q.code.interp,i.root q.src) then return true
    -- 对透明记号保留定义相等检查，避免把投影和所属对象误分为不同端点。
    prev.anyM fun p => follows i p q

private abbrev ByGraph := Std.HashMap Expr (Array Fact)

/-- 仅在缺少直接证据时，沿已有的限制图读回函数性。限制的源必须确实包含于原定义域。
限制一般不再满射，所以不能借此给逆图合成双射证据。 -/
private def restrictions (c : Ctx) (k : MapKind) (rows : ByGraph) : TacticM ByGraph := do
  if k == .bijection then return rows
  let mut table := rows
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Structure.IsRestrictionOf 6 do continue
    let a := t.getAppArgs
    unless ← c.i.agree c.b.m a[0]! do continue
    let F := a[4]!
    let cut := {c with b := {c.b with src := a[5]!}}
    for source in table.getD (c.i.root F) #[] do
      let some row ← c.readMap? k F source | continue
      unless ← c.i.agree a[2]! row.code.interp do continue
      let some sub ← observing? (cut.subsetProof row.src none) | continue
      let name := if k == .function then ``Structure.IsRestrictionOf.isSetFunctionFromTo
        else ``restrict_injection_l
      let proof ← mkAppM name #[d.toExpr,row.proof,sub]
      let fact := Fact.mk proof (← inferType proof)
      table := table.alter (c.i.root a[3]!) fun fs => some ((fs.getD #[]).push fact)
  return table

private def resolve (c : Ctx) (k : MapKind) (xs : Array Term) (vs args : Array Expr) :
    TacticM (Array MapFact) := do
  let mut byGraph : ByGraph := {}
  if args.isEmpty then
    for d in c.i.anchors do
      if (k.evidence d).isNone then continue
      let f := c.i.root d.type.getAppArgs[3]!
      byGraph := byGraph.alter f fun a => some ((a.getD #[]).push d)
  let mut withRestrictions := false
  let mut layers := #[]
  let mut prev := #[]
  for j in [:vs.size] do
    let F := vs[j]!
    let candidates ← match args[j]? with
      | some h => do
        let t ← expose (← instantiateMVars (← inferType h))
        pure #[Fact.mk h t]
      | none => pure (byGraph.getD (c.i.root F) #[])
    let mut choices ← candidates.filterMapM (fun d => c.readMap? k F d (!args.isEmpty))
    if choices.isEmpty && args.isEmpty then
      if !withRestrictions then
        byGraph ← restrictions c k byGraph
        withRestrictions := true
      choices ← (byGraph.getD (c.i.root F) #[]).filterMapM (fun d => c.readMap? k F d)
      if choices.isEmpty then choices ← c.i.anchors.filterMapM (fun d => c.readMap? k F d)
    if choices.isEmpty then throwErrorAt xs[j]! "复合的第 {j+1} 段 {F} 缺少匹配的映射证据"
    prev ← advance c.i prev choices
    if prev.isEmpty then
      throwErrorAt xs[j]! "第 {j}、{j+1} 段无法复合，请检查前一段的陪域、后一段的定义域和有序对解释"
    layers := layers.push prev
  let mut path := #[]
  for i in [:vs.size] do
    let j := vs.size-1-i
    let mut selected : Option MapFact := none
    for row in layers[j]! do
      if let some q := path.back? then
        unless ← follows c.i row q do continue
      if let some p := selected then
        unless ← p.matches c.i row do
          throwErrorAt xs[j]! "第 {j+1} 段 {vs[j]!} 仍有不同解释或端点，请用 via 按作用顺序明确指定证据"
      else selected := some row
    let some chosen := selected | throwErrorAt xs[j]! "未找到相容的映射"
    path := path.push chosen
  return path.reverse

/-- 关系复合用偏应用保存后段。若在每一级 λ 内重新放入后段，自由变量
抽象时会在各层产生不同的绑定索引，无法共享同一个证明节点。 -/
private abbrev link_d {M : Structure.{u}} {C : OrderedPairConvention} (I : C.Interpretation M)
    (F : M.Domain) (R : M.Domain → M.Domain → Prop) (x z : M.Domain) : Prop :=
  ∃ y, Structure.PairMember I x y F ∧ R y z

private def prependRel (b : Base) (code : Coding) (F rest : Expr) : Expr :=
  b.app ``link_d #[code.conv,code.interp,F,rest]

/-- 参数次序与纸面记号相反。显式证据要么逐段给足，要么完全由上下文匹配。 -/
def composeProof (k : MapKind) (xs : Array Term) (hint : Option Term) (args : Array Term) :
    TacticM Expr := withMainContext do
  let n := xs.size
  if n < 2 then throwError "复合至少需要两段映射"
  let (theory,args) := if args.size == n+1 then (args[0]?,args.extract 1 args.size) else (none,args)
  unless args.isEmpty || args.size == n do
    throwError "该复合有 {n} 段，via 应按作用顺序给出 {n} 份证据，可在最前面另给模型依据"
  let (c,z) ← mapCtx xs[0]! hint theory
  let mut vs := #[c.b.src]
  for j in [1:n] do vs := vs.push (← c.i.read xs[j]! c.b.dom)
  let hs ← args.mapM fun h => c.i.read h
  let path ← resolve c k xs vs hs
  let f := path[n-2]!
  let g := path[n-1]!
  let name := match k with
    | .function => ``ZF.exists_compositionFunction
    | .injection => ``ZF.exists_compositionInjection
    | .bijection => ``ZF.exists_compositionBijection
  let mut proof := c.b.app name #[z,f.code.conv,f.code.interp,vs[n-2]!,vs[n-1]!,f.src,f.dst,g.dst,f.proof,g.proof]
  if n == 2 then return proof
  let last := mkLambda `x .default c.b.dom <| mkLambda `z .default c.b.dom <|
    c.b.app ``Structure.PairMember #[g.code.conv,g.code.interp,mkBVar 1,mkBVar 0,vs[n-1]!]
  let mut rel := prependRel c.b f.code vs[n-2]! last
  for j in [2:n] do
    let i := n-1-j
    let p := path[i]!
    let head := #[p.code.conv,p.code.interp,p.src,p.dst,g.dst,vs[i]!,z,p.proof]
    proof := match k with
      | .function => c.b.app ``prepend_function_l (head ++ #[rel,proof])
      | .injection => c.b.app ``prepend_injection_l (head.push proof)
      | .bijection => c.b.app ``prepend_bijection_l (head.push proof)
    if i > 0 && k == .function then rel := prependRel c.b p.code vs[i]! rel
  trace[witness] "复合 {n} 段，定义域 {path[0]!.src}，陪域 {g.dst}"
  return proof

end YesMetaZFC.SetTheory.Witness
