import Lean.Elab.Tactic.ElabTerm
import YesMetaZFC.Logic.FirstOrder.Derivation.Consistency
import YesMetaZFC.Logic.FirstOrder.Derivation.Equality

/-!
# 元理论中的对象推导

`deriveₘ [h, ...]` 组合局部 `Derives`、理论包含和一致性证据。
`deriveₘ only [h, ...]` 限定输入，反证时仍引入被反驳的推导。
`deriveₘ [h] via D` 还可以使用同一理论的可导性条件。D1 只接收空上下文的句子推导。
对象假设先用蕴含引入卸载。所有推导都由原 Hilbert 接口重放。
-/
namespace YesMetaZFC.Tactic.Metatheory
open Lean Elab Tactic Meta
open YesMetaZFC.Logic FirstOrder

initialize registerTraceClass `deriveMeta

register_option deriveMeta.maxSteps : Nat := {
  defValue := 512
  descr := "一次元理论推导的反向搜索与可证明性候选预算"
}

private structure Scope where
  sig : Expr
  theory : Expr
  free : Expr
  ctx : Expr

private structure Fact where
  formula : Expr
  proof : Expr
  ctx : Expr
  deriving Inhabited

private structure Input where
  derivations : Array (Scope × Fact) := #[]
  inclusions : Array (Expr × Expr × Expr) := #[]
  consistent : Array (Scope × Expr) := #[]

private def same (a b : Expr) : MetaM Bool := do
  if a == b then return true
  withoutModifyingState <| withReducible <| isDefEq a b

private def scopeOf (e : Expr) : Scope :=
  let a := e.getAppArgs
  ⟨a[0]!,a[1]!,a[2]!,a[3]!⟩

private def norm (e : Expr) : MetaM Expr := do
  let e ← zetaReduce (← instantiateMVars e) (zetaDelta := false) (zetaHave := false)
  return e.replace fun t => if t.isMData then some t.consumeMData else none

private def addInput (r : Input) (p : Expr) (explicit : Bool) : MetaM Input := do
  let t := (← instantiateMVars (← inferType p)).consumeMData
  if t.isAppOfArity ``Derives 5 then
    let g := scopeOf t
    return {r with derivations := r.derivations.push (g,⟨← norm t.appArg!,p,g.ctx⟩)}
  if t.isAppOfArity ``Theory.Extends 3 then
    return {r with inclusions := r.inclusions.push (t.appArg!,t.appFn!.appArg!,p)}
  if t.isAppOfArity ``Derives.Consistent 4 then
    return {r with consistent := r.consistent.push (scopeOf t,p)}
  if explicit then throwError "需要普通推导、理论包含或一致性证据，实际类型为 {t}"
  return r

/-- 从目标理论逆向计算各源理论的最短弱化路径，供同一批推导共用。 -/
private abbrev Paths := Std.HashMap Expr (List Expr)

private def pathsTo (r : Input) (dst : Expr) : MetaM Paths := do
  let mut paths : Paths := {(dst, [])}
  let mut queue := #[dst]
  let mut i := 0
  while i < queue.size do
    let t := queue[i]!
    i := i+1
    for (a,b,h) in r.inclusions do
      if paths.contains a then continue
      unless ← same t b do continue
      paths := paths.insert a (h :: paths[t]!)
      queue := queue.push a
  return paths

private def transport (paths : Paths) (src proof : Expr) : MetaM (Option Expr) := do
  let mut steps := paths[src]?
  if steps.isNone then
    for (a,hs) in paths do
      if ← same src a then
        steps := some hs
        break
  let some hs := steps | return none
  let mut p := proof
  for h in hs do p ← mkAppM ``Derives.theory_weaken #[h,p]
  return some p

private def under (g : Scope) (rule : Name) (xs : Array (Option Expr)) : MetaM Expr :=
  mkAppOptM rule (#[some g.sig,some g.theory,some g.free,some g.ctx] ++ xs)

private def bottom (g : Scope) : MetaM Expr := do
  let ty ← mkAppM ``Signature.SortSymbol #[g.sig]
  let nil ← mkAppOptM ``List.nil #[some ty]
  mkAppOptM ``Formula.falsum #[some g.sig,some nil,some g.free]

private def emptyCtx (g : Scope) : MetaM Expr := do
  let ty ← inferType (← bottom g)
  mkAppOptM ``List.nil #[some ty]

private def binary (name : Name) (a b : Expr) : MetaM Expr :=
  mkAppM name #[a,b]

private def imp (a b : Expr) : MetaM Expr := binary ``Formula.imp a b

/-- 只在实际使用事实时补齐上下文，不为每层假设复制整张表。 -/
private def weaken? (g : Scope) (h : Fact) : MetaM (Option Expr) := do
  if ← same h.ctx g.ctx then return some h.proof
  let source ← whnf h.ctx
  if source.isAppOf ``List.nil then
    return some (← under g ``Derives.of_provable #[some h.formula, some h.proof])
  let mut extra := #[]
  let mut ctx := g.ctx
  while !(← same h.ctx ctx) do
    let c ← whnf ctx
    unless c.isAppOfArity ``List.cons 3 do return none
    extra := extra.push (c.appFn!.appArg!, c.appArg!)
    ctx := c.appArg!
  let mut proof := h.proof
  for (a,tail) in extra.reverse do
    proof ← under {g with ctx := tail} ``Derives.context_weaken_cons #[some a,some h.formula,some proof]
  return some proof

private def useFact (g : Scope) (h : Fact) : MetaM Expr := do
  let some p ← weaken? g h | throwError "局部推导脱离了原上下文"
  return p

/-- 输入带有额外前提时，只能将前提保存在所得蕴含里。 -/
private def localize (g : Scope) (h : Fact) : MetaM (Option Fact) := do
  let mut h := h
  repeat
    if ← same g.ctx h.ctx then return some h
    let u ← whnf h.ctx
    if u.isAppOf ``List.nil then return some h
    if !(g.ctx.isAppOf ``List.nil) then
      if let some p ← weaken? g h then return some {h with proof := p, ctx := g.ctx}
    unless u.isAppOfArity ``List.cons 3 do return none
    h := ⟨← imp u.appFn!.appArg! h.formula, ← mkAppM ``Derives.imp_intro #[h.proof],u.appArg!⟩
  return none

private structure Rule where
  want : Expr
  give : Expr
  source : Fact
  op : Name

private structure Edge where
  dest : Expr
  fact : Fact
  reverse : Bool

private structure Table where
  g : Scope
  bot : Expr
  known : Std.HashMap Expr Fact := {}
  work : Array Fact := #[]
  waiting : Std.HashMap Expr (Array Rule) := {}
  incoming : Std.HashMap Expr (Array Rule) := {}
  negs : Array Expr := #[]
  splits : Array Fact := #[]
  equalities : Std.HashMap Expr (Array Edge) := {}

private def Table.add (s : Table) (a proof : Expr) : Table :=
  if s.known.contains a then s else
  let h : Fact := ⟨a,proof,s.g.ctx⟩
  {s with known := s.known.insert a h, work := s.work.push h}

private def applyRule (g : Scope) (r : Rule) (arg : Expr) : MetaM Expr := do
  let p ← useFact g r.source
  if r.op == ``Derives.neg_elim then return ← binary r.op arg p
  binary r.op p arg

private def fire (s : Table) (r : Rule) : MetaM Table := do
  if s.known.contains r.give then return s
  let some arg := s.known[r.want]? | return s
  return s.add r.give (← applyRule s.g r (← useFact s.g arg))

private def link (s : Table) (r : Rule) : MetaM Table := do
  let s := {s with
    negs := if r.give.isAppOfArity ``Formula.neg 4 then s.negs.push r.give else s.negs
    waiting := s.waiting.alter r.want fun rs => some ((rs.getD #[]).push r)
    incoming := s.incoming.alter r.give fun rs => some ((rs.getD #[]).push r)}
  fire s r

/-- 一条事实入队一次。缺前件的规则按前件索引，反向查找按结论索引。 -/
private def close (s : Table) : MetaM Table := do
  let mut s := s
  let mut i := 0
  while i < s.work.size do
    let h := s.work[i]!
    i := i+1
    let a := h.formula
    if a.isAppOfArity ``Formula.imp 5 then
      s ← link s ⟨a.appFn!.appArg!, a.appArg!,h,``Derives.imp_elim⟩
    else if a.isAppOfArity ``Formula.iff 5 then
      s ← link s ⟨a.appFn!.appArg!,a.appArg!,h,``Derives.iff_elim_left⟩
      s ← link s ⟨a.appArg!,a.appFn!.appArg!,h,``Derives.iff_elim_right⟩
    else if a.isAppOfArity ``Formula.neg 4 then
      s ← link s ⟨a.appArg!,s.bot,h,``Derives.neg_elim⟩
    else if a.isAppOfArity ``Formula.conj 5 then
      let p ← useFact s.g h
      s := s.add a.appFn!.appArg! (← mkAppM ``Derives.conj_elim_left #[p])
      s := s.add a.appArg! (← mkAppM ``Derives.conj_elim_right #[p])
    else if a.isAppOfArity ``Formula.disj 5 then s := {s with splits := s.splits.push h}
    else if a.isAppOfArity ``Formula.equal 6 then
      let l := a.appFn!.appArg!
      let r := a.appArg!
      let edges := s.equalities.alter l fun es => some ((es.getD #[]).push ⟨r,h,false⟩)
      s := {s with equalities := edges.alter r fun es => some ((es.getD #[]).push ⟨l,h,true⟩)}
    for r in s.waiting.getD a #[] do s ← fire s r
  return {s with work := #[]}

private def assume (s : Table) (a : Expr) : MetaM Table := do
  let ctx ← mkAppM ``List.cons #[a,s.g.ctx]
  let mem ← mkAppOptM ``List.Mem.head #[none,some a,some s.g.ctx]
  let next := {s with g := {s.g with ctx}}
  let p ← under next.g ``Derives.assumption #[some a,some mem]
  close (next.add a p)

/-- 等号沿已给等式的最短路径重放。项的内部（尤其是 quotation）保持不透明。 -/
private def equal? (s : Table) (a : Expr) : MetaM (Option Expr) := do
  let x := a.appFn!.appArg!
  let y := a.appArg!
  if ← same x y then return some (← under s.g ``Derives.eq_refl #[some (a.getArg! 3),some x])
  let mut queue : Array (Expr × Option Expr) := #[(x,none)]
  let mut seen : Std.HashSet Expr := {x}
  let mut i := 0
  while i < queue.size do
    let (u,prev) := queue[i]!
    i := i+1
    for e in s.equalities.getD u #[] do
      let v := e.dest
      if seen.contains v then continue
      let mut p ← useFact s.g e.fact
      if e.reverse then p ← mkAppM ``Derives.eq_symm #[p]
      if let some q := prev then p ← binary ``Derives.eq_trans q p
      if ← same v y then return some p
      queue := queue.push (v,some p)
      seen := seen.insert v
  return none

private abbrev Search := StateRefT Nat MetaM

private def tick : Search Unit := do
  let n ← get
  if n == 0 then throwError "deriveₘ 达到 deriveMeta.maxSteps 上限，请缩小输入或给出中间推导"
  set (n-1)

/-- 只有引入联结词、按结论寻找前件和分情况时才分支。新增前提后允许重试旧目标。 -/
private partial def prove (s : Table) (a : Expr)
    (path : List (Expr × Nat) := []) : Search (Option Expr) := do
  if let some h := s.known[a]? then return some (← useFact s.g h)
  if let some h := s.known[s.bot]? then
    return some (← under s.g ``Derives.falsum_elim #[some a,some (← useFact s.g h)])
  let key := (a,s.known.size)
  if path.contains key then return none
  tick
  let path := key :: path
  if a.isAppOfArity ``Formula.truth 3 then
    return some (← under s.g ``Derives.truth_intro #[])
  if a.isAppOfArity ``Formula.equal 6 then
    if let some p ← equal? s a then return some p
  if a.isAppOfArity ``Formula.imp 5 then
    let l := a.appFn!.appArg!
    let r := a.appArg!
    if l == r then return some (← under s.g ``Derives.Propositional.imp_refl #[some l])
    if let some p ← prove (← assume s l) r path then
      return some (← mkAppM ``Derives.imp_intro #[p])
  if a.isAppOfArity ``Formula.neg 4 then
    if let some p ← prove (← assume s a.appArg!) s.bot path then
      return some (← mkAppM ``Derives.neg_intro #[p])
  if a.isAppOfArity ``Formula.iff 5 then
    let l := a.appFn!.appArg!
    let r := a.appArg!
    if let some p ← prove (← assume s l) r path then
      if let some q ← prove (← assume s r) l path then
        return some (← binary ``Derives.iff_intro p q)
  if a.isAppOfArity ``Formula.conj 5 then
    if let some p ← prove s a.appFn!.appArg! path then
      if let some q ← prove s a.appArg! path then
        return some (← binary ``Derives.conj_intro p q)
  if a.isAppOfArity ``Formula.disj 5 then
    let l := a.appFn!.appArg!
    let r := a.appArg!
    if let some p ← prove s l path then
      return some (← under s.g ``Derives.disj_intro_left #[some l,some r,some p])
    if let some p ← prove s r path then
      return some (← under s.g ``Derives.disj_intro_right #[some l,some r,some p])
  for r in s.incoming.getD a #[] do
    if let some p ← prove s r.want path then
      return some (← applyRule s.g r p)
  -- 仅对已有规则的否定结论试证并回填，用于否定固定点。
  if a == s.bot then
    for neg in s.negs do
      if s.known.contains neg then continue
      if let some p ← prove s neg path then
        let t ← close (s.add neg p)
        if let some h := t.known[t.bot]? then return some (← useFact t.g h)
  for h in s.splits do
    let l := h.formula.appFn!.appArg!
    let r := h.formula.appArg!
    if s.known.contains l || s.known.contains r then continue
    if let some p ← prove (← assume s l) a path then
      if let some q ← prove (← assume s r) a path then
        return some (← mkAppM ``Derives.disj_elim #[← useFact s.g h,p,q])
  return none

/-- 对象一致性常被包装成一个句子常量。只检查两层别名和局部 let，
并要求它与当前算子的 ¬□⊥ 定义相等，不展开可证明性谓词的正文。 -/
private partial def viewSentence (op con a : Expr) : MetaM Expr := do
  if a.isAppOfArity ``Formula.neg 4 || (a.isApp && a.appFn! == op) then
    return mkApp a.appFn! (← viewSentence op con a.appArg!)
  if a.isAppOfArity ``Formula.imp 5 || a.isAppOfArity ``Formula.iff 5 ||
      a.isAppOfArity ``Formula.conj 5 || a.isAppOfArity ``Formula.disj 5 then
    return mkApp2 a.appFn!.appFn! (← viewSentence op con a.appFn!.appArg!)
      (← viewSentence op con a.appArg!)
  unless a.isConst || a.isFVar do return a
  let mut v := a
  if a.isFVar then
    let some b := (← a.fvarId!.getDecl).value? | return a
    v := b.consumeMData
  for _ in [:2] do
    if v.isAppOf ``Formula.neg then break
    let some b ← unfoldDefinition? v | return a
    v := b.consumeMData
  if v.isAppOf ``Formula.neg && (← withoutModifyingState <| isDefEq v con) then return con
  return a

private def seed (g : Scope) (r : Input) (view : Expr → MetaM Expr) : MetaM Table := do
  let mut s : Table := {g, bot := ← bottom g}
  let paths ← pathsTo r g.theory
  for (u,h) in r.derivations do
    unless (← same u.sig g.sig) && (← same u.free g.free) do continue
    let some p ← transport paths u.theory h.proof | continue
    let some f ← localize g {h with proof := p} | continue
    s := s.add (← view f.formula) (← useFact g f)
  let mut ctx := g.ctx
  repeat
    let c ← whnf ctx
    unless c.isAppOfArity ``List.cons 3 do break
    let a ← view (← norm c.appFn!.appArg!)
    let mem ← mkAppOptM ``List.Mem.head #[none,some a,some c.appArg!]
    let p ← under {g with ctx} ``Derives.assumption #[some a,some mem]
    s := s.add a (← useFact g ⟨a,p,ctx⟩)
    ctx := c.appArg!
  close s

/-! ## 可导性条件

这里只投影 D1、D2、D3。通过结构名识别上层提供的条件，避免反向导入
固定点定理或任一具体证明谓词。 -/
private structure Modal where
  sig : Expr
  theory : Expr
  op : Expr
  necessitate : Expr
  distribute : Expr
  introspect : Expr

private def modalFor (d : Expr) : MetaM Modal := do
  let t ← instantiateMVars (← inferType d)
  unless t.isAppOfArity `YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.DerivabilityConditions_m 3 do
    throwError "via 需要 DerivabilityConditions_m，实际类型为 {t}"
  return ⟨t.getArg! 0, t.getArg! 1, ← norm t.appArg!, ← mkProjection d `necessitation_m,
    ← mkProjection d `distribution_m, ← mkProjection d `introspection_m⟩

private def Modal.matchesScope (m : Modal) (g : Scope) : MetaM Bool := do
  return (← same g.sig m.sig) && (← same g.theory m.theory) &&
    (← whnf g.free).isAppOf ``List.nil

private structure Support where
  boxes : Array Expr := #[]
  arrows : Array Expr := #[]
  negations : Array Expr := #[]

/-- 只遍历目标和输入的命题骨架，遇到量词、编码项与其他谓词即停止。 -/
private def collect (m : Modal) (xs : Array Expr) : Support := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut todo := xs
  let mut out : Support := {}
  let mut i := 0
  while i < todo.size do
    let a := todo[i]!
    i := i+1
    if seen.contains a then continue
    seen := seen.insert a
    if a.isApp && a.appFn! == m.op then
      out := {out with boxes := out.boxes.push a.appArg!}
      todo := todo.push a.appArg!
    else if a.isAppOfArity ``Formula.neg 4 then
      out := {out with negations := out.negations.push a}
      todo := todo.push a.appArg!
    else if a.isAppOfArity ``Formula.imp 5 || a.isAppOfArity ``Formula.iff 5 ||
        a.isAppOfArity ``Formula.conj 5 || a.isAppOfArity ``Formula.disj 5 then
      if a.isAppOf ``Formula.imp then out := {out with arrows := out.arrows.push a}
      todo := (todo.push a.appFn!.appArg!).push a.appArg!
  return out

/-- 这个表只由空上下文初始化，不能把引入分支的局部假设交给 D1。 -/
private def liftImp (m : Modal) (s : Table) (a b p : Expr) : MetaM Table := do
  let goal ← imp (mkApp m.op a) (mkApp m.op b)
  if s.known.contains goal then return s
  let box := mkApp2 m.necessitate (← imp a b) p
  return s.add goal (← binary ``Derives.imp_elim (mkApp2 m.distribute a b) box)

private def addDistribution (m : Modal) (s : Table) (a b : Expr) : MetaM Table := do
  let arrow ← imp (mkApp m.op a) (mkApp m.op b)
  return s.add (← imp (mkApp m.op (← imp a b)) arrow) (mkApp2 m.distribute a b)

/-- 由 χ → (A → B) 得到 □χ → □(A → B)，再按 D2 连接 □A。
例如 χ 为 ¬A 时取 B 为 ⊥，否定固定点需要这一步。 -/
private def addProjection (m : Modal) (s : Table) (src a b ax : Expr) : MetaM Table := do
  let h ← under s.g ``Derives.logical_axiom #[none,some ax]
  let s ← liftImp m s src (← imp a b) h
  addDistribution m s a b

private def prepare (m : Modal) (s : Table) (u : Support) : Search Table := do
  let mut t := s
  for a in u.boxes do
    tick
    let b := mkApp m.op a
    t := t.add (← imp b (mkApp m.op b)) (mkApp m.introspect a)
    if let some h := s.known[a]? then
      t := t.add b (mkApp2 m.necessitate a h.proof)
    if a.isAppOfArity ``Formula.conj 5 then
      let l := a.appFn!.appArg!
      let r := a.appArg!
      t ← addProjection m t l r a (← binary ``HilbertBaseAxiom.conjunction_intro l r)
    if a.isAppOfArity ``Formula.iff 5 then
      let l := a.appFn!.appArg!
      let r := a.appArg!
      t ← addProjection m t a l r (← binary ``HilbertBaseAxiom.biconditional_elim_left l r)
      t ← addProjection m t a r l (← binary ``HilbertBaseAxiom.biconditional_elim_right l r)
  for a in u.arrows do
    tick
    t ← addDistribution m t a.appFn!.appArg! a.appArg!
  for a in u.negations do
    tick
    let ax ← binary ``HilbertBaseAxiom.explosion a.appArg! s.bot
    t ← addProjection m t a a.appArg! s.bot ax
  for (a,h) in s.known do
    if a.isAppOfArity ``Formula.imp 5 then
      t ← liftImp m t a.appFn!.appArg! a.appArg! h.proof
    else if a.isAppOfArity ``Formula.iff 5 then
      let l := a.appFn!.appArg!
      let r := a.appArg!
      for (x,y,rule) in #[(l,r,``HilbertBaseAxiom.biconditional_elim_left),
                          (r,l,``HilbertBaseAxiom.biconditional_elim_right)] do
        let ax ← under s.g ``Derives.logical_axiom #[none,some (← binary rule l r)]
        t ← liftImp m t x y (← binary ``Derives.imp_elim ax h.proof)
  close t

/-- 将空上下文得到的推导向当前目标弱化，绝不反向搬运。 -/
private def finish (s localTable : Table) (goal : Expr) : Search (Option Expr) := do
  if ← same s.g.ctx localTable.g.ctx then return ← prove s goal
  let mut t := localTable
  for (a,h) in s.known do
    unless t.known.contains a do t := t.add a (← useFact t.g h)
  prove (← close t) goal

/-- 只在输入出现过的 □A 之间尝试提升。对相同前件共用一次假设闭包，
每一轮只加入新的闭推导，不能凭空制造更深的 □ 链。 -/
private def modalSearch (g : Scope) (r : Input) (m : Modal) (goal : Expr)
    (localTable : Table) (view : Expr → MetaM Expr) : Search (Option Expr) := do
  let empty ← emptyCtx g
  let base ← if ← same g.ctx empty then pure localTable else seed {g with ctx := empty} r view
  let u := collect m (#[goal] ++ localTable.known.keysArray ++ base.known.keysArray)
  trace[deriveMeta] "可证明性子式 {u.boxes.size}，蕴含子式 {u.arrows.size}"
  if u.boxes.isEmpty then return none
  let mut s ← prepare m base u
  if let some p ← finish s localTable goal then return some p
  repeat
    let old := s.known.size
    for a in u.boxes do
      let b := mkApp m.op a
      if s.known.contains b then continue
      if let some p ← prove s a then
        s ← close (s.add b (mkApp2 m.necessitate a p))
        if let some q ← finish s localTable goal then return some q
    for a in u.boxes do
      let branch ← assume s a
      for b in u.boxes do
        if a == b || s.known.contains (mkApp m.op b) then continue
        if s.known.contains (← imp (mkApp m.op a) (mkApp m.op b)) then continue
        tick
        if let some p ← prove branch b then
          let q ← mkAppM ``Derives.imp_intro #[p]
          s ← close (← liftImp m s a b q)
          if let some proof ← finish s localTable goal then return some proof
    if s.known.size == old then break
  return none

private def solve (r : Input) (m : Option Modal) (g : Scope) (a : Expr) :
    Search (Option Expr) := do
  let view : Expr → MetaM Expr ← match m with
    | none => pure pure
    | some d => do
      let con ← mkAppM ``Formula.neg #[mkApp d.op (← bottom g)]
      pure (viewSentence d.op con)
  let a ← view a
  let s ← seed g r view
  trace[deriveMeta] "可用推导 {s.known.size}，目标 {a}"
  if let some p ← prove s a then return some p
  let some m := m | return none
  modalSearch g r m a s view

private def discharge (r : Input) (m : Option Modal) (target : Expr) : Search (Option Expr) := do
  if target.isAppOfArity ``Derives 5 then
    let g := scopeOf target
    if let some d := m then
      unless ← d.matchesScope g do
        throwError "可导性条件必须与目标的签名、理论一致，且只用于句子"
    return ← solve r m g (← norm target.appArg!)
  unless target.isConstOf ``False do
    throwError "deriveₘ 的目标应为 Derives、¬ Derives 或 False"
  if r.consistent.isEmpty then throwError "反驳需要指定 Derives.Consistent 证据"
  for (g,h) in r.consistent do
    if let some d := m then
      unless ← d.matchesScope g do continue
    if let some p ← solve r m g (← bottom g) then return some (mkApp h p)
  return none

/-- 反证时，显式提供的内化引理可直接消费这次引入的元层推导。
不对对象层假设应用元层引理，也不把引理的结果重新喂给自身。 -/
private def argument (stx : Syntax) (introduced : Option FVarId := none) : TacticM Expr := do
  let mut p ← instantiateMVars (← elabTermForApply stx (mayPostpone := false))
  if let some h := introduced then
    let t ← instantiateMVars (← inferType p)
    if t.isForall then
      let x := mkFVar h
      if t.binderInfo.isExplicit then
        unless ← isDefEq t.bindingDomain! (← inferType x) do
          throwErrorAt stx "内化引理的前提与本次反驳的推导不符"
        p ← instantiateMVars (mkApp p x)
      else
        p ← mkAppM' p #[x]
  if p.hasExprMVar then throwErrorAt stx "请补齐推导所需的参数"
  return p

/-- 使用局部推导和给出的具体实例。via D 启用同一理论的三项可导性条件。 -/
syntax (name := deriveMetaTac) "deriveₘ" (" only")? (" [" term,* "]")? (" via " term)? : tactic

elab_rules : tactic
  | `(tactic| deriveₘ $[only%$o]? $[[$xs,*]]? $[via $d]?) => withoutRecover <| commitIfNoEx do
    let target ← withMainContext <| instantiateMVars (← getMainTarget)
    let mut introduced := none
    if target.isAppOfArity ``Not 1 && target.appArg!.isAppOfArity ``Derives 5 then
      let (h,g) ← (← getMainGoal).intro1P
      introduced := some h
      replaceMainGoal [g]
    withMainContext do
      let mut r : Input := {}
      if o.isNone then
        for h in ← getLCtx do
          if h.isImplementationDetail then continue
          r ← addInput r h.toExpr false
      else if let some h := introduced then
        r ← addInput r (mkFVar h) false
      if let some xs := xs then
        for x in xs.getElems do r ← addInput r (← argument x introduced) true
      let m ← d.mapM fun x => do modalFor (← argument x)
      let target ← instantiateMVars (← getMainTarget)
      let limit := deriveMeta.maxSteps.get (← getOptions)
      let (result,left) ← (discharge r m target).run limit
      trace[deriveMeta] "使用 {limit-left} 步"
      let some p := result | throwError "deriveₘ 未能闭合目标，请补充推导、理论包含或可导性条件"
      let p ← instantiateMVars p
      if p.hasExprMVar || !(← (← getMainGoal).checkedAssign p) then
        throwError "推导未闭合或与目标类型不匹配"
      replaceMainGoal []

end YesMetaZFC.Tactic.Metatheory
