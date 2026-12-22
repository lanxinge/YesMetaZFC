import YesMetaZFC.Tactic.Witness.Composition

/-! # 证明作用域中的集合表达式

在同一局部目标内按需构造各个集合。已有项保留定义相等，存在证据仅在命题中消去。
模型选择、理论强度、图解释与侧条件均沿用见证构造器。

* `let P := ⟪𝒫(X)⟫` 查找已有对象，满足刻画的对象须唯一可辨。
* `letₛ R := ⟪(𝒫(X) as P) × P⟫ using I` 在命题内构造，自动给出 `hP` 和 `hR`。
* `letₛ S := ⟪x ∈ X | x ∈ Y⟫ in ⟨S, hS⟩` 将见证和性质的作用域限定在正文中。
-/
namespace YesMetaZFC.SetTheory.LetWitness
open Lean Meta Elab Tactic Witness Surface

initialize registerTraceClass `witness.let

declare_syntax_cat localSet
syntax:max ident : localSet
syntax:max "(" localSet &" as " ident ")" : localSet
syntax:max "(" localSet &" via " term,+ ")" : localSet
syntax:65 localSet:66 " ∘ " localSet:65 : localSet
syntax:max "⌜" term "⌝ₛ" : localSet
syntax:max "(" localSet ")" : localSet
syntax:max (priority := low) "(" term ")" : localSet
syntax:max "(" localSet " ↦ " localSet " ∈ " localSet ")" : localSet
syntax:max "𝒫" "(" localSet ")" : localSet
syntax:80 "⋃" localSet:80 : localSet
syntax:max "{" localSet "}" : localSet
syntax:max "{" localSet "," localSet "}" : localSet
syntax:54 localSet:54 " ∪ " localSet:55 : localSet
syntax:70 localSet:71 " × " localSet:70 : localSet
syntax:70 localSet:71 " ×ₖ " localSet:70 : localSet
syntax:55 localSet:56 " ⟶ " localSet:55 : localSet
syntax:max "invₛ" "(" localSet ")" : localSet
syntax:52 localSet:53 " ↪ " localSet:53 : localSet
syntax:max "ranₛ" "(" localSet ")" : localSet
syntax:max "succₛ" "(" localSet ")" : localSet
syntax:max "idₛ" "(" localSet ")" : localSet
syntax:max "∅" "[" term "]" : localSet
syntax:max "ωₛ" "[" term "]" : localSet
syntax:75 localSet:75 " ↾ " localSet:76 : localSet

private inductive Op where
  | pow | sUnion | single | pair | insert | join | prod | kprod | space
  | range | succ | identity | empty | omega | restrict | inverse | incl
  deriving BEq, Hashable, Inhabited, Repr

private structure Value where
  term : Term
  key : Expr
  fresh : Bool := false
  evidence : Option Expr := none
  deriving Inhabited

private structure Key where
  op : Op
  x : Expr
  y : Option Expr
  deriving BEq, Hashable

private structure Names where
  obj : Ident
  prop : Ident

private structure Plan where
  index : Option Index := none
  target : Name
  owner : Option Expr := none
  limited : Bool := false
  extra : Option Term := none
  chainArgs : Array Term := #[]
  edge : Option Ident := none
  composites : Std.HashMap (MapKind × Array Expr) Value := {}
  code : Option Term
  via : Option Term
  cut : Option (Ident × Syntax) := none
  cache : Std.HashMap Key Value := {}
  reused : Nat := 0
  quick : Nat := 0
  noSpecs : Bool := false
  facts : Option (Expr × Facts) := none
  coding : Option Coding := none
  shared : Option Expr := none

private abbrev Build := StateRefT Plan TacticM

/-- 简单的一层构造直接走原入口。只有复合式需要额外的子式索引。 -/
private def currentIndex : Build Index := do
  if let some i := (← get).index then return i
  let i ← indexCtx (← getLCtx) (← getRef)
  let noSpecs := i.sets.isEmpty && !i.rules.any fun d =>
    match d.type.bindingBody!.iff? with
    | some (lhs,_) => lhs.isAppOfArity ``SetTheory.Structure.mem 3
    | none => false
  modify fun c => {c with index := some i, noSpecs}
  return i

private partial def atom? (s : Syntax) : Option Term := Id.run do
  match s with
  | `(localSet| $t:ident) => return some t
  | `(localSet| ⌜$t:term⌝ₛ) => return some t
  | `(localSet| ($t:localSet)) => return atom? t
  | `(localSet| ($t:term)) => return some t
  | _ => return none

/-- 默认性质名可供后文直接使用，重名时绝不遮住已有局部证据。 -/
private def proofName (d : Ident) (pre := "h") (required := false) : TacticM Ident := do
  let n := d.getId.appendBefore pre
  if (← getLCtx).findFromUserName? n |>.isSome then
    if required then throwErrorAt d "证据名 {n} 已在使用，请用 obtain_dep 显式指定新名字"
    return mkIdent (← mkFreshUserName n)
  return mkIdentFrom d n

/-- 读一份已有的见证，沿用 `letₛ` 的默认性质名。依赖上下文交给 `obtain_dep` 搬运。 -/
elab (name := obtainFrom) "obtainₛ " x:ident " from " e:term : tactic => withMainContext do
  let h ← proofName x (required := true)
  evalTactic (← `(tactic| obtain_dep ⟨$x:ident, $h:ident⟩ := $e))

private def fresh : TacticM Names := do
  return ⟨mkIdent (← mkFreshUserName `part),mkIdent (← mkFreshUserName `spec)⟩

/-- 同一底层类型可以承载不同的隶属关系。先核实模型，再压缩 let 别名。
显式标注的源模型也参与检查，不能让第二个模型借用第一个模型的见证。 -/
private def checkOwner (i : Index) (s : Syntax) (m : Expr) : Build Unit := do
  if let some old := (← get).owner then
    unless ← i.agree old m do throwErrorAt s "同一集合表达式涉及不同模型 {old} 和 {m}"
  else
    modify fun c => {c with owner := some m}

private def modelValue (s : Term) : Build Value := do
  let i ← currentIndex
  let e ← withMainContext <| i.read s
  checkOwner i s e
  return {term := s, key := e}

/-- 叶子是实际的 Lean 项。这里使用真正的 let，即使目标是数据类型也能绑定。 -/
private def bindValue (d : Ident) (v : Value) : TacticM Value := withMainContext do
  let g ← getMainGoal
  let type ← inferType v.key
  let goal ← g.define d.getId type v.key
  let (id,next) ← goal.intro1P
  Term.addTermInfo' d (mkFVar id) (lctx? := some (← next.getDecl).lctx) (isBinder := true)
  replaceMainGoal [next]
  return {v with term := d}

/-- 一元、二元集合构造均交给原有的载体解析器，保留插入和有序对积的弱前提。 -/
private def materialize (c : Plan) (ns : Names) (op : Op) (x : Term) (y : Option Term) :
    TacticM Unit := do
  let ⟨D,h⟩ := ns
  let I := c.code
  let v := c.via
  let b := y.getD x
  let carrier (s : TSyntax `wCarrier) (coded := false) :=
    runCarrier D h s.raw c.cut (if coded || c.cut.isSome then I else none) v
  match op with
  | .pow => carrier (← `(wCarrier| 𝒫($x:term)))
  | .sUnion => carrier (← `(wCarrier| ⋃$x:term))
  | .single => carrier (← `(wCarrier| {$x:term}))
  | .pair => carrier (← `(wCarrier| {$x:term, $b:term}))
  | .insert => carrier (← `(wCarrier| $x:term ∪ {$b:term}))
  | .join => carrier (← `(wCarrier| $x:term ∪ $b:term))
  | .kprod => carrier (← `(wCarrier| $x:term ×ₖ $b:term))
  | .prod => carrier (← `(wCarrier| $x:term × $b:term)) true
  | .space => carrier (← `(wCarrier| $x:term ⟶ $b:term)) true
  | .range =>
    if let some arg := v then
      runRange D h x I (#[arg] ++ c.extra.toArray)
    else carrier (← `(wCarrier| ranₛ($x:term))) true
  | .succ => runSuccessor D h x v
  | .identity => standardGraph D h x none I v
  | .restrict => standardGraph D h x (some b) I v
  | .inverse => withMainContext do
    takeStandard D h (← makeMap (← `(witnessMap| invₛ($x:term))) false I v.toArray)
  | .incl => withMainContext do
    takeStandard D h (← makeMap (← `(witnessMap| $x:term ↪ $b:term)) false I v.toArray)
  | .empty =>
    if v.isSome then throwError "空集构造从当前上下文推断 KP 证据"
    runEmpty D h x
  | .omega => runOmega D h x v

/-- 已引入的全新对象不可能出现在原上下文的成员刻画中。其父节点复用见证构造器的
模型、理论选择和存在消去，省掉每一步对整个增长中上下文的重建。 -/
private def extend (ns : Names) (op : Op) (a : Value) (y : Option Value) :
    Build Bool := do
  -- 首个节点交给原构造器，允许其绑定共同目标。宽树中相互独立的叶子仅在
  -- 原索引确实不含可能复用的成员刻画时，才省去对既有对象的查找。
  if !a.fresh && !y.any (·.fresh) then
    unless (← get).noSpecs && !(← get).cache.isEmpty do return false
  if op == .range || op == .restrict || op == .identity then return false
  let i ← currentIndex
  let x := a.key
  let dom ← instantiateMVars (← inferType x)
  if !dom.isAppOfArity ``SetTheory.Structure.Domain 1 then return false
  let model := dom.appArg!
  if let some m := (← get).owner then
    unless ← i.agree m model do return false
  let b : Base := ⟨model,dom.getAppFn.constLevels!.head!,dom,x,none,none⟩
  let y := y.map (·.key)
  if let some z := y then
    let t ← inferType z
    unless t == dom || (← withNewMCtxDepth <| isDefEq t dom) do
      throwError "两个操作数不属于同一对象域，分别为 {dom} 与 {t}"
  let facts ← match (← get).facts with
    | some (m,f) => if m == model then pure f else return false
    | none => do
      let f ← i.facts model (← get).via
      modify fun s => {s with facts := some (model,f)}
      pure f
  let kp := facts.getKP b
  let zf := facts.getZF b
  let yz := y.getD x
  let theorem? ← match op with
    | .pow => pure (zf.map fun z => b.app ``ZF.exists_powerSet #[z,x])
    | .sUnion => pure (kp.map fun k => b.app ``KP.exists_union #[k,x])
    | .single => pure (kp.map fun k => b.app ``KP.exists_singleton #[k,x])
    | .succ => pure (kp.map fun k => b.app ``KP.exists_successor #[k,x])
    | .pair => pure (kp.map fun k => b.app ``KP.exists_pair #[k,x,yz])
    | .join => pure (kp.map fun k => b.app ``KP.exists_unionOfTwo #[k,x,yz])
    | .insert => pure (kp.map fun k => b.app ``KP.exists_insert #[k,x,yz])
    | .kprod => pure (kp.map fun k => b.app ``KP.kprod_exists_l #[k,x,yz])
    | .prod | .space => do
      let some z := zf | return false
      let code ← match (← get).coding with
        | some code => pure code
        | none => do
          let code ← match (← get).code with
            | some I => i.coding b I
            | none => i.pick b (← i.codings b) none (← getRef) none none
          modify fun s => {s with coding := some code}
          pure code
      let name := if op == .prod then ``ZF.exists_cartesianProduct else ``ZF.exists_functionSpace
      pure (some (b.app name #[z,code.conv,code.interp,x,yz]))
    | _ => return false
  let some proof := theorem? | return false
  let spec ← match op with
    | .single => pure (b.app ``SetTheory.Structure.IsSingletonOf #[mkBVar 0,x])
    | .sUnion => pure (b.app ``SetTheory.Structure.IsUnionOf #[mkBVar 0,x])
    | _ => do
      let type ← inferType proof
      unless type.isAppOfArity ``Exists 2 && type.appArg!.isLambda do return false
      pure type.appArg!.bindingBody!
  -- obtain_dep 引入了目标的透明局部绑定。它只用于消去器的返回类型，
  -- 后续战术仍能直接检查原目标；若重复嵌入原式，抽象时每层都会复制它。
  let g ← getMainGoal
  let t ← g.getType
  let out ← match (← get).shared with
    | some v => pure v
    | none => do
      let mut out := t
      for d in ← getLCtx do
        if d.isImplementationDetail && d.value? == some t then
          out := d.toExpr
          break
      modify fun s => {s with shared := some out}
      pure out
  let next := mkForall ns.obj.getId .default b.dom (mkForall ns.prop.getId .default spec t)
  let pred := mkLambda ns.obj.getId .default b.dom spec
  introduce g #[ns.obj,ns.prop] next (mkApp5 (mkConst ``Exists.elim [b.u.succ]) b.dom pred out proof)
  modify fun s => {s with quick := s.quick+1}
  return true

/-- 缓存只属于这一条语句。键用精化后的实参，绝不按变量的打印名字合并。 -/
private def node (stx : Syntax) (dest : Option Names) (op : Op) (a : Value) (b : Option Value) :
    Build Value := do
  let i ← currentIndex
  let key := Key.mk op (i.root a.key) (b.map fun v => i.root v.key)
  if let some v := (← get).cache[key]? then
    modify fun c => {c with reused := c.reused+1}
    if let some n := dest then
      let r ← bindValue n.obj v
      if let some p := v.evidence then
        discard <| bindValue n.prop {term := n.prop, key := p}
      return r
    return v
  let ns ← match dest with | some n => pure n | none => fresh
  let main := (← get).target
  let cut := (← get).cut.filter fun _ => ns.obj.getId == main
  let g ← getMainGoal
  let done ← if cut.isNone then withRef stx <| g.withContext <| extend ns op a b else pure false
  unless done do
    let c ← get
    withRef stx <| materialize {c with cut} ns op a.term (b.map (·.term))
  let v ← withMainContext do
    let some d := (← getLCtx).findFromUserName? ns.obj.getId
      | throwErrorAt stx "见证构造未在当前分支引入 {ns.obj}"
    let h := (← getLCtx).findFromUserName? ns.prop.getId
    pure (Value.mk ns.obj (d.value?.getD d.toExpr) d.value?.isNone (h.map (·.toExpr)))
  modify fun s => {s with cache := s.cache.insert key v}
  return v

/-- 从函数应用起点向外展平。普通括号只改变解析，as 保留作者命名的中间图。 -/
private partial def factors (s : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  match s with
  | `(localSet| ($x:localSet)) => factors x acc
  | `(localSet| $g:localSet ∘ $f:localSet) => factors g (factors f acc)
  | _ => acc.push s

private partial def isChain (s : Syntax) : Bool :=
  match s with
  | `(localSet| ($x:localSet)) => isChain x
  | `(localSet| $_:localSet ∘ $_:localSet) | `(localSet| ($_:localSet via $_:term,*)) => true
  | _ => false

private partial def enclosesChain (s : Syntax) : Bool :=
  match s with
  | `(localSet| ($x:localSet)) | `(localSet| ($x:localSet as $_:ident)) => enclosesChain x
  | `(localSet| ranₛ($x:localSet)) | `(localSet| invₛ($x:localSet))
  | `(localSet| $x:localSet ↾ $_:localSet) => enclosesChain x
  | _ => isChain s

private def arguments (s : Syntax) (step : Syntax → Build Value) : Build (Array Term) := do
  let mut xs := #[]
  for a in factors s do
    if let some t := atom? a then xs := xs.push t
    else xs := xs.push (← step a).term
  return xs

private def takeNamed (n : Names) (edge : Option Ident) (proof : Expr) : TacticM Unit := withMainContext do
  let ⟨D,h⟩ := n
  let some e := edge | return ← takeStandard D h proof
  let p ← Term.exprToSyntax proof
  evalTactic (← `(tactic| obtain_dep ⟨$D:ident, $h:ident, $e:ident⟩ := $p))

private def combine (s : Syntax) (dest : Option Names) (kind : MapKind) (viaArgs : Array Term)
    (xs : Array Term) : Build Value := do
  let opt := (← get).code
  let mut key := none
  if dest.isNone && viaArgs.isEmpty then
    let i ← currentIndex
    let mut vs := #[]
    for t in xs do
      let b ← withMainContext <| i.base t
      checkOwner i t b.m
      vs := vs.push (i.root b.src)
    if let some v := (← get).composites[(kind,vs)]? then
      modify fun c => {c with reused := c.reused+1}
      return v
    key := some vs
  let ns ← match dest with | some n => pure n | none => fresh
  let out := (← get).edge
  let main := (← get).target
  let edge ← if kind != .function then pure none else
    if main == ns.obj.getId then pure out else
    if dest.isSome then some <$> withMainContext (proofName ns.obj "e")
    else do pure (some (mkIdent (← mkFreshUserName `edge)))
  let p ← withRef s <| composeProof kind xs opt viaArgs
  takeNamed ns edge p
  let v ← withMainContext do
    let some d := (← getLCtx).findFromUserName? ns.obj.getId
      | throwErrorAt s "未能取得复合图"
    let h := (← getLCtx).findFromUserName? ns.prop.getId
    pure (Value.mk ns.obj d.toExpr true (h.map (·.toExpr)))
  if let some vs := key then
    modify fun c => {c with composites := c.composites.insert (kind,vs) v}
  return v

private partial def visit (s : Syntax) (dest : Option Names := none)
    (kind : MapKind := .function) : Build Value := do
  let leaf (t : Term) : Build Value := do
    let i ← currentIndex
    if let some n := dest then
      let e ← withMainContext <| i.read t
      return ← bindValue n.obj {term := t, key := e}
    let b ← withMainContext <| i.base t
    checkOwner i t b.m
    return {term := t, key := b.src}
  let direct (n : Names) (op : Op) (a : Term) (b : Option Term) : Build Value := do
    let c ← get
    withRef s <| materialize c n op a b
    withMainContext do
      let some d := (← getLCtx).findFromUserName? n.obj.getId | throwErrorAt s "未能读取局部对象"
      pure {term := n.obj, key := d.toExpr}
  let main := (← get).target
  let top := dest.filter fun n => n.obj.getId == main
  let one (op : Op) (a : Syntax) : Build Value := do
    if let some n := top then
      if let some t := atom? a then return ← direct n op t none
    node s dest op (← visit a none (if op == .inverse then .bijection else .function)) none
  let two (op : Op) (a b : Syntax) : Build Value := do
    if let some n := top then
      if let (some x, some y) := (atom? a, atom? b) then return ← direct n op x (some y)
    let x ← visit a
    let y ← visit b
    node s dest op x (some y)
  let chain (s : Syntax) (args : Array Term) : Build Value := do
    modify fun c => {c with chainArgs := #[]}
    let xs ← arguments s fun a => visit a none kind
    combine s dest kind args xs
  match s with
  | `(localSet| ($x:localSet via $args:term,*)) =>
    unless isChain x do throwErrorAt s "子式的 via 只用于指定复合映射各段的证据"
    unless (← get).chainArgs.isEmpty do throwErrorAt s "同一条复合只需指定一次 via"
    chain x args.getElems
  | `(localSet| $_:localSet ∘ $_:localSet) => chain s (← get).chainArgs
  | `(localSet| ($a:localSet ↦ $x:localSet ∈ $b:localSet)) =>
    let n ← match dest with | some n => pure n | none => fresh
    let A := (← visit a).term
    let X := (← visit x).term
    let B := (← visit b).term
    let rel ← `(witnessMap| $A:term ↦ $X:term ∈ $B:term)
    let I := (← get).code
    let proof ← withMainContext <| makeMap rel true I #[]
    let e ← withMainContext <| proofName n.obj "e"
    takeNamed n (some e) proof
    withMainContext do
      let some d := (← getLCtx).findFromUserName? n.obj.getId | throwErrorAt s "未能取得常值图"
      pure {term := n.obj, key := d.toExpr, fresh := true}
  | `(localSet| ($x:localSet as $d:ident)) =>
    if dest.isSome then throwErrorAt d "最外层已经由 letₛ 命名，请只在子式中使用 as"
    let h ← withMainContext do
      if main == d.getId || ((← getLCtx).findFromUserName? d.getId).isSome then
        throwErrorAt d "局部对象 {d} 已有同名声明，请换一个名字"
      proofName d
    visit x (some ⟨d,h⟩) kind
  | `(localSet| $t:ident) => leaf t
  | `(localSet| ⌜$t:term⌝ₛ) => leaf t
  | `(localSet| ($t:localSet)) => visit t dest kind
  | `(localSet| ($t:term)) => leaf t
  | `(localSet| 𝒫($t:localSet)) => one .pow t
  | `(localSet| ⋃$t:localSet) => one .sUnion t
  | `(localSet| {$x:localSet}) => one .single x
  | `(localSet| {$x:localSet,$y:localSet}) => two .pair x y
  | `(localSet| $x:localSet ∪ $y:localSet) =>
    if let `(localSet| {$v:localSet}) := y then two .insert x v else two .join x y
  | `(localSet| $x:localSet × $y:localSet) => two .prod x y
  | `(localSet| $x:localSet ×ₖ $y:localSet) => two .kprod x y
  | `(localSet| $x:localSet ⟶ $y:localSet) => two .space x y
  | `(localSet| $x:localSet ↾ $y:localSet) => two .restrict x y
  | `(localSet| invₛ($t:localSet)) => one .inverse t
  | `(localSet| $x:localSet ↪ $y:localSet) => two .incl x y
  | `(localSet| ranₛ($t:localSet)) => one .range t
  | `(localSet| succₛ($t:localSet)) => one .succ t
  | `(localSet| idₛ($t:localSet)) => one .identity t
  | `(localSet| ∅[$t:term]) => node s dest .empty (← modelValue t) none
  | `(localSet| ωₛ[$t:term]) => node s dest .omega (← modelValue t) none
  | _ => throwErrorAt s "无法解析集合构造"

/-! ## 真正的项

普通 Lean let 或定义右端只能读取上下文里已有的对象。解析时不增加新的存在消去，
也不利用外延性在两个不同的项之间任选其一。 -/
private structure Existing where
  model : Expr
  value : Expr
  proof? : Option Expr := none
  deriving Inhabited

private abbrev Table := Std.HashMap (Expr × Key × Option Expr) (Option Existing)

private def specs (i : Index) : Table := Id.run do
  let mut tab : Table := {}
  for d in i.sets do
    let t := d.type
    let some op := (match t.getAppFn.constName? with
      | some ``SetTheory.Structure.IsPowerSetOf => some Op.pow
      | some ``SetTheory.Structure.IsSingletonOf => some Op.single
      | some ``SetTheory.Structure.IsUnionOf => some Op.sUnion
      | some ``SetTheory.Structure.IsUnionOfTwo => some Op.join
      | some ``SetTheory.Structure.IsCartesianProduct => some Op.prod
      | some ``SetTheory.Structure.IsFunctionSpace => some Op.space
      | some ``SetTheory.Structure.IsRangeOf => some Op.range
      | _ => none) | continue
    let coded := op == .prod || op == .space || op == .range
    let a := t.getAppArgs
    let j := if coded then 3 else 1
    let record := Existing.mk a[0]! a[j]! (some d.val)
    let k := Key.mk op (i.root a[j+1]!) ((a[j+2]?).map i.root)
    let codes := if coded then #[none,some (i.root a[2]!)] else #[none]
    for code in codes do
      let key := (i.root record.model,k,code)
      match tab[key]? with
      | some (some old) =>
        if i.root old.value != i.root record.value then tab := tab.insert key none
      | none => tab := tab.insert key (some record)
      | _ => pure ()
  return tab

private partial def lookup (i : Index) (tab : Table) (code : Option Expr) (s : Syntax) :
    TacticM Existing := do
  if let some t := atom? s then
    let b ← i.base t
    return ⟨b.m,b.src,none⟩
  let need (op : Op) (a : Syntax) (b : Option Syntax := none) : TacticM Existing := do
    let x ← lookup i tab code a
    let y ← b.mapM (lookup i tab code)
    if let some z := y then
      unless ← i.agree x.model z.model do throwErrorAt s "集合项的两个操作数来自不同模型"
    let k := Key.mk op (i.root x.value) (y.map fun z => i.root z.value)
    let I := if op == .prod || op == .space || op == .range then code else none
    let some result := tab[(i.root x.model,k,I)]?
      | throwErrorAt s "未找到已命名的集合及其刻画。要从存在定理取见证，请在命题证明中使用 letₛ"
    let some obj := result | throwErrorAt s "有多个不同的匹配对象，请直接使用对象名或显式指定解释"
    return obj
  match s with
  | `(localSet| ($x:localSet)) => lookup i tab code x
  | `(localSet| 𝒫($a:localSet)) => need .pow a
  | `(localSet| ⋃$a:localSet) => need .sUnion a
  | `(localSet| {$a:localSet}) => need .single a
  | `(localSet| ranₛ($a:localSet)) => need .range a
  | `(localSet| $a:localSet ∪ $b:localSet) => need .join a (some b.raw)
  | `(localSet| $a:localSet × $b:localSet) => need .prod a (some b.raw)
  | `(localSet| $a:localSet ⟶ $b:localSet) => need .space a (some b.raw)
  | _ => throwErrorAt s "这种构造需要在命题内使用 letₛ"

private def existing (s : Syntax) (I : Option Term) : TacticM Existing := do
  let i ← indexCtx (← getLCtx) (← getRef)
  let code ← I.mapM fun t => do
    let v ← i.read t
    return i.root v
  lookup i (specs i) code s

syntax:max (name := knownSet) "⟪" localSet "⟫" (" using " term:max)? : term

@[term_elab knownSet] def elabKnown : Term.TermElab := fun stx expected? => do
  let `(⟪$s:localSet⟫ $[using $I:term]?) := stx | throwUnsupportedSyntax
  let type ← expected?.getDM mkFreshTypeMVar
  let g ← mkFreshExprSyntheticOpaqueMVar type
  let pending ← Tactic.run g.mvarId! do
    let obj ← existing s I
    let actual ← inferType obj.value
    unless ← isDefEq actual type do throwErrorAt s "已有对象类型为 {actual}，预期 {type}"
    unless ← g.mvarId!.checkedAssign obj.value do throwErrorAt s "已有对象不能在此处使用"
    replaceMainGoal []
  unless pending.isEmpty do throwErrorAt s "无法确定当前集合项"
  instantiateMVars g

declare_syntax_cat letBuild
syntax localSet : letBuild
syntax localSet " ↦ " localSet " ∈ " localSet : letBuild
syntax ident " ∈ " localSet " | " setFormula : letBuild
syntax ident " ∈ " localSet " ↦ " ident " | " setFormula : letBuild
syntax ident " ∈ " localSet " ↦ " ident " ∈ " localSet " | " setFormula : letBuild
syntax ident "," ident " ∈ " localSet " | " setFormula : letBuild
syntax "∀ " ident " ∈ " localSet ", " "∃ " ident " ∈ " ident ", " setFormula : letBuild

declare_syntax_cat letMethod
syntax "(" &"point" (" [" term,* "]")? (&" via " "[" term,* "]")? ")" : letMethod
syntax "(" &"via" "[" term,* "]" ")" : letMethod
declare_syntax_cat localBinding
syntax (letMethod)? ident " := " "⟪" letBuild "⟫" (" using " term:max)? (&" via " term,+)?
    (&" via₀ " term:max)? (&" with " ident ("," ident)?)? : localBinding

/-- 对原语支持的载体，直接以载体刻画做分离，避免引入不再需要的中间集合。 -/
private partial def canFuse (s : Syntax) : Bool := Id.run do
  match s with
  | `(localSet| ($x:localSet)) => return canFuse x
  | `(localSet| $_:localSet ∘ $_:localSet) | `(localSet| ($_:localSet via $_:term,*))
  | `(localSet| invₛ($_:localSet)) | `(localSet| $_:localSet ↪ $_:localSet)
  | `(localSet| ($_:localSet as $_:ident)) | `(localSet| ($_:term))
  | `(localSet| ($_:localSet ↦ $_:localSet ∈ $_:localSet))
  | `(localSet| $_:ident) | `(localSet| ⌜$_:term⌝ₛ)
  | `(localSet| succₛ($_:localSet)) | `(localSet| idₛ($_:localSet)) | `(localSet| ωₛ[$_:term])
  | `(localSet| ∅[$_:term]) | `(localSet| $_:localSet ↾ $_:localSet) => return false
  | _ => return true

/-- obtainₛ 与 letₛ 共用相同的括号规则、叶子构造、端点消歧和复合定理。 -/
def runComposition (s : TSyntax `localSet) (kind : MapKind) (I : Option Term)
    (args : Array Term) : TacticM Expr := withMainContext do
  let buildParts := arguments s fun a => visit a none kind
  let (xs,_) ← buildParts.run {target := .anonymous, code := I, via := none}
  composeProof kind xs I args

private def operand (s : Syntax) : Build Term := do
  if let some t := atom? s then return t
  return (← visit s).term

private def recipe (ns : Names) (edge : Ident) (s : Syntax) (mode : Option (TSyntax `letMethod)) : Build Unit := do
  let ⟨D,h⟩ := ns
  let I := (← get).code
  let v := (← get).via
  let limited := (← get).limited
  let noMode : TacticM Unit := do
    if mode.isSome then throwErrorAt s "只有带侧条件的构造才接受 point 或 via 列表"
  let side (make : TacticM Unit) (point : Bool) : TacticM Unit := do
    if let some a := v then throwErrorAt a "在 letₛ 后用 (via [...]) 指定侧条件的读法"
    match mode with
    | none => make
    | some m =>
      match m with
      | `(letMethod| (point $[[$ts:term,*]]? $[via [$vs:term,*]]?)) =>
        unless point do throwErrorAt m "逐点构造需要有界函数图"
        withEvidence make true (vs.map (·.getElems)) ((ts.map (·.getElems)).getD #[])
      | `(letMethod| (via [$vs:term,*])) => withEvidence make false (some vs.getElems)
      | _ => throwUnsupportedSyntax
  match s with
  | `(letBuild| $t:localSet) =>
    noMode
    if (atom? t).isNone && !(← isProp (← (← getMainGoal).getType)) then
      if v.isSome then throwErrorAt s "不能从模型公理中把存在见证消去到数据类型"
      let r ← existing t I
      discard <| bindValue D {term := D, key := r.value}
      if let some q := r.proof? then discard <| bindValue h {term := h, key := q}
    else
      discard <| visit t (some ns)
  | `(letBuild| $a:localSet ↦ $x:localSet ∈ $b:localSet) =>
    noMode
    modify fun c => {c with via := none}
    let A ← operand a
    let X ← operand x
    let B ← operand b
    let rel ← `(witnessMap| $A:term ↦ $X:term ∈ $B:term)
    let proof ← withMainContext <| makeMap rel true I v.toArray
    takeNamed ns (some edge) proof
  | `(letBuild| $x:ident ∈ $a:localSet | $p:setFormula) =>
    noMode
    if canFuse a && v.isNone then
      modify fun c => {c with cut := some (x,p.raw)}
      discard <| visit a (some ns)
    else
      modify fun c => {c with via := none}
      let A ← operand a
      runSep D h x A p v I limited
  | `(letBuild| $x:ident ∈ $a:localSet ↦ $y:ident ∈ $b:localSet | $p:setFormula) =>
    let A ← operand a
    let B ← operand b
    side (runGraph D h edge x y A (some B.raw) p I) true
  | `(letBuild| $x:ident ∈ $a:localSet ↦ $y:ident | $p:setFormula) =>
    let A ← operand a
    side (runImage D h x y A p I) false
  | `(letBuild| $x:ident,$y:ident ∈ $a:localSet | $p:setFormula) =>
    noMode
    if v.isSome then throwErrorAt s "关系构造请从局部上下文提供模型依据"
    let A ← operand a
    runGraph D h edge x y A none p I
  | `(letBuild| ∀ $x:ident ∈ $a:localSet, ∃ $y:ident ∈ $B:ident, $p:setFormula) =>
    unless D.getId == B.getId do throwErrorAt B "收集的目标应是 {D}"
    let A ← operand a
    side (runImage D h x y A p I true) false
  | _ => throwUnsupportedSyntax

private def build (b : TSyntax `localBinding) : TacticM Unit := withMainContext do
  let `(localBinding| $[$m:letMethod]? $D:ident := ⟪$s:letBuild⟫ $[using $I:term]?
    $[via $vs:term,*]? $[via₀ $z:term]? $[with $n:ident $[, $e:ident]?]?) := b
    | throwUnsupportedSyntax
  let args := (vs.map (·.getElems)).getD #[]
  let chain := match s with
    | `(letBuild| $t:localSet) => isChain t
    | _ => false
  let forward := match s with
    | `(letBuild| $t:localSet) => enclosesChain t
    | _ => false
  let v := if forward then none else args[0]?
  if z.isSome then
    unless args.isEmpty do throwErrorAt b "via 和 via₀ 不能同时给出"
    unless s.raw matches `(letBuild| $_:ident ∈ $_:localSet | $_:setFormula) do
      throwErrorAt s "via₀ 只用于有界分离"
  if !forward && args.size > 1 then
    unless args.size == 2 && (s.raw matches `(letBuild| ranₛ($_:localSet))) do
      throwErrorAt b "请按作用顺序为复合映射给出证据，取值域可给出函数性和定义域"
  if e.join.isSome && !chain then
    match s with
    | `(letBuild| $_:localSet ↦ $_:localSet ∈ $_:localSet)
    | `(letBuild| $_:ident ∈ $_:localSet ↦ $_:ident ∈ $_:localSet | $_:setFormula)
    | `(letBuild| $_:ident,$_:ident ∈ $_:localSet | $_:setFormula) => pure ()
    | _ => throwErrorAt b "只有函数图和二元关系有第二份证据"
  if let `(letBuild| $t:localSet) := s then
    if (atom? t).isSome && (n.isSome || v.isSome || I.isSome) then
      throwErrorAt s "直接绑定已有项时无需解释、存在依据或性质名"
  let h ← n.getDM (proofName D)
  let edge ← e.join.getDM (proofName D "e")
  if D.getId == h.getId then throwErrorAt h "请为对象和性质选择不同的名字"
  if e.join.isSome && (edge.getId == h.getId || edge.getId == D.getId) then
    throwErrorAt edge "逐点读法不能与对象或其性质同名"
  let (_,p) ← (recipe ⟨D,h⟩ edge s m).run
    {target := D.getId, code := I, via := z <|> v, limited := z.isSome, edge := some edge,
      extra := if forward then none else args[1]?, chainArgs := if forward then args else #[]}
  trace[witness.let] "缓存记录 {p.cache.size+p.composites.size}，沿用索引 {p.quick}，重复子式复用 {p.reused}"

elab "letₛ " b:localBinding : tactic => build b

/-- 带正文的局部构造。先在内层精化正文，只有实际依赖新对象或证据时才保留消去。
内层产生的值不能作为无来源的数据逃逸到外层。 -/
syntax (name := letIn) "letₛ " localBinding " in " term : term
@[term_elab letIn] def elabLetIn : Term.TermElab := fun stx expected? => do
  let `(letₛ $b:localBinding in $body:term) := stx | throwUnsupportedSyntax
  let expected ← match expected? with
    | some t => pure t
    | none => do
      if let `(localBinding| $_:ident := ⟪$x:localSet⟫) := b then
        if (atom? x).isSome then
          mkFreshTypeMVar
        else mkFreshExprMVar (mkSort .zero)
      else mkFreshExprMVar (mkSort .zero)
  let outside ← getLCtx
  let g ← mkFreshExprSyntheticOpaqueMVar expected
  let result ← mkFreshExprSyntheticOpaqueMVar expected
  let pending ← Tactic.run g.mvarId! do
    build b
    let [last] ← getGoals | throwErrorAt b "还有未解决的构造条件，请在 by 证明中用 letₛ 和 case 逐个给出"
    last.withContext do
      let p ← instantiateMVars (← Tactic.elabTermEnsuringType body expected)
      unless ← last.checkedAssign p do throwErrorAt body "正文的证明与预期目标不匹配"
      if !p.hasExprMVar && !(p.find? fun e => e.isFVar && !outside.contains e.fvarId!).isSome then
        result.mvarId!.assign p
    replaceMainGoal []
  unless pending.isEmpty do throwErrorAt stx "局部构造仍有未解决的目标"
  if ← result.mvarId!.isAssigned then
    trace[witness.let] "正文不依赖局部构造，去除整段消去"
  else
    result.mvarId!.assign g
  instantiateMVars result

end YesMetaZFC.SetTheory.LetWitness
