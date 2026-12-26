import YesMetaZFC.Tactic.Shallow.Plan
import YesMetaZFCMathlib.Family
import YesMetaZFCMathlib.Order
import YesMetaZFCMathlib.Members
import YesMetaZFCMathlib.Equiv
import YesMetaZFCMathlib.Algebra
import YesMetaZFCMathlib.Collection
import YesMetaZFCMathlib.Query
import YesMetaZFCMathlib.Pointwise

/-! # 从定理类型提取参数和内部构造

按变元身份编列，不用定理名匹配模板。每个运算只引用前面已经建立的坐标。
蕴含前提保留在原生定理的参数序中，用于最后一次直接应用。
-/

namespace YesMetaZFC.Tactic.Shallow
open Lean Meta SetTheory.Shallow

private def algebra? (n : Name) : Option Algebra :=
  match n with
  | ``Mul => some {build := ``mulInst}
  | ``Add => some {build := ``addInst}
  | ``Semigroup => some {build := ``semigroup, assoc := true}
  | ``AddSemigroup => some {build := ``addSemigroup, assoc := true}
  | ``CommMagma => some {build := ``commMagma, comm := true}
  | ``AddCommMagma => some {build := ``addCommMagma, comm := true}
  | ``CommSemigroup => some {build := ``commSemigroup, assoc := true, comm := true}
  | ``AddCommSemigroup => some {build := ``addCommSemigroup, assoc := true, comm := true}
  | ``MulOneClass => some {build := ``mulOne, unit := true}
  | ``AddZeroClass => some {build := ``addZero, unit := true}
  | ``Monoid => some {build := ``monoid, assoc := true, unit := true}
  | ``AddMonoid => some {build := ``addMonoid, assoc := true, unit := true}
  | ``CommMonoid => some {build := ``commMonoid, assoc := true, comm := true, unit := true}
  | ``AddCommMonoid => some {build := ``addCommMonoid, assoc := true, comm := true, unit := true}
  | ``Group => some {build := ``groupInst, assoc := true, unit := true, inv := true}
  | ``AddGroup => some {build := ``addGroupInst, assoc := true, unit := true, inv := true}
  | ``CommGroup => some {build := ``commGroup, assoc := true, comm := true, unit := true, inv := true}
  | ``AddCommGroup => some {build := ``addCommGroup, assoc := true, comm := true, unit := true, inv := true}
  | _ => none

/-- 下游为自己的非递归缩写选择展开入口。只影响本编译器的表达式读取。 -/
initialize unfoldAttr : TagAttribute ←
  registerTagAttribute `shallow_unfold "在浅反射时展开这一定义" (fun n => do
    let .defnInfo _ ← getConstInfo n | throwError "shallow_unfold 只适用于带正文的定义")

private def abbreviation? (e : Expr) : MetaM (Option Expr) := do
  let some n := e.getAppFn.constName? | return none
  unless unfoldAttr.hasTag (← getEnv) n do return none
  unfoldDefinition? e

private structure ParseState where
  nodes : Array Node := #[]
  bound : FVarIdMap Nat := {}
  families : FVarIdMap Nat := {}
  bits : FVarIdMap (Nat × Nat) := {}
  unique : Array (Nat × Expr) := #[]
  demand : Basis := .ext
  internal : Nat := 0

private abbrev ParserM := StateT ParseState MetaM

private def nested {α : Type} (x : ParserM α) : ParserM α := fun s => withIncRecDepth (x.run s)

private def record (n : Node) : ParserM Nat := do
  let s ← get
  if ![Op.bound, .input, .reuse].contains n.op then
    if ![Op.dependent, .boundProduct].contains n.op && n.deps.any (fun i => [Op.bound, .dependent, .boundProduct].contains s.nodes[i]!.op) then
      throwError "依赖绑定变量的集合或图尚未提供内部构造，不能把见证移出量词"
    if let some i := s.nodes.idxOf? n then return i
  modify fun s => {s with nodes := s.nodes.push n}
  return s.nodes.size

private def bound? (e : Expr) : ParserM (Option Nat) := do
  if !e.isFVar then return none
  return (← get).bound.get? e.fvarId!

private def carrier? (e : Expr) : ParserM (Option Nat) := do
  let some i ← bound? e | return none
  if (← get).nodes[i]!.sort == .carrier then return some i
  return none

private def carrier (e : Expr) : ParserM Nat := do
  let some i ← carrier? e | throwError "缺少载体读法 {e}。固定类型或外部幂集不能自动当作内部集合"
  return i

private def shape (t : Expr) : ParserM SortOf := do
  let t := t.consumeMData
  if t.isSort && !t.isProp then return .carrier
  if t.isConstOf ``Nat then
    throwError "固定的 Nat 参数只遍历宿主自然数，不能替代模型内部的 ω"
  if t.isAppOf `Fintype then throwError "外部有限性需要单独的标准性证据"
  if t.getAppNumArgs == 1 then
    if let some alg := algebra? (t.getAppFn.constName?.getD .anonymous) then
      return .algebra (← carrier t.appArg!) alg
  if t.isAppOfArity ``Function.Embedding 2 then
    return .emb (← carrier t.appFn!.appArg!) (← carrier t.appArg!)
  if t.isAppOfArity ``Equiv 2 then
    return .equiv (← carrier t.appFn!.appArg!) (← carrier t.appArg!)
  if t.isAppOfArity ``LE 1 then return .le (← carrier t.appArg!)
  if t.isAppOfArity ``OrderHom 4 || t.isAppOfArity ``OrderEmbedding 4 || t.isAppOfArity ``OrderIso 4 then
    let kind := if t.isAppOf ``OrderHom then Arrow.hom else
      if t.isAppOf ``OrderIso then .iso else .embedding
    return .orderMap (← carrier t.getAppArgs[0]!) (← carrier t.getAppArgs[1]!) kind
  if t.isAppOfArity ``Preorder 1 then return .pre (← carrier t.appArg!)
  if t.isAppOfArity ``PartialOrder 1 then return .part (← carrier t.appArg!)
  if t.isAppOfArity ``Set 1 then
    if t.appArg!.isAppOf ``Set then return .collection (← carrier t.appArg!.appArg!) none
    if t.appArg!.isForall then
      return .collection (← carrier t.appArg!.bindingDomain!) (some (← carrier t.appArg!.bindingBody!))
    return .set (← carrier t.appArg!)
  if let some i ← carrier? t then return .point i
  if t.isForall && !t.bindingBody!.hasLooseBVars then
    if t.bindingBody!.isForall && t.bindingDomain! == t.bindingBody!.bindingDomain! &&
        t.bindingDomain! == t.bindingBody!.bindingBody! then
      return .algebra (← carrier t.bindingDomain!) {build := ``binary}
    if t.bindingBody!.isForall && t.bindingBody!.bindingBody!.isProp then
      return .rel (← carrier t.bindingDomain!) (← carrier t.bindingBody!.bindingDomain!)
    if t.bindingBody!.isProp && t.bindingDomain!.isAppOfArity ``Set 1 then
      return .query (← carrier t.bindingDomain!.appArg!) none
    if t.bindingBody!.isProp then return .set (← carrier t.bindingDomain!)
    return .map (← carrier t.bindingDomain!) (← carrier t.bindingBody!)
  throwError "尚无参数读法 {t}。需要类型参数、载体元素、集合或载体间的函数"

private def node (i : Nat) : ParserM Node := return (← get).nodes[i]!

private def setCarrier (i : Nat) : ParserM Nat := do
  let .set a := (← node i).sort | throwError "此处要求集合"
  return a

private def ends (i : Nat) : ParserM (Nat × Nat) := do
  match (← node i).sort with
  | .map a b | .emb a b | .equiv a b | .orderMap a b _ => return (a,b)
  | _ => throwError "此处要求函数"

private def comp (g f : Nat) : ParserM Nat := do
  let (a,b) ← ends f
  let (b',c) ← ends g
  unless b == b' do throwError "函数复合的中间载体不一致"
  record ⟨.map a c, .comp, #[g, f]⟩

private def binarySet (op : Op) (x y : Nat) : ParserM Nat := do
  let t := (← node x).sort
  unless t == (← node y).sort do throwError "集合运算的两个载体不一致"
  match t with
  | .set _ => pure ()
  | .family _ =>
    unless op == .inter || op == .union do throwError "此运算不保持集合族的向下封闭性"
  | _ => throwError "此处要求集合或已解释的集合族"
  record ⟨t, op, #[x,y]⟩

/-- 沿投影链找到声明中实际出现的结构。两个同底集运算不按类型合并。 -/
private partial def algebraId (e : Expr) : ParserM Nat := do
  if let some i ← bound? e then
    if let .algebra .. := (← node i).sort then return i
  if e.isApp then return ← algebraId e.appArg!
  throwError "未找到原生运算对应的结构参数 {e}"

private def applyMap (f x : Nat) : ParserM Nat := do
  let (a,b) ← ends f
  unless (← node x).sort == .point a do throwError "函数实参越出定义域"
  let op := if (← node f).op == .bound || [Op.bound, .dependent, .boundProduct].contains (← node x).op then Op.dependent else Op.value
  record ⟨.point b, op, #[f,x]⟩

private def multiply (f x y : Nat) : ParserM Nat := do
  let .algebra a _ := (← node f).sort | throwError "需要二元运算"
  let u ← node x
  let v ← node y
  unless u.sort == .point a && v.sort == .point a do throwError "二元运算的实参不在指定载体中"
  let localOps := [Op.bound,.dependent,.boundProduct]
  let op := if localOps.contains u.op || localOps.contains v.op then Op.boundProduct else Op.product
  record ⟨.point a, op, #[f,x,y]⟩

private def special (i slot : Nat) : ParserM Nat := do
  let some x := (← node i).deps[slot]? | throwError "原结构没有所需的单位元或逆映射"
  return x

private partial def readTerm (e : Expr) : ParserM Nat := nested do
  let e := e.consumeMData.headBeta.consumeMData
  if let some u ← abbreviation? e then return ← readTerm u
  if let some i ← bound? e then return i
  let name := e.getAppFn.constName?.getD .anonymous
  if [``One.one, ``Zero.zero, ``OfNat.ofNat].contains name && e.isApp then
    return ← special (← algebraId e.appArg!) 0
  if [``Inv.inv, ``Neg.neg].contains name && e.getAppNumArgs >= 2 then
    let f ← algebraId e.appFn!.appArg!
    return ← applyMap (← special f 1) (← readTerm e.appArg!)
  if [``HMul.hMul, ``HAdd.hAdd, ``Mul.mul, ``Add.add, ``HDiv.hDiv, ``HSub.hSub, ``Div.div, ``Sub.sub].contains name &&
      e.getAppNumArgs >= 3 then
    let f ← algebraId e.appFn!.appFn!.appArg!
    let x ← readTerm e.appFn!.appArg!
    let y ← readTerm e.appArg!
    if [``HDiv.hDiv, ``HSub.hSub, ``Div.div, ``Sub.sub].contains name then
      return ← multiply f x (← applyMap (← special f 1) y)
    return ← multiply f x y
  if e.getAppNumArgs == 2 && e.getAppFn.isFVar then
    let f ← algebraId e.getAppFn
    return ← multiply f (← readTerm e.appFn!.appArg!) (← readTerm e.appArg!)
  if e.isAppOfArity ``id 1 || (e.isLambda && e.bindingBody! == .bvar 0) then
    let a ← carrier (if e.isLambda then e.bindingDomain! else e.appArg!)
    return ← record ⟨.map a a, .identity, #[]⟩
  if (e.isLambda && !e.bindingBody!.hasLooseBVars) || e.isAppOfArity ``Function.const 3 then
    let a ← carrier (if e.isLambda then e.bindingDomain! else e.appFn!.appArg!)
    let x ← readTerm (if e.isLambda then e.bindingBody! else e.appArg!)
    let .point b := (← node x).sort | throwError "常值函数的值必须是模型元素"
    return ← record ⟨.map a b, .constant, #[x]⟩
  if e.isAppOfArity ``Insert.insert 5 || e.isAppOfArity ``Set.insert 3 then
    let x ← readTerm e.appFn!.appArg!
    let .point a := (← node x).sort | throwError "插入项必须是载体元素"
    let s ← record ⟨.set a,.singleton,#[x]⟩
    return ← binarySet .union s (← readTerm e.appArg!)
  if e.isAppOfArity ``DFunLike.coe 5 || e.isAppOfArity ``Equiv.toFun 3 ||
      e.isAppOfArity ``Function.Embedding.toFun 3 || e.isAppOfArity ``Equiv.toEmbedding 3 then
    return ← readTerm e.appArg!
  if e.isAppOfArity ``OrderIso.symm 5 || e.isAppOfArity ``Equiv.symm 3 || e.isAppOfArity ``Equiv.invFun 3 then
    let i ← readTerm e.appArg!
    let n ← node i
    if n.op == .inverse then return n.deps[0]!
    match n.sort with
    | .equiv a b | .orderMap a b .iso => return ← record ⟨.map b a, .inverse, #[i]⟩
    | _ => throwError "需要原双射的证据"
  if e.isAppOf ``Set.sUnion || e.isAppOf ``Set.sInter then
    let i ← readTerm e.appArg!
    let .collection a none := (← node i).sort | throwError "需要给定的内部子集族"
    return ← record ⟨.set a,if e.isAppOf ``Set.sUnion then .join else .meet,#[i]⟩
  if e.isAppOfArity ``Set.seq 4 then
    let i ← readTerm e.appFn!.appArg!
    let .collection _ (some b) := (← node i).sort | throwError "需要给定的内部函数图族"
    return ← record ⟨.set b,.seq,#[i,← readTerm e.appArg!]⟩
  if e.isAppOfArity ``Set.powerset 2 then
    let i ← readTerm e.appArg!
    return ← record ⟨.family (← setCarrier i), .power, #[i]⟩
  if e.isAppOfArity ``Set.univ 1 then
    if e.appArg!.isAppOfArity ``Set 1 then
      return ← record ⟨.family (← carrier e.appArg!.appArg!), .wholeFamily, #[]⟩
    return ← record ⟨.set (← carrier e.appArg!), .univ, #[]⟩
  if e.isAppOfArity ``EmptyCollection.emptyCollection 2 then
    let t ← inferType e
    if t.isAppOfArity ``Set 1 && t.appArg!.isAppOfArity ``Set 1 then
      return ← record ⟨.family (← carrier t.appArg!.appArg!), .empty, #[]⟩
    return ← record ⟨← shape t, .empty, #[]⟩
  if e.isAppOfArity ``Singleton.singleton 4 then
    let i ← readTerm e.appArg!
    if let .set a := (← node i).sort then
      unless (← node i).op == .empty do throwError "单元素族只支持以空集为成员的情形"
      return ← record ⟨.family a, .singleton, #[i]⟩
    return ← record ⟨← shape (← inferType e), .singleton, #[i]⟩
  if e.isAppOfArity ``Set.range 3 then
    let f ← readTerm e.appArg!
    return ← record ⟨.set (← ends f).2, .range, #[f]⟩
  if e.isAppOf ``Compl.compl || e.isAppOf ``Set.compl then
    let x ← readTerm e.appArg!
    return ← record ⟨.set (← setCarrier x), .compl, #[x]⟩
  if e.getAppNumArgs >= 2 then
    let x := e.appFn!.appArg!
    let y := e.appArg!
    if e.isAppOf ``Min.min || e.isAppOf ``Set.inter || e.isAppOf ``Inter.inter then
      return ← binarySet .inter (← readTerm x) (← readTerm y)
    if e.isAppOf ``Max.max || e.isAppOf ``Set.union || e.isAppOf ``Union.union then
      return ← binarySet .union (← readTerm x) (← readTerm y)
    if e.isAppOf ``SDiff.sdiff then return ← binarySet .diff (← readTerm x) (← readTerm y)
    if e.isAppOfArity ``OrderIso.trans 8 || e.isAppOfArity ``RelEmbedding.trans 8 then
      return ← comp (← readTerm y) (← readTerm x)
    if e.isAppOfArity ``OrderHom.comp 8 then return ← comp (← readTerm x) (← readTerm y)
    if e.isAppOfArity ``Equiv.trans 5 || e.isAppOfArity ``Function.Embedding.trans 5 then
      return ← comp (← readTerm y) (← readTerm x)
    if e.isAppOfArity ``Function.comp 5 then return ← comp (← readTerm x) (← readTerm y)
    if e.isAppOf ``Set.image || e.isAppOf ``Set.preimage then
      let f ← readTerm x
      let s ← readTerm y
      let (a,b) ← ends f
      let forward := e.isAppOf ``Set.image
      unless (← setCarrier s) == (if forward then a else b) do throwError "像或逆像的载体不一致"
      return ← record ⟨.set (if forward then b else a), if forward then .image else .preimage, #[f,s]⟩
  if e.isLambda then
    let b := e.bindingBody!.consumeMData
    if b.isApp && b.appArg!.isApp && b.appArg!.appArg! == .bvar 0 &&
        !b.appFn!.hasLooseBVars && !b.appArg!.appFn!.hasLooseBVars then
      return ← comp (← readTerm b.appFn!) (← readTerm b.appArg!.appFn!)
  if e.isApp && (e.getAppFn.isFVar || e.isAppOf ``Function.comp || e.isAppOf ``DFunLike.coe ||
      e.isAppOf ``Equiv.toFun || e.isAppOf ``Equiv.invFun || e.isAppOf ``Function.Embedding.toFun) then
    let f ← readTerm e.appFn!
    let x ← readTerm e.appArg!
    return ← applyMap f x
  throwError "未登记的集合或函数表达式 {e}"

private partial def orderId (e : Expr) : ParserM Nat := do
  if let some i ← bound? e then
    match (← node i).sort with
    | .pre _ | .part _ | .le _ => return i
    | _ => failure
  if e.isAppOf ``Preorder.toLE || e.isAppOf ``Preorder.toLT || e.isAppOf ``PartialOrder.toPreorder then
    return ← orderId e.appArg!
  throwError "找不到比较关系对应的预序或偏序参数 {e}"

private def requireTheory (b : Basis) : ParserM Unit :=
  modify fun s => {s with
    demand := if s.demand.level < b.level then b else s.demand,
    internal := s.internal + 1}

/-- 按存在式的形状选择内部实现。保持子集上、下界的方向，要求每处使用同一个函数。 -/
private def selection (w body : Expr) : ParserM Claim := do
  let make (pred sat rule : Name) (choice : Bool) (ids args : Array Nat) := do
    requireTheory (if choice then .zfc else .kp)
    return Claim.selected pred sat rule choice ids args
  let inv (e : Expr) (n : Name) := e.isAppOf n && e.appFn!.appArg! == w
  let (c,d) := body.and?.getD (body,body)
  if inv c ``Function.LeftInverse || inv c ``Function.RightInverse then
    let f ← readTerm c.appArg!
    let (a,b) ← ends f
    let args := #[f,a,b]
    if inv c ``Function.LeftInverse && inv d ``Function.RightInverse && c.appArg! == d.appArg! then
      return ← make ``HasInverse_d ``has_inverse_sat_l ``inverse_iff_l false args #[f]
    unless c == body do throwError "缺少复合逆映射的读法"
    if inv c ``Function.LeftInverse then return ← make ``HasLeft_d ``has_left_sat_l ``left_iff_l false args #[f]
    return ← make ``HasRight_d ``has_right_sat_l ``right_iff_l true args #[f]
  let ty ← inferType w
  unless ty.isAppOf ``Set do
    throwError "无法内化 {body} 的见证。需要显式可读的构造、逆映射、逐点规格或已给定的内部族"
  let mut p := body
  let mut lower := #[]
  let mut upper := #[]
  for _ in [:2] do
    let some (h,q) := p.and? | break
    unless h.isAppOf ``HasSubset.Subset || h.isAppOf ``Set.Subset || h.isAppOf ``LE.le do break
    if h.appArg! == w && lower.isEmpty && upper.isEmpty then lower := #[← readTerm h.appFn!.appArg!]
    else if h.appFn!.appArg! == w && upper.isEmpty then upper := #[← readTerm h.appArg!]
    else break
    p := q
  let (l,r) := p.and?.getD (p,p)
  let swapped := l.isAppOf ``Set.InjOn
  let (e,i) := if swapped then (r,l) else (l,r)
  let bij := p.isAppOf ``Set.BijOn && p.appFn!.appArg! == w
  let (g,t) ← if bij then pure (p.appFn!.appFn!.appArg!,p.appArg!) else do
    let some (_,im,t) := e.eq? | throwError "无法从 {body} 重建子集。可读取显式集合项、逐点成员条件、像集覆盖或双射代表集"
    unless im.isAppOf ``Set.image && im.appArg! == w do throwError "需要见证的正像"
    if e != p && !(i.isAppOf ``Set.InjOn && i.appArg! == w && i.appFn!.appArg! == im.appFn!.appArg!) then
      throwError "需要同一函数在见证上的单射性"
    pure (im.appFn!.appArg!,t)
  let f ← readTerm g
  let a := (← ends f).1
  let y ← readTerm t
  let args := #[f] ++ lower ++ upper ++ #[y]
  let ids := #[f] ++ lower ++ #[upper[0]?.getD a, y]
  if !lower.isEmpty then
    let rule ← if bij then pure (if upper.isEmpty then ``extend_univ_iff_l else ``extend_bij_iff_l)
      else if !upper.isEmpty && !swapped && e != p then pure ``extending_iff_l
      else throwError "缺少带下界的代表集构造"
    return ← make ``Extending_d ``extending_sat_l rule true ids args
  if !bij && e == p then
    return ← make ``Covers_d ``covers_sat_l (if upper.isEmpty then ``image_iff_l else ``covers_iff_l) false ids args
  if upper.isEmpty && (bij || swapped) then throwError "缺少无上界的代表集读法"
  let rule := if upper.isEmpty then ``image_inj_iff_l else if bij then ``subset_bij_iff_l
    else if swapped then ``subset_inj_iff_l else ``transversal_iff_l
  make ``Transversal_d ``transversal_sat_l rule true ids args

private def submap? (w body : Expr) : ParserM (Option Claim) := do
  let nested := body.isAppOfArity ``Exists 2
  let ty ← if nested then pure body.appFn!.appArg! else inferType w
  unless ty.isForall && ty.bindingDomain!.isAppOf ``Set.Elem && ty.bindingBody!.isAppOf ``Set.Elem do
    return none
  let s := ty.bindingDomain!.appArg!
  let u := ty.bindingBody!.appArg!
  withLocalDeclD `g ty fun g₀ => do
    let g := if nested then g₀ else w
    let (t,eq) ← if nested then do
      let some (h,q) := (mkApp body.appArg! g).headBeta.and? | throwError "需要陪域下界"
      let some (onto,e) := q.and? | throwError "需要子类型上的满射"
      unless (h.isAppOf ``LE.le || h.isAppOf ``HasSubset.Subset) && h.appArg! == w && u == w &&
        onto.isAppOf ``Function.Surjective && onto.appArg! == g do throwError "子类型的陪域或满射约束不符"
      pure (h.appFn!.appArg!,e)
    else pure (u,body)
    unless eq.isForall do throwError "缺少子类型上的逐点相等条件"
    let some (_,l,r) := eq.bindingBody!.eq? | throwError "需要原图的限制"
    unless l.isApp && l.appArg!.isAppOf ``Subtype.val && l.appArg!.appArg! == .bvar 0 &&
        r.isAppOf ``Subtype.val && r.appArg! == mkApp g (.bvar 0) do throwError "需要原图与子类型值一致"
    let ids := #[← readTerm l.appFn!,← readTerm s,← readTerm t]
    requireTheory .kp
    if nested then
      modify fun z => {z with internal := z.internal + 1}
      return some (.selected ``OntoSubmap_d ``onto_submap_sat_l ``onto_submap_iff_l false ids ids)
    return some (.selected ``Submap_d ``submap_sat_l ``submap_iff_l false ids ids)

private def query? (all : Bool) (w body : Expr) : ParserM (Option Claim) := do
  let mut expr := body
  let mut bound := none
  let test := if !all then body.and? else if body.isForall && !body.bindingBody!.hasLooseBVars then
    some (body.bindingDomain!,body.bindingBody!) else none
  if let some (h,r) := test then
    if (h.isAppOf ``HasSubset.Subset || h.isAppOf ``Set.Subset || h.isAppOf ``LE.le) && h.appFn!.appArg! == w then
      expr := r
      bound := some h.appArg!
  unless expr.isApp do return none
  let some p ← bound? expr.appFn! | return none
  let n ← node p
  let .query a mode := n.sort | return none
  if mode.isSome && mode != some all then
    throwError "同一个集合谓词不能同时按存在和全称两种方式延拓到外部子集"
  modify fun s => {s with nodes := s.nodes.set! p {n with sort := .query a (some all)}}
  let x ← record ⟨.set a,.bound,#[]⟩
  let t := expr.appArg!
  let h ← bound.mapM readTerm
  if t == w then
    let some s := h | throwError "集合谓词需要子集界"
    if !all then requireTheory .ext
    return some (.query all x p (some s) none)
  unless t.isAppOf ``Set.image && t.appArg! == w do throwError "这里仅支持子集或它的正像"
  requireTheory .kp
  return some (.query all x p h (some (← readTerm t.appFn!.appArg!)))

private def bindAs (x : Expr) (a : Nat) : ParserM Nat := do
  let i ← record ⟨.point a,.bound,#[]⟩
  modify fun s => {s with bound := s.bound.insert x.fvarId! i}
  return i

private def bindPoint (x : Expr) : ParserM Nat := do bindAs x (← carrier (← inferType x))

private def family? (t : Expr) : ParserM (Option Nat) := do
  if t.isApp && t.appFn!.isFVar then return (← get).families.get? t.appFn!.fvarId!
  return none

private def familyEnds (d : Nat) : ParserM (Nat × Nat) := do
  let .rel a b := (← node d).sort | throwError "依赖族缺少纤维关系"
  return (a,b)

private def fiberTest (p : Claim) (x y : Nat) : ParserM Nat := do
  if let .edge r i j := p then
    if i == x && j == y then return r
  throwError "依赖纤维需要给定的逐点关系"

/-- 只为可直接交给有界分离的原子降档，最终的 Δ₀ 证据仍由对象语法检查。 -/
private def boundedBody : Claim → Bool
  | .bit .. | .mem .. | .eq .. | .edge .. | .sub .. => true
  | .neg p | .quant _ _ p | .packed _ _ p => boundedBody p
  | .conj p q | .disjunction p q | .imp p q | .iff p q | .propEq p q => boundedBody p && boundedBody q
  | _ => false

private def separation (q : Claim) : ParserM Unit := do
  let binary := (← get).nodes.any (·.op == .boundProduct)
  requireTheory (if boundedBody q && !binary then .kp else .zf)

/-- 消去逐点规格中的待求函数。禁止把函数本身或其他输入处的值作为参数偷渡出去。 -/
private def pointwise (parse : Expr → ParserM Claim) (w body : Expr) : ParserM Claim := do
  let ty ← inferType w
  if ty.isForall && body.isForall then
    if let some d ← family? ty.bindingBody! then
      let (a,b) ← familyEnds d
      return ← withLocalDeclD `x ty.bindingDomain! fun x =>
        withLocalDeclD `y (ty.bindingBody!.instantiate1 x) fun y => do
          let w₀ ← record ⟨.map a b,.bound,#[]⟩
          let i ← bindAs x a
          let j ← bindAs y b
          let q ← parse ((body.bindingBody!.instantiate1 x).replace fun e => if e == mkApp w x then some y else none)
          let r ← fiberTest q i j
          requireTheory .zfc
          return .post ``section_l #[d,r] (.fiber w₀ i (some j) .choose (.conj (.edge d i j) q))
  let sort ← shape ty
  let j ← record ⟨sort,.bound,#[]⟩
  if let .set _ := sort then
    unless body.isForall do throwError "需要逐点集合条件"
    return ← withLocalDeclD `x body.bindingDomain! fun x => do
      withLocalDeclD `truth (mkSort .zero) fun t => do
        let r := (body.bindingBody!.instantiate1 x).replace fun e =>
          if e == mkApp w x || (e.getAppNumArgs >= 2 && e.isAppOf ``Membership.mem && e.appFn!.appArg! == w && e.appArg! == x)
          then some t else none
        if r.containsFVar w.fvarId! then throwError "逐点条件不能询问待构造集合中其他元素的成员资格"
        let i ← bindPoint x
        modify fun s => {s with bits := s.bits.insert t.fvarId! (i,j)}
        let q ← parse r
        separation q
        return .fiber j i none (if ty.isForall then .predicate else .separate) q
  let .map .. := sort | throwError "需要集合或函数见证"
  withLocalDeclD `x ty.bindingDomain! fun x =>
    withLocalDeclD `y ty.bindingBody! fun y => do
      let a ← bindPoint x
      let b ← bindPoint y
      if let some (_,f,c) := body.eq? then
        if c.isAppOf ``Function.comp && c.appArg! == w then
          let g := c.appFn!.appArg!
          let rel ← mkEq (mkApp f x) (mkApp g y)
          requireTheory .zfc
          return .post ``factor_l #[← readTerm f,← readTerm g] (.fiber j a (some b) .choose (← parse rel))
        if c.isAppOf ``Function.comp && c.appFn!.appArg! == w then
          let h := c.appArg!
          let t ← whnf (← inferType h)
          let q ← withLocalDeclD `a t.bindingDomain! fun i => do
            let p ← mkArrow (← mkEq (mkApp h i) x) (← mkEq (mkApp f i) y)
            mkForallFVars #[i] p
          let l ← readTerm f
          let r ← readTerm h
          let cond ← parse q
          separation cond
          return .post ``descend_l #[l,r] (.fiber j a (some b) (.descend l r) cond)
      let (inv,p) := match body.and? with
        | some (h,p) => (h.isAppOf ``Function.Involutive && h.appArg! == w,p)
        | none => (false,body)
      let (equation,parts) := if let some (_,l,r) := p.eq? then
          (true,some (mkApp2 l x y,(mkApp2 r x y).headBeta))
        else if p.isForall && p.bindingBody!.isForall then
          (false,(p.bindingBody!.bindingBody!.instantiateRev #[x,y]).consumeMData.iff?)
        else (false,none)
      if let some (rel,res) := parts then
        if let some (_,out,rhs) := res.eq? then
          if out == mkApp w x && rhs == y && (p == body || inv) && !rel.containsFVar w.fvarId! then
            let q ← parse rel
            let graph := Claim.fiber j a (some b) .graph q
            if let .edge r i k := q then
              if i == a && k == b then
                requireTheory .pair
                if inv then
                  let symm := Claim.quant true a (.quant true b (.imp q (.edge r b a)))
                  return .post (if equation then ``symm_graph_eq_l else ``symm_graph_l) #[r] (.conj graph symm)
                if equation then return .post ``graph_eq_l #[r] graph
                return graph
            if inv || equation then throwError "此处需要已知的关系图"
            separation q
            return graph
      unless body.isForall && body.bindingDomain! == ty.bindingDomain! do
        throwError "需要逐点函数规格或复合分解"
      let r := (body.bindingBody!.instantiate1 x).replace fun e => if e == mkApp w x then some y else none
      if r.containsFVar w.fvarId! then throwError "函数见证只允许在当前输入处求值"
      let q ← parse r
      let mut method := Method.choose
      if let some (_,l,h) := r.eq? then
        if l == y && !h.containsFVar y.fvarId! then method := .output
        if h == y && !l.containsFVar y.fvarId! then method := .input
      for (index,t) in (← get).unique do
        if t.bindingDomain! != ty.bindingDomain! then continue
        let e := t.bindingBody!.instantiate1 x
        if e.appFn!.appArg! == ty.bindingBody! && (← isDefEq (mkApp e.appArg! y) r) then
          method := .unique index
          break
      if method == .choose then requireTheory .zfc
      else if let .edge _ i k := q then
        if i == a && k == b then requireTheory .pair else separation q
      else separation q
      return .fiber j a (some b) method q

private partial def readClaim (e : Expr) : ParserM Claim := nested do
  let e := e.consumeMData.headBeta.consumeMData
  if e.isFVar then
    if let some (i,j) := (← get).bits.get? e.fvarId! then return .bit i j
  if let some u ← abbreviation? e then return ← readClaim u
  if e.isAppOf `Finite || e.isAppOf `Set.Finite || e.isAppOf ``WellFounded then
    throwError "不能从内部有限性或良基性直接得到外部性质 {e}"
  if let some p := e.not? then return .neg (← readClaim p)
  if let some (p,q) := e.iff? then return .iff (← readClaim p) (← readClaim q)
  if let some (p,q) := e.and? then return .conj (← readClaim p) (← readClaim q)
  if e.isAppOfArity ``Or 2 then return .disjunction (← readClaim e.appFn!.appArg!) (← readClaim e.appArg!)
  if let .forallE _ a b _ := e then
    if !b.hasLooseBVars && (← isProp a) then return .imp (← readClaim a) (← readClaim b)
  if e.isAppOf ``Function.FactorsThrough || e.isAppOf ``ExistsUnique || e.isAppOf ``Function.Involutive || e.isAppOf ``Function.HasLeftInverse || e.isAppOf ``Function.HasRightInverse then
    if let some u ← unfoldDefinition? e then return ← readClaim u
  if e.isForall || e.isAppOfArity ``Exists 2 then
    let ty := if e.isForall then e.bindingDomain! else e.appFn!.appArg!
    let some _ ← carrier? ty | do
      return ← withLocalDeclD `w ty fun w => do
        let body := if e.isForall then e.bindingBody!.instantiate1 w else (mkApp e.appArg! w).headBeta.consumeMData
        let guard := if !e.isForall then body.and? else if body.isForall && !body.bindingBody!.hasLooseBVars then
            some (body.bindingDomain!,body.bindingBody!) else none
        if let some (h,q) := guard then
          if h.isAppOf ``Membership.mem && h.appArg! == w then
            if let some j ← bound? h.appFn!.appArg! then
              if let .collection .. := (← node j).sort then
                let i ← record ⟨← shape ty,.bound,#[]⟩
                modify fun s => {s with bound := s.bound.insert w.fvarId! i}
                return .within e.isForall i j (← readClaim q)
        if let some d ← family? ty then
          let i ← readTerm ty.appArg!
          let j ← bindAs w (← familyEnds d).2
          let q ← readClaim body
          let r ← fiberTest q i j
          let cond := if e.isForall then Claim.imp (.edge d i j) q else Claim.conj (.edge d i j) q
          return .post (if e.isForall then ``fiber_all_l else ``fiber_some_l) #[d,r,i] (.quant e.isForall j cond)
        if !e.isForall then
          if let some c ← submap? w body then return c
        if ty.isAppOf ``Set then
          if let some c ← query? e.isForall w body then return c
        if e.isForall then throwError "量词超出已解释的元素域 {ty}，需要内部量词读法"
        if body.isForall || (ty.isForall && (body.isAppOf ``Eq || (body.and?.any (·.1.isAppOf ``Function.Involutive)))) then
          return ← pointwise readClaim w body
        selection w body
    return ← withLocalDeclD `x ty fun x => do
      let i ← bindPoint x
      let p := if e.isForall then e.bindingBody!.instantiate1 x else mkApp e.appArg! x
      return .quant e.isForall i (← readClaim p)
  if e.isApp && e.appFn!.isFVar then
    if let some s ← bound? e.appFn! then
      if let .set _ := (← node s).sort then return .mem (← readTerm e.appArg!) s
  if e.getAppNumArgs == 2 && e.getAppFn.isFVar then
    if let some r ← bound? e.getAppFn then
      if let .rel .. := (← node r).sort then
        return .edge r (← readTerm e.appFn!.appArg!) (← readTerm e.appArg!)
  if [``Set.LeftInvOn, ``Set.RightInvOn, ``Set.InvOn,
      ``IsLeftRegular, ``IsRightRegular, ``IsAddLeftRegular, ``IsAddRightRegular,
      ``Monotone, ``Antitone, ``StrictMono, ``StrictAnti, ``MonotoneOn, ``AntitoneOn,
      ``StrictMonoOn, ``StrictAntiOn, ``Set.Pairwise, ``Set.MapsTo, ``Set.InjOn, ``Set.EqOn, ``Set.SurjOn, ``Set.BijOn, ``Function.LeftInverse,
      ``Function.RightInverse, ``Set.Subsingleton].contains (e.getAppFn.constName?.getD .anonymous) then
    if let some p ← unfoldDefinition? e then return ← readClaim p
  if e.isAppOfArity ``Set.Nonempty 2 then return .nonempty (← readTerm e.appArg!)
  if e.isAppOfArity ``Nonempty 1 then return .inhabited (← carrier e.appArg!)
  if [``Function.Injective, ``Function.Surjective, ``Function.Bijective].contains
      (e.getAppFn.constName?.getD .anonymous) && e.appArg!.isLambda then
    if let some p ← unfoldDefinition? e then return ← readClaim p
  if e.isAppOf ``Function.Injective then return .inj (← readTerm e.appArg!)
  if e.isAppOf ``Function.Surjective then return .surj (← readTerm e.appArg!)
  if e.isAppOf ``Function.Bijective then
    let f ← readTerm e.appArg!
    return .conj (.inj f) (.surj f)
  if let some (ty,x,y) := e.eq? then
    if ty.isProp then return .propEq (← readClaim x) (← readClaim y)
    let i ← readTerm x
    let j ← readTerm y
    match (← node i).sort with
    | .set _ | .collection .. | .family _ | .point _ => return .eq i j
    | .map .. | .emb .. | .equiv .. | .orderMap .. =>
      unless ty.isForall do throwError "带结构的映射相等需要结构的外延性"
      return .eq i j
    | _ => throwError "当前对象没有相等读法"
  if e.isAppOfArity ``Ne 3 then return .neg (← readClaim (← mkEq e.appFn!.appArg! e.appArg!))
  if e.getAppNumArgs >= 2 then
    let x := e.appFn!.appArg!
    let y := e.appArg!
    if e.isAppOf ``Membership.mem then return .mem (← readTerm y) (← readTerm x)
    if e.isAppOf ``LE.le || e.isAppOf ``LT.lt then
      let args := e.getAppArgs
      if let some _ ← carrier? args[0]! then
        let r ← orderId args[1]!
        let i ← readTerm x
        let j ← readTerm y
        if e.isAppOf ``LE.le then return .edge r i j
        return .conj (.edge r i j) (.neg (.edge r j i))
    if e.isAppOf ``LE.le || e.isAppOf ``HasSubset.Subset || e.isAppOf ``Set.Subset then
      return .sub (← readTerm x) (← readTerm y)
    if e.isAppOf ``Disjoint then return .disj (← readTerm x) (← readTerm y)
    if e.isAppOf ``LT.lt || e.isAppOf ``HasSSubset.SSubset then
      let l ← readTerm x
      let r ← readTerm y
      return .conj (.sub l r) (.neg (.sub r l))
  -- 单字段 Prop 结构只在字段本身为可解释命题时解包，例如消去律或 Nontrivial。
  if let .const n us := e.getAppFn then
    let env ← getEnv
    if isStructure env n then
      let ctor := getStructureCtor env n
      if ctor.numFields == 1 && ctor.numParams == e.getAppNumArgs then
        let mut ids := #[]
        for x in e.getAppArgs do
          let some i ← bound? x | throwError "结构 {n} 的参数 {x} 不是已解释的输入"
          if (← node i).op != .input then throwError "结构参数不能逃逸当前量词 {x}"
          ids := ids.push i
        let t ← inferType (mkAppN (mkConst ctor.name us) e.getAppArgs)
        if let .forallE _ field _ _ := t then
          if ← isProp field then return .packed n ids (← readClaim field)
  throwError "无法为命题生成一阶读法 {e}。若它是原生定义缩写，可用 @[shallow_unfold] 展开"

private def Claim.usesCarrier : Claim → Bool
  | .inhabited _ | .within .. | .query .. | .selected .. | .fiber .. => true
  | .neg p | .post _ _ p | .quant _ _ p | .packed _ _ p => p.usesCarrier
  | .conj p q | .disjunction p q | .imp p q | .iff p q | .propEq p q => p.usesCarrier || q.usesCarrier
  | _ => false

/-- 只有在所有载体都能换成模型域时，才省去底集和包含守卫。 -/
private def directSets (nodes : Array Node) (args : Array Arg) (goal : Claim) : Bool := Id.run do
  if goal.usesCarrier || args.any (fun a => match a with | .proof p _ => p.usesCarrier | _ => false) then
    return false
  let mut found := false
  for n in nodes do
    if ![Op.input,.reuse,.bound,.singleton,.union,.inter,.diff,.empty].contains n.op then return false
    match n.sort with
    | .set _ => if n.op == .input then found := true
    | .point _ | .carrier => pure ()
    | _ => return false
  return found

/-- 优先使用任意模型域宇宙。源定理有固定层级时，检查能否统一在同一个有限层级。 -/
private def commonLevel (params : List Name) (xs : Array Expr) (args : Array Arg) :
    MetaM (Option Nat × Std.HashMap Nat Nat) := do
  let mut sorts := #[]
  let mut ids := #[]
  for x in xs, arg in args do
    let t := (← inferType x).consumeMData
    match arg with
    | .bundle _ b => sorts := sorts.push t.bindingBody!.sortLevel!; ids := ids.push b
    | .data i => if let .sort u := t then sorts := sorts.push u; ids := ids.push i
    | _ => pure ()
  let fits (u : Level) : MetaM Bool := withoutModifyingState do
    let vs ← params.mapM fun _ => mkFreshLevelMVar
    for s in sorts do
      unless ← isLevelDefEq (s.instantiateParams params vs) u.succ do return false
    return true
  if ← fits (mkLevelParam `_shallowCarrier) then return (none,{})
  let zs := params.map fun _ => Level.zero
  let n := sorts.foldl (fun n u => max n ((u.instantiateParams params zs).normalize.getOffset - 1)) 0
  if ← fits (Level.ofNat n) then return (some n,{})
  -- 不同载体必须处在不同层时，小模型不变，只提升各个单点表示的类型层级。
  let vs := params.map fun _ => Level.ofNat 1
  let mut lifts := {}
  for l in sorts, i in ids do
    let some (k+1) := (l.instantiateParams params vs).normalize.toNat |
      throwError "载体 {i} 的宇宙层不支持单点解释"
    lifts := Std.HashMap.insert lifts i k
  return (some 0,lifts)

/-- 只消去实际出现的参数、let 和构造子。选择项及不透明证明保持封闭。 -/
partial def introParts? (e : Expr) : MetaM (Option (Expr × Expr)) := withIncRecDepth do
  let e := e.consumeMData.headBeta.consumeMData
  if let .letE _ _ v b _ := e then return ← introParts? (b.instantiate1 v)
  if e.isAppOfArity ``Exists.intro 4 then return some (e.appFn!.appArg!,e.appArg!)
  return none

/-- 仅对定理最外层的连续存在式读取具体见证。失败时回到以规格构造见证的路径。 -/
private partial def readResult (body proof : Expr) : ParserM (Claim × Array Nat) := nested do
  let orig ← get
  if body.isAppOfArity ``Exists 2 then
    let ty := body.appFn!.appArg!
    if (← carrier? ty).isNone then
      if let some (v,r) ← introParts? proof then
        try
          let sort ← shape ty
          unless matchesSetOrMap sort do throwError "需要集合或函数"
          let i ← readTerm v
          let j ← if i < orig.nodes.size || (← node i).op == .univ then
              record ⟨sort,.reuse,#[i]⟩
            else pure i
          return ← withLocalDeclD `w ty fun w => do
            modify fun s => {s with bound := s.bound.insert w.fvarId! j}
            let (q,ids) ← readResult (mkApp body.appArg! w).headBeta.consumeMData r
            return (q,#[j] ++ ids)
        catch ex =>
          if ex.isRuntime || ex.isInterrupt then throw ex
          set orig
  return (← readClaim body,#[])
where
  matchesSetOrMap : SortOf → Bool
    | .map .. | .set _ => true
    | _ => false

/-- (∃ X, P X) → Q 等价于 ∀ X, P X → Q。使用已有的图不需要构造它的公理。 -/
private partial def premise (t : Expr) (ids : Array Nat := #[]) : ParserM Arg := nested do
  if t.isAppOf ``Function.HasLeftInverse || t.isAppOf ``Function.HasRightInverse then
    if let some q ← unfoldDefinition? t then return ← premise q ids
  if let some q ← abbreviation? t then return ← premise q ids
  if t.isAppOfArity ``Exists 2 then
    let ty := t.appFn!.appArg!
    if ty.isAppOf ``Set || ty.isAppOf ``Equiv || ty.isAppOf ``Function.Embedding || (ty.isForall && !ty.bindingBody!.hasLooseBVars) then
      let snapshot ← get
      try
        let sort ← shape ty
        match sort with
        | .map .. | .set _ | .rel .. | .emb .. | .equiv .. => pure ()
        | _ => throwError "不支持该存在参数"
        return ← withLocalDeclD `w ty fun w => do
          let i ← record ⟨sort,.input,#[]⟩
          modify fun s => {s with bound := s.bound.insert w.fvarId! i}
          premise (mkApp t.appArg! w).headBeta.consumeMData (ids.push i)
      catch ex =>
        if ex.isRuntime || ex.isInterrupt then throw ex
        set snapshot
  return .proof (← readClaim t) ids

def inspectTheorem (n : Name) : MetaM Plan := do
  checkFoundation n
  let .thmInfo info ← getConstInfo n | throwError "需要定理"
  forallTelescope info.type fun xs body => do
    let parse : ParserM Plan := do
      let mut args := #[]
      for x in xs do
        let t ← inferType x
        if ← isProp t then
          let i := args.size
          args := args.push (← premise t)
          if t.isForall && t.bindingBody!.isAppOfArity ``ExistsUnique 2 then
            modify fun s => {s with unique := s.unique.push (i,t)}
        else
          if t.isForall && t.bindingBody!.isSort && !t.bindingBody!.isProp then
            let a ← carrier t.bindingDomain!
            let b ← record ⟨.carrier,.input,#[]⟩
            let d ← record ⟨.rel a b,.input,#[]⟩
            modify fun s => {s with families := s.families.insert x.fvarId! d}
            args := args.push (.bundle d b)
            continue
          if t.isForall && t.bindingBody!.isForall && t.bindingBody!.bindingBody!.isProp then
            let fiber := t.bindingBody!.bindingDomain!
            if let some d ← family? fiber then
              let (a,b) ← familyEnds d
              unless fiber.appArg! == .bvar 0 && (← carrier t.bindingDomain!) == a do throwError "依赖族的指标不一致"
              let r ← record ⟨.rel a b,.input,#[]⟩
              modify fun s => {s with bound := s.bound.insert x.fvarId! r}
              args := args.push (.onFiber d r)
              continue
          let sort ← shape t
          let mut deps := #[]
          if let .orderMap .. := sort then
            deps := #[← orderId t.getAppArgs[2]!, ← orderId t.getAppArgs[3]!]
          if let .algebra a laws := sort then
            if laws.unit then deps := deps.push (← record ⟨.point a,.input,#[]⟩)
            if laws.inv then deps := deps.push (← record ⟨.map a a,.input,#[]⟩)
          let i ← record ⟨sort, .input, deps⟩
          modify fun s => {s with bound := s.bound.insert x.fvarId! i}
          args := args.push (match sort with | .set _ => if t.isForall then .pred i else .data i | _ => .data i)
      let (goal,ids) ← readResult body (mkAppN info.value xs)
      let nodes := (← get).nodes
      let (fixed,lifts) ← commonLevel info.levelParams xs args
      return ⟨n, nodes, args, goal, lifts.isEmpty && directSets nodes args goal, fixed, lifts, (← get).demand, (← get).internal, ids⟩
    return (← parse.run {}).1

end YesMetaZFC.Tactic.Shallow
