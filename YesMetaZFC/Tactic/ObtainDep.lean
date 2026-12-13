import Lean.Elab.Tactic.RCases
import YesMetaZFC.Tactic.Balance

/-!
# 存在与合取的批量解构

`obtain_dep ⟨x, hx, rest⟩ := h` 沿模式展开见证，最后一个名字接收剩余部分。
外层目标类型通过单次 `let` 绑定在整条存在链间共享，`And` 脊柱直接拆为结构投影
`And.left` / `And.right`，保留内部 `let` 绑定并丢弃未引用的占位符；纯合取不引入目标绑定，
所有可见字段按模式顺序一次引入后续命题目标。
-/

namespace YesMetaZFC.Tactic.ObtainDep
open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic Lean.Parser.Tactic

private theorem pf_exists.{u} {α : Sort u} {p : α → Prop} {target : Prop}
    (k : ∀ a : α, p a → target) (h : Exists p) : target :=
  Exists.elim h k

private theorem pf_exists_drop.{u} {α : Sort u} {p : α → Prop} {target : Prop}
    (k : α → target) (h : Exists p) : target :=
  Exists.elim h fun a _ => k a

private theorem pf_ex1.{u1} {a1 : Sort u1} {P : a1 → Prop} (w1 : a1) (h : P w1) :
    ∃ x1 : a1, P x1 := ⟨w1, h⟩

private theorem pf_ex2.{u1, u2} {a1 : Sort u1} {a2 : a1 → Sort u2}
    {P : (x1 : a1) → a2 x1 → Prop} (w1 : a1) (w2 : a2 w1) (h : P w1 w2) :
    ∃ (x1 : a1) (x2 : a2 x1), P x1 x2 := ⟨w1, w2, h⟩

private theorem pf_ex3.{u1, u2, u3} {a1 : Sort u1} {a2 : a1 → Sort u2}
    {a3 : (x1 : a1) → a2 x1 → Sort u3}
    {P : (x1 : a1) → (x2 : a2 x1) → a3 x1 x2 → Prop}
    (w1 : a1) (w2 : a2 w1) (w3 : a3 w1 w2) (h : P w1 w2 w3) :
    ∃ (x1 : a1) (x2 : a2 x1) (x3 : a3 x1 x2), P x1 x2 x3 := ⟨w1, w2, w3, h⟩

private theorem pf_ex4.{u1, u2, u3, u4} {a1 : Sort u1} {a2 : a1 → Sort u2}
    {a3 : (x1 : a1) → a2 x1 → Sort u3}
    {a4 : (x1 : a1) → (x2 : a2 x1) → a3 x1 x2 → Sort u4}
    {P : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → a4 x1 x2 x3 → Prop}
    (w1 : a1) (w2 : a2 w1) (w3 : a3 w1 w2) (w4 : a4 w1 w2 w3) (h : P w1 w2 w3 w4) :
    ∃ (x1 : a1) (x2 : a2 x1) (x3 : a3 x1 x2) (x4 : a4 x1 x2 x3), P x1 x2 x3 x4 :=
  ⟨w1, w2, w3, w4, h⟩

private theorem pf_ex6.{u1, u2, u3, u4, u5, u6} {a1 : Sort u1} {a2 : a1 → Sort u2}
    {a3 : (x1 : a1) → a2 x1 → Sort u3}
    {a4 : (x1 : a1) → (x2 : a2 x1) → a3 x1 x2 → Sort u4}
    {a5 : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → a4 x1 x2 x3 → Sort u5}
    {a6 : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → (x4 : a4 x1 x2 x3) → a5 x1 x2 x3 x4 → Sort u6}
    {P : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → (x4 : a4 x1 x2 x3) → (x5 : a5 x1 x2 x3 x4) → a6 x1 x2 x3 x4 x5 → Prop}
    (w1 : a1) (w2 : a2 w1) (w3 : a3 w1 w2) (w4 : a4 w1 w2 w3) (w5 : a5 w1 w2 w3 w4) (w6 : a6 w1 w2 w3 w4 w5)
    (h : P w1 w2 w3 w4 w5 w6) :
    ∃ (x1 : a1) (x2 : a2 x1) (x3 : a3 x1 x2) (x4 : a4 x1 x2 x3) (x5 : a5 x1 x2 x3 x4) (x6 : a6 x1 x2 x3 x4 x5),
      P x1 x2 x3 x4 x5 x6 :=
  ⟨w1, w2, w3, w4, w5, w6, h⟩

private theorem pf_ex8.{u1, u2, u3, u4, u5, u6, u7, u8} {a1 : Sort u1} {a2 : a1 → Sort u2}
    {a3 : (x1 : a1) → a2 x1 → Sort u3}
    {a4 : (x1 : a1) → (x2 : a2 x1) → a3 x1 x2 → Sort u4}
    {a5 : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → a4 x1 x2 x3 → Sort u5}
    {a6 : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → (x4 : a4 x1 x2 x3) → a5 x1 x2 x3 x4 → Sort u6}
    {a7 : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → (x4 : a4 x1 x2 x3) → (x5 : a5 x1 x2 x3 x4) → a6 x1 x2 x3 x4 x5 → Sort u7}
    {a8 : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → (x4 : a4 x1 x2 x3) → (x5 : a5 x1 x2 x3 x4) → (x6 : a6 x1 x2 x3 x4 x5) → a7 x1 x2 x3 x4 x5 x6 → Sort u8}
    {P : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → (x4 : a4 x1 x2 x3) → (x5 : a5 x1 x2 x3 x4) → (x6 : a6 x1 x2 x3 x4 x5) → (x7 : a7 x1 x2 x3 x4 x5 x6) → a8 x1 x2 x3 x4 x5 x6 x7 → Prop}
    (w1 : a1) (w2 : a2 w1) (w3 : a3 w1 w2) (w4 : a4 w1 w2 w3)
    (w5 : a5 w1 w2 w3 w4) (w6 : a6 w1 w2 w3 w4 w5) (w7 : a7 w1 w2 w3 w4 w5 w6) (w8 : a8 w1 w2 w3 w4 w5 w6 w7)
    (h : P w1 w2 w3 w4 w5 w6 w7 w8) :
    ∃ (x1 : a1) (x2 : a2 x1) (x3 : a3 x1 x2) (x4 : a4 x1 x2 x3)
      (x5 : a5 x1 x2 x3 x4) (x6 : a6 x1 x2 x3 x4 x5) (x7 : a7 x1 x2 x3 x4 x5 x6) (x8 : a8 x1 x2 x3 x4 x5 x6 x7),
      P x1 x2 x3 x4 x5 x6 x7 x8 :=
  ⟨w1, w2, w3, w4, w5, w6, w7, w8, h⟩

private theorem pf_ex12.{u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12}
    {a1 : Sort u1} {a2 : a1 → Sort u2}
    {a3 : (x1 : a1) → a2 x1 → Sort u3}
    {a4 : (x1 : a1) → (x2 : a2 x1) → a3 x1 x2 → Sort u4}
    {a5 : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → a4 x1 x2 x3 → Sort u5}
    {a6 : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → (x4 : a4 x1 x2 x3) → a5 x1 x2 x3 x4 → Sort u6}
    {a7 : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → (x4 : a4 x1 x2 x3) → (x5 : a5 x1 x2 x3 x4) → a6 x1 x2 x3 x4 x5 → Sort u7}
    {a8 : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → (x4 : a4 x1 x2 x3) → (x5 : a5 x1 x2 x3 x4) → (x6 : a6 x1 x2 x3 x4 x5) → a7 x1 x2 x3 x4 x5 x6 → Sort u8}
    {a9 : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → (x4 : a4 x1 x2 x3) → (x5 : a5 x1 x2 x3 x4) → (x6 : a6 x1 x2 x3 x4 x5) → (x7 : a7 x1 x2 x3 x4 x5 x6) → a8 x1 x2 x3 x4 x5 x6 x7 → Sort u9}
    {a10 : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → (x4 : a4 x1 x2 x3) → (x5 : a5 x1 x2 x3 x4) → (x6 : a6 x1 x2 x3 x4 x5) → (x7 : a7 x1 x2 x3 x4 x5 x6) → (x8 : a8 x1 x2 x3 x4 x5 x6 x7) → a9 x1 x2 x3 x4 x5 x6 x7 x8 → Sort u10}
    {a11 : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → (x4 : a4 x1 x2 x3) → (x5 : a5 x1 x2 x3 x4) → (x6 : a6 x1 x2 x3 x4 x5) → (x7 : a7 x1 x2 x3 x4 x5 x6) → (x8 : a8 x1 x2 x3 x4 x5 x6 x7) → (x9 : a9 x1 x2 x3 x4 x5 x6 x7 x8) → a10 x1 x2 x3 x4 x5 x6 x7 x8 x9 → Sort u11}
    {a12 : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → (x4 : a4 x1 x2 x3) → (x5 : a5 x1 x2 x3 x4) → (x6 : a6 x1 x2 x3 x4 x5) → (x7 : a7 x1 x2 x3 x4 x5 x6) → (x8 : a8 x1 x2 x3 x4 x5 x6 x7) → (x9 : a9 x1 x2 x3 x4 x5 x6 x7 x8) → (x10 : a10 x1 x2 x3 x4 x5 x6 x7 x8 x9) → a11 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 → Sort u12}
    {P : (x1 : a1) → (x2 : a2 x1) → (x3 : a3 x1 x2) → (x4 : a4 x1 x2 x3) → (x5 : a5 x1 x2 x3 x4) → (x6 : a6 x1 x2 x3 x4 x5) → (x7 : a7 x1 x2 x3 x4 x5 x6) → (x8 : a8 x1 x2 x3 x4 x5 x6 x7) → (x9 : a9 x1 x2 x3 x4 x5 x6 x7 x8) → (x10 : a10 x1 x2 x3 x4 x5 x6 x7 x8 x9) → (x11 : a11 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) → a12 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 → Prop}
    (w1 : a1) (w2 : a2 w1) (w3 : a3 w1 w2) (w4 : a4 w1 w2 w3)
    (w5 : a5 w1 w2 w3 w4) (w6 : a6 w1 w2 w3 w4 w5) (w7 : a7 w1 w2 w3 w4 w5 w6) (w8 : a8 w1 w2 w3 w4 w5 w6 w7)
    (w9 : a9 w1 w2 w3 w4 w5 w6 w7 w8) (w10 : a10 w1 w2 w3 w4 w5 w6 w7 w8 w9)
    (w11 : a11 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10) (w12 : a12 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11)
    (h : P w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12) :
    ∃ (x1 : a1) (x2 : a2 x1) (x3 : a3 x1 x2) (x4 : a4 x1 x2 x3)
      (x5 : a5 x1 x2 x3 x4) (x6 : a6 x1 x2 x3 x4 x5) (x7 : a7 x1 x2 x3 x4 x5 x6) (x8 : a8 x1 x2 x3 x4 x5 x6 x7)
      (x9 : a9 x1 x2 x3 x4 x5 x6 x7 x8) (x10 : a10 x1 x2 x3 x4 x5 x6 x7 x8 x9)
      (x11 : a11 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) (x12 : a12 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11),
      P x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 :=
  ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, h⟩

private theorem pf_and2 {p1 p2 : Prop} (h1 : p1) (h2 : p2) : p1 ∧ p2 := ⟨h1, h2⟩

private theorem pf_and3 {p1 p2 p3 : Prop} (h1 : p1) (h2 : p2) (h3 : p3) : p1 ∧ p2 ∧ p3 :=
  ⟨h1, h2, h3⟩

private theorem pf_and4 {p1 p2 p3 p4 : Prop} (h1 : p1) (h2 : p2) (h3 : p3) (h4 : p4) :
    p1 ∧ p2 ∧ p3 ∧ p4 :=
  ⟨h1, h2, h3, h4⟩

private theorem pf_and6 {p1 p2 p3 p4 p5 p6 : Prop}
    (h1 : p1) (h2 : p2) (h3 : p3) (h4 : p4) (h5 : p5) (h6 : p6) :
    p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 :=
  ⟨h1, h2, h3, h4, h5, h6⟩

private theorem pf_and8 {p1 p2 p3 p4 p5 p6 p7 p8 : Prop}
    (h1 : p1) (h2 : p2) (h3 : p3) (h4 : p4) (h5 : p5) (h6 : p6) (h7 : p7) (h8 : p8) :
    p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem pf_and12 {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop}
    (h1 : p1) (h2 : p2) (h3 : p3) (h4 : p4) (h5 : p5) (h6 : p6)
    (h7 : p7) (h8 : p8) (h9 : p9) (h10 : p10) (h11 : p11) (h12 : p12) :
    p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

private inductive Pat where
  | wild (order : Nat) (ref : Syntax)
  | bind (order : Nat) (ref : Syntax) (name : Name)
  | pair (minOrder : Nat) (left right : Pat)
  deriving Inhabited

private def Pat.minOrder : Pat → Nat
  | .wild o _ | .bind o _ _ | .pair o _ _ => o

private def Pat.hasBind : Pat → Bool
  | .wild _ _ => false
  | .bind _ _ _ => true
  | .pair _ l r => l.hasBind || r.hasBind

private partial def parsePatAux (stx : Syntax) (next : Nat) : Option (Pat × Nat) := do
  match stx with
  | `(rcasesPatMed| $p:rcasesPat) => parsePatAux p next
  | `(rcasesPatLo| $p:rcasesPatMed) => parsePatAux p next
  | `(rcasesPat| ($p:rcasesPatLo)) => parsePatAux p next
  | `(rcasesPat| _) => some (.wild next stx, next + 1)
  | `(rcasesPat| $n:ident) =>
    guard (n.getId != `rfl)
    some (.bind next n n.getId, next + 1)
  | `(rcasesPat| ⟨$ps,*⟩) =>
    let elems := ps.getElems.toList
    guard (elems.length >= 2)
    let mut cur := next
    let mut revParsed : List Pat := []
    for e in elems do
      let (p, cur') ← parsePatAux e.raw cur
      revParsed := p :: revParsed
      cur := cur'
    let last :: init := revParsed | none
    let res := init.foldl (fun r l => .pair l.minOrder l r) last
    some (res, cur)
  | _ => none

private def isClassHead (env : Environment) (ty : Expr) : Bool :=
  match ty.consumeMData.getAppFn with
  | .const nm _ => Lean.isClass env nm
  | _ => false

private def isDroppable (env : Environment) (p : Pat) (ty : Expr) : Bool :=
  !p.hasBind && !isClassHead env ty

/-- 只在构造器被定义遮住时展开外层定义，不展开内部 `let`，非 `And`/`Exists` 归纳类型立即返回。 -/
private partial def exposeHead (env : Environment) (ty : Expr) : MetaM Expr := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 || ty.isLet || ty.isForall then
    return ty
  if let .const nm _ := ty.getAppFn then
    if env.find? nm matches some (.inductInfo _) then
      return ty
  let ty' ← withConfig (fun c => { c with zeta := false, zetaDelta := false }) (whnfCore ty)
  let ty' := ty'.consumeMData
  if ty'.isAppOfArity ``And 2 || ty'.isAppOfArity ``Exists 2 || ty'.isLet || ty'.isForall then
    return ty'
  if let .const nm _ := ty'.getAppFn then
    if env.find? nm matches some (.inductInfo _) then
      return ty'
  if let some unfolded ← withConfig (fun c => { c with zeta := false, zetaDelta := false }) (unfoldDefinition? ty') then
    return ← exposeHead env unfolded
  return ty'

private inductive CtxEntry where
  | lam (inGoal : Bool) (minOrd : Nat) (seq : Nat) (keepAlways : Bool) (ref : Syntax) (name : Name) (dom : Expr)
  | letDecl (minOrd : Nat) (seq : Nat) (name : Name) (dom : Expr) (val : Expr)
  deriving Inhabited

private structure LeafBind where
  ord : Nat
  seq : Nat
  ref : Syntax
  name : Name
  dTy : Nat
  ty : Expr
  dVal : Nat
  val : Expr
  deriving Inhabited

private structure DirectJob where
  pat : Pat
  dTy : Nat
  ty : Expr
  dVal : Nat
  val : Expr

private def exposeInCtx (env : Environment) (ctx : Array CtxEntry) (dTy : Nat) (t0 : Expr) : MetaM Expr := do
  let rec go (i : Nat) (fvars : Array Expr) : MetaM Expr := do
    if i < dTy then
      match ctx[i]! with
      | .lam _ _ _ _ _ nm dom =>
        withLocalDeclD nm (dom.instantiateRev fvars) fun fv => go (i + 1) (fvars.push fv)
      | .letDecl _ _ nm dom val =>
        withLetDecl nm (dom.instantiateRev fvars) (val.instantiateRev fvars) fun fv => go (i + 1) (fvars.push fv)
    else
      let exp ← exposeHead env (t0.instantiateRev fvars)
      return exp.abstract fvars
  go 0 #[]

mutual
private partial def elabDirect (env : Environment) (rTgt? : Option Expr)
    (ctx : Array CtxEntry) (leaves : Array LeafBind) (seq : Nat) (jobs : List DirectJob)
    (mkLeaf : Array CtxEntry → Array LeafBind → OptionT TermElabM (Expr × MVarId)) :
    OptionT TermElabM (Expr × MVarId × Bool) := do
  match jobs with
  | [] =>
    let (e, g) ← mkLeaf ctx leaves
    return (e, g, false)
  | job :: rest =>
    let t0 := job.ty.consumeMData
    let isPair := match job.pat with | .pair .. => true | _ => false
    let ty ← if isPair && !(t0.isAppOfArity ``And 2 || t0.isAppOfArity ``Exists 2 || t0.isLet) then
      liftM (exposeInCtx env ctx job.dTy t0)
    else
      pure t0
    match job.pat with
    | .wild ord ref =>
      if isClassHead env ty then
        let nm ← mkFreshUserName `_
        let leaves' := leaves.push ⟨ord, seq, ref, nm, job.dTy, ty, job.dVal, job.val⟩
        elabDirect env rTgt? ctx leaves' (seq + 1) rest mkLeaf
      else
        elabDirect env rTgt? ctx leaves (seq + 1) rest mkLeaf
    | .bind ord ref n =>
      let nm ← if n == `_ then mkFreshUserName `_ else pure n
      let leaves' := leaves.push ⟨ord, seq, ref, nm, job.dTy, ty, job.dVal, job.val⟩
      elabDirect env rTgt? ctx leaves' (seq + 1) rest mkLeaf
    | .pair minOrd patL patR =>
      if ty.isLet then
        let tyAt := ty.liftLooseBVars 0 (ctx.size - job.dTy)
        let .letE nm dom valL body nondep := tyAt | failure
        let freshNm ← mkFreshUserName nm
        let ctx' := ctx.push (.letDecl minOrd seq freshNm dom valL)
        let job' : DirectJob := ⟨job.pat, ctx'.size, body, job.dVal, job.val⟩
        let (inner, g, usedPF) ← elabDirect env rTgt? ctx' leaves (seq + 1) (job' :: rest) mkLeaf
        return (.letE freshNm dom valL inner nondep, g, usedPF)
      else if ty.isAppOfArity ``And 2 then
        let a := ty.appFn!.appArg!
        let b := ty.appArg!
        let needL := !isDroppable env patL a
        let needR := !isDroppable env patR b
        let mut nextJobs := rest
        if needR then
          nextJobs := ⟨patR, job.dTy, b, job.dVal, .proj ``And 1 job.val⟩ :: nextJobs
        if needL then
          nextJobs := ⟨patL, job.dTy, a, job.dVal, .proj ``And 0 job.val⟩ :: nextJobs
        elabDirect env rTgt? ctx leaves (seq + 1) nextJobs mkLeaf
      else if ty.isAppOfArity ``Exists 2 then
        let some rTgt := rTgt? | failure
        let tyAt := ty.liftLooseBVars 0 (ctx.size - job.dTy)
        let valAt := job.val.liftLooseBVars 0 (ctx.size - job.dVal)
        let (pfFn, g, _) ← elabPF env rTgt ctx leaves (seq + 1) job.pat tyAt rest mkLeaf
        return (.app pfFn valAt, g, true)
      else
        failure

private partial def elabPF (env : Environment) (rTgt : Expr)
    (ctx : Array CtxEntry) (leaves : Array LeafBind) (seq : Nat) (pat : Pat) (rawTy : Expr) (rest : List DirectJob)
    (mkLeaf : Array CtxEntry → Array LeafBind → OptionT TermElabM (Expr × MVarId)) :
    OptionT TermElabM (Expr × MVarId × Bool) := do
  let t0 := rawTy.consumeMData
  let isPair := match pat with | .pair .. => true | _ => false
  let ty ← if isPair && !(t0.isAppOfArity ``And 2 || t0.isAppOfArity ``Exists 2 || t0.isLet) then
    liftM (exposeInCtx env ctx ctx.size t0)
  else
    pure t0
  match pat with
  | .wild ord ref =>
    if isClassHead env ty then
      let nm ← mkFreshUserName `_
      let ctx' := ctx.push (.lam true ord seq true ref nm ty)
      let (inner, g, u) ← elabDirect env (some rTgt) ctx' leaves (seq + 1) rest mkLeaf
      return (.lam nm ty inner .default, g, u)
    else
      let (inner, g, u) ← elabDirect env (some rTgt) ctx leaves (seq + 1) rest mkLeaf
      return (.lam `_ ty (inner.liftLooseBVars 0 1) .default, g, u)
  | .bind ord ref n =>
    let nm ← if n == `_ then mkFreshUserName `_ else pure n
    let ctx' := ctx.push (.lam true ord seq true ref nm ty)
    let (inner, g, u) ← elabDirect env (some rTgt) ctx' leaves (seq + 1) rest mkLeaf
    return (.lam nm ty inner .default, g, u)
  | .pair minOrd patL patR =>
    if let .letE nm dom valL body nondep := ty then
      let freshNm ← mkFreshUserName nm
      let ctx' := ctx.push (.letDecl minOrd seq freshNm dom valL)
      let (inner, g, u) ← elabPF env rTgt ctx' leaves (seq + 1) pat body rest mkLeaf
      return (.letE freshNm dom valL inner nondep, g, u)
    else if let .app (.app (.const ``Exists [uLvl]) α) f := ty then
      let (xOrd, keepW, xRef, xName) ← match patL with
        | .bind ord ref n =>
          let nm ← if n == `_ then mkFreshUserName `_ else pure n
          pure (ord, true, ref, nm)
        | .wild ord ref =>
          pure (ord, isClassHead env α, ref, ← mkFreshUserName `_)
        | .pair .. => failure
      let (dom, body, bi) := match f with
        | .lam _ d b bi => (d, b, bi)
        | _ => (α, .app (f.liftLooseBVars 0 1) (.bvar 0), .default)
      let ctx' := ctx.push (.lam true xOrd seq keepW xRef xName dom)
      if isDroppable env patR body then
        let (inner, g, _) ← elabDirect env (some rTgt) ctx' leaves (seq + 1) rest mkLeaf
        let lamExpr := Expr.lam xName dom inner bi
        let term := mkAppN (mkConst ``pf_exists_drop [uLvl]) #[α, f, rTgt, lamExpr]
        return (term, g, true)
      else
        let (inner, g, _) ← elabPF env rTgt ctx' leaves (seq + 1) patR body rest mkLeaf
        let lamExpr := Expr.lam xName dom inner bi
        let term := mkAppN (mkConst ``pf_exists [uLvl]) #[α, f, rTgt, lamExpr]
        return (term, g, true)
    else if ty.isAppOfArity ``And 2 then
      -- 仅绑定一次该合取假设，叶子字段通过直接投影取出，避免多层目标克隆与中继 lambda
      let hcNm ← mkFreshUserName `_hc
      let dTy := ctx.size
      let ctx' := ctx.push (.lam false minOrd seq false .missing hcNm ty)
      let job : DirectJob := ⟨pat, dTy, ty, ctx'.size, mkBVar 0⟩
      let (inner, g, u) ← elabDirect env (some rTgt) ctx' leaves (seq + 1) (job :: rest) mkLeaf
      return (.lam hcNm ty inner .default, g, u)
    else
      failure
end

private inductive GoalItem where
  | ctxVar (ord : Nat) (seq : Nat) (keepAlways : Bool) (ref : Syntax) (fv : Expr)
  | leafProj (ord : Nat) (seq : Nat) (ref : Syntax) (name : Name) (propTy : Expr) (argVal : Expr)
  deriving Inhabited

private def GoalItem.key : GoalItem → Nat × Nat
  | .ctxVar o s .. | .leafProj o s .. => (o, s)

private def collectExprFVars (e : Expr) (st : CollectFVars.State) : CollectFVars.State :=
  if e.hasFVar then Lean.collectFVars st e else st

private def attempt (g : MVarId) (pat : Pat) (h : Expr) : OptionT TermElabM MVarId := do
  guard pat.hasBind
  let target ← instantiateMVars (← g.getType)
  guard (← isProp target)
  unless h.isFVar do
    -- 与原生 generalize 使用相同的目标匹配。依赖见证的目标交由原生消去。
    guard !(← withTransparency .instances (kabstract target h)).hasLooseBVars
  let env ← getEnv
  let decl ← g.getDecl
  let tag ← g.getTag
  let hTy ← inferType h
  let mut reusableTgt? : Option Expr := none
  for d? in decl.lctx.decls do
    if let some d := d? then
      if d.isLet && d.kind == .implDetail &&
          d.userName.eraseMacroScopes.toString.startsWith "_obt_tgt" &&
          !h.containsFVar d.fvarId then
        if (← instantiateMVars d.value) == target then
          reusableTgt? := some (mkFVar d.fvarId)

  let clearHyp (gSub : MVarId) : OptionT TermElabM MVarId := do
    if h.isFVar then
      let cleared ← gSub.tryClear h.fvarId!
      guard (cleared != gSub)
      return cleared
    else
      return gSub

  let mkLeaf (baseLCtx : LocalContext) (baseInsts : LocalInstances)
      (ctx : Array CtxEntry) (leaves : Array LeafBind) : OptionT TermElabM (Expr × MVarId) := do
    let rec enterCtx (i : Nat) (fvars : Array Expr) (goalSubst : Array Expr) : OptionT TermElabM (Expr × MVarId) := do
      if hi : i < ctx.size then
        match ctx[i] with
        | .lam _ _ _ _ _ nm dom =>
          withLocalDeclD nm (dom.instantiateRev goalSubst) fun fv =>
            enterCtx (i + 1) (fvars.push fv) (goalSubst.push fv)
        | .letDecl _ _ nm dom val =>
          let valGoal := val.instantiateRev goalSubst
          withLetDecl nm (dom.instantiateRev fvars) (val.instantiateRev fvars) fun fv =>
            enterCtx (i + 1) (fvars.push fv) (goalSubst.push valGoal)
      else
        let mut items : Array GoalItem := #[]
        for e in ctx, fv in fvars do
          if let .lam true ord sq keep ref _ _ := e then
            items := items.push (.ctxVar ord sq keep ref fv)
        for lf in leaves do
          let propTy := lf.ty.instantiateRev (goalSubst.extract 0 lf.dTy)
          let argVal := lf.val.instantiateRev (fvars.extract 0 lf.dVal)
          items := items.push (.leafProj lf.ord lf.seq lf.ref lf.name propTy argVal)
        items := items.qsort fun a b =>
          let (ao, asq) := a.key
          let (bo, bsq) := b.key
          if ao != bo then ao < bo else asq < bsq
        let mut live : CollectFVars.State := {}
        let mut keepFlags : Array Bool := Array.replicate items.size false
        let mut idx := items.size
        while idx > 0 do
          idx := idx - 1
          match items[idx]! with
          | .ctxVar _ _ keepAlways _ fv =>
            let fvid := fv.fvarId!
            if keepAlways || live.fvarSet.contains fvid then
              keepFlags := keepFlags.set! idx true
              let ldecl ← fvid.getDecl
              live := collectExprFVars ldecl.type live
          | .leafProj _ _ _ _ propTy _ =>
            keepFlags := keepFlags.set! idx true
            live := collectExprFVars propTy live
        let rec buildGoal (kIdx : Nat) (keptFVars : Array Expr) (callArgs : Array Expr) (keptRefs : Array Syntax) :
            OptionT TermElabM (Expr × MVarId) := do
          if kIdx < items.size then
            if !keepFlags[kIdx]! then
              buildGoal (kIdx + 1) keptFVars callArgs keptRefs
            else
              match items[kIdx]! with
              | .ctxVar _ _ _ ref fv =>
                buildGoal (kIdx + 1) (keptFVars.push fv) (callArgs.push fv) (keptRefs.push ref)
              | .leafProj _ _ ref nm propTy argVal =>
                withLocalDeclD nm propTy fun pfv =>
                  buildGoal (kIdx + 1) (keptFVars.push pfv) (callArgs.push argVal) (keptRefs.push ref)
          else
            let kTy ← mkForallFVars keptFVars target (usedLetOnly := false)
            let k ← mkFreshExprMVarAt baseLCtx baseInsts kTy .syntheticOpaque tag
            let (xs, gNext) ← k.mvarId!.introNP keptFVars.size
            gNext.withContext do
              for ref in keptRefs, x in xs do
                if ref.isIdent then liftM (Term.addLocalVarInfo ref (mkFVar x))
            let app := mkAppN k callArgs
            return (app.abstract fvars, gNext)
        buildGoal 0 #[] #[] #[]
    enterCtx 0 #[] #[]

  let tHead ← liftM (exposeHead env hTy)
  let tryPureAnd : OptionT TermElabM (Expr × MVarId × Bool) := do
    let (body, gSub, usedPF) ← if h.isFVar then
      elabDirect env none #[] #[] 0 [⟨pat, 0, tHead, 0, h⟩] (mkLeaf decl.lctx decl.localInstances)
    else
      let hNm ← mkFreshUserName `_h
      let ctx0 := #[CtxEntry.letDecl 0 0 hNm hTy h]
      let (inner, gSub, usedPF) ← elabDirect env none ctx0 #[] 1 [⟨pat, 0, tHead, 1, mkBVar 0⟩]
        (mkLeaf decl.lctx decl.localInstances)
      pure (.letE hNm hTy h inner false, gSub, usedPF)
    if usedPF then
      failure
    let gFinal ← clearHyp gSub
    return (body, gFinal, false)
  let mkPF : OptionT TermElabM (Expr × MVarId) := do
    match reusableTgt? with
    | some tgtFV =>
      let (fn, gSub, _) ← elabPF env tgtFV #[] #[] 0 pat tHead [] (mkLeaf decl.lctx decl.localInstances)
      let gFinal ← clearHyp gSub
      return (.app fn h, gFinal)
    | none =>
      let tgtNm ← mkFreshUserName `_obt_tgt
      withLetDecl tgtNm (.sort .zero) target (kind := .implDetail) fun tgtFV => do
        let lctxWithTgt ← getLCtx
        let instsWithTgt ← getLocalInstances
        let (fn, gSub, _) ← elabPF env tgtFV #[] #[] 0 pat tHead [] (mkLeaf lctxWithTgt instsWithTgt)
        let gFinal ← clearHyp gSub
        let appExpr ← instantiateMVars (.app fn h)
        let body ← liftM (mkLetFVars #[tgtFV] appExpr (usedLetOnly := false))
        return (body, gFinal)
  let (proofTerm, gNext) ← if tHead.isAppOfArity ``And 2 then
    let savedInner ← liftM (m := TermElabM) saveState
    let r? ← liftM (m := TermElabM) tryPureAnd.run
    if let some (body, gFinal, false) := r? then
      pure (body, gFinal)
    else
      liftM (m := TermElabM) savedInner.restore
      mkPF
  else
    mkPF

  g.assign proofTerm
  return gNext

private partial def countExists (env : Environment) (e : Expr) (rem : Nat) : MetaM Nat := do
  if rem == 0 then return 0
  if let .app (.app (.const ``Exists _) α) f := e then
    if rem == 1 then return 1
    let more ← withLocalDeclD (← mkFreshUserName `_pk_c) α fun fv => do
      let body ← exposeHead env (f.beta #[fv])
      if body.isLet then return 0
      countExists env body (rem - 1)
    return more + 1
  return 0

private def chooseExBlock (k : Nat) : Nat :=
  if k >= 12 then 12
  else if k >= 8 then 8
  else if k >= 6 then 6
  else if k >= 4 then 4
  else if k >= 3 then 3
  else if k >= 2 then 2
  else 1

private def chooseAndBlock (nSlots : Nat) : Nat :=
  if nSlots >= 12 then 12
  else if nSlots >= 8 then 8
  else if nSlots >= 6 then 6
  else if nSlots >= 4 then 4
  else if nSlots >= 3 then 3
  else 2

private partial def peelExists (env : Environment) (rem : Nat) (cur : Expr)
    (symFVars : Array Expr) (domLams : Array Expr) (lvls : List Level) :
    MetaM (List Level × Array Expr × Expr) := do
  if rem == 0 then
    let pLam ← mkLambdaFVars symFVars cur
    return (lvls, domLams, pLam)
  let .app (.app (.const ``Exists [uLvl]) α) f := cur
    | throwError "pack: 期望 Exists"
  let domLam ← mkLambdaFVars symFVars α
  withLocalDeclD (← mkFreshUserName `_pk_x) α fun fv => do
    let rawNext := f.beta #[fv]
    let next ← if rem > 1 then exposeHead env rawNext else pure rawNext
    peelExists env (rem - 1) next (symFVars.push fv) (domLams.push domLam) (lvls ++ [uLvl])

private partial def peelAnd (env : Environment) (maxAnd : Nat) (cur : Expr)
    (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
  if acc.size >= maxAnd then
    return acc
  if cur.isAppOfArity ``And 2 then
    let p := cur.appFn!.appArg!
    let r := cur.appArg!
    let acc' := acc.push (p, r)
    if acc'.size >= maxAnd then
      return acc'
    let r' ← exposeHead env r
    if !r'.isLet && r'.isAppOfArity ``And 2 then
      return ← peelAnd env maxAnd r' acc'
    else
      return acc'
  return acc

/-- 按块构造存在与合取匿名元组，避免每步重写完整剩余谓词导致的二次膨胀。 -/
syntax (name := packCtor) "pack⟨" term,* "⟩" : term

private partial def elabPack (elems : List Term) (expected : Expr) : TermElabM Expr := do
  let expected ← instantiateMVars expected
  unless ← isProp expected do
    match elems with
    | [single] => return ← Term.elabTermEnsuringType single expected
    | _ => return ← Term.elabTermEnsuringType (← `(⟨$(elems.toArray),*⟩)) expected
  match elems with
  | [] => throwError "pack: 空构造参数列"
  | [single] =>
    match single with
    | `(⟨$sub,*⟩) =>
      if sub.getElems.size >= 2 then
        elabPack sub.getElems.toList expected
      else
        Term.elabTermEnsuringType single expected
    | `(pack⟨$sub,*⟩) =>
      if sub.getElems.size >= 2 then
        elabPack sub.getElems.toList expected
      else
        Term.elabTermEnsuringType single expected
    | _ => Term.elabTermEnsuringType single expected
  | _ =>
    let env ← getEnv
    let exp ← exposeHead env expected
    if let .letE _ dom val body _ := exp then
      let freshNm ← mkFreshUserName `_pk_let
      let savedLet ← saveState
      let (hasMVar, wrapped) ← withLetDecl freshNm dom val (kind := .implDetail) fun fv => do
        let inner ← elabPack elems (body.instantiate1 fv)
        let inner ← instantiateMVars inner
        if inner.hasExprMVar then
          return (true, inner)
        else
          let w ← liftM (mkLetFVars #[fv] inner (usedLetOnly := false))
          return (false, w)
      if hasMVar then
        savedLet.restore
        return ← elabPack elems (body.instantiate1 val)
      else
        return wrapped
    else if exp.isAppOfArity ``Exists 2 then
      let maxEx := min (elems.length - 1) 12
      let avail ← countExists env exp maxEx
      let b := chooseExBlock avail
      let (lvls, domLams, pLam) ← peelExists env b exp #[] #[] []
      let mut wVals : Array Expr := #[]
      for idx in [:b] do
        let wTy ← instantiateMVars (domLams[idx]!.beta wVals)
        let w ← withRef elems[idx]! <| elabPack [elems[idx]!] wTy
        wVals := wVals.push w
      let bodyTy ← instantiateMVars (pLam.beta wVals)
      let restVal ← elabPack (elems.drop b) bodyTy
      let domLams ← domLams.mapM instantiateMVars
      let pLam ← instantiateMVars pLam
      let wVals' ← wVals.mapM instantiateMVars
      let restVal ← instantiateMVars restVal
      let thmNm := match b with
        | 12 => ``pf_ex12 | 8 => ``pf_ex8 | 6 => ``pf_ex6
        | 4 => ``pf_ex4 | 3 => ``pf_ex3 | 2 => ``pf_ex2 | _ => ``pf_ex1
      let raw := mkAppN (mkConst thmNm lvls) (domLams ++ #[pLam] ++ wVals' ++ #[restVal])
      Term.ensureHasType expected raw
    else if exp.isAppOfArity ``And 2 then
      let maxAnd := min (elems.length - 1) 11
      let layers ← peelAnd env maxAnd exp #[]
      let b := chooseAndBlock (layers.size + 1)
      let leftProps := (layers.extract 0 (b - 1)).map Prod.fst
      let tailProp := layers[b - 2]!.2
      let mut hVals : Array Expr := #[]
      for idx in [:(b - 1)] do
        let pTy ← instantiateMVars leftProps[idx]!
        let hv ← withRef elems[idx]! <| elabPack [elems[idx]!] pTy
        hVals := hVals.push hv
      let tailTy ← instantiateMVars tailProp
      let restVal ← elabPack (elems.drop (b - 1)) tailTy
      let allProps ← (leftProps.push tailProp).mapM instantiateMVars
      let allProofs ← (hVals.push restVal).mapM instantiateMVars
      let thmNm := match b with
        | 12 => ``pf_and12 | 8 => ``pf_and8 | 6 => ``pf_and6
        | 4 => ``pf_and4 | 3 => ``pf_and3 | _ => ``pf_and2
      let raw := mkAppN (mkConst thmNm []) (allProps ++ allProofs)
      Term.ensureHasType expected raw
    else
      Term.elabTermEnsuringType (← `(⟨$(elems.toArray),*⟩)) expected

@[term_elab packCtor] def elabPackCtor : Term.TermElab := fun stx expectedType? => do
  let `(pack⟨$ts,*⟩) := stx | throwUnsupportedSyntax
  let fallback := do Term.elabTerm (← `(⟨$ts,*⟩)) expectedType?
  let some exp := expectedType? | return ← fallback
  let exp ← instantiateMVars exp
  unless (← isProp exp) && ts.getElems.size >= 2 do
    return ← fallback
  let saved ← saveState
  try
    let res ← elabPack ts.getElems.toList exp
    let res ← instantiateMVars res
    Meta.check res
    return res
  catch _ =>
    saved.restore
    fallback

/-- 按块构造 `exact ⟨...⟩`，压平长存在/合取证明的谓词体积。 -/
macro "exact_pack" "⟨" ts:term,* "⟩" : tactic => `(tactic| exact pack⟨$ts,*⟩)

/-- 按块构造 `refine ⟨...⟩`，保留原 `?_` 子目标次序。 -/
macro "refine_pack" "⟨" ts:term,* "⟩" : tactic => `(tactic| refine pack⟨$ts,*⟩)

/-- 批量拆解命题目标中的 `∃`、`∧` 见证，支持名字、`_` 与嵌套元组。
    `rfl`、分支、带类型标注的模式和依赖原假设的上下文沿用原生 `obtain`。 -/
syntax (name := obtainDep) "obtain_dep" (ppSpace rcasesPatMed)? (" : " term)? (" := " term,+)? : tactic

@[tactic obtainDep] def evalObtainDep : Tactic := fun stx => withMainContext do
  let `(tactic| obtain_dep $[$pat:rcasesPatMed]? $[: $ty]? $[:= $values,*]?) := stx
    | throwUnsupportedSyntax
  let native : TSyntax `tactic :=
    ⟨(stx.setKind ``Lean.Parser.Tactic.obtain).setArg 0 (mkAtomFrom stx[0] "obtain")⟩
  let some (p, _) := pat.bind (parsePatAux ·.raw 0) | return ← evalTactic native
  let .pair .. := p | return ← evalTactic native
  let some vs := values | return ← evalTactic native
  unless ty.isNone && vs.getElems.size == 1 do return ← evalTactic native
  let saved ← saveState
  let g0 ← getMainGoal
  let target0 ← instantiateMVars (← g0.getType)
  let decl0 ← g0.getDecl
  let mut staleTgtIds : Array FVarId := #[]
  for d? in decl0.lctx.decls do
    if let some d := d? then
      if d.isLet && d.kind == .implDetail &&
          d.userName.eraseMacroScopes.toString.startsWith "_obt_tgt" then
        if (← instantiateMVars d.value) != target0 then
          staleTgtIds := staleTgtIds.push d.fvarId
  let g ← if staleTgtIds.isEmpty then pure g0 else g0.tryClearMany staleTgtIds
  let next? ← g.withContext do
    let h ← instantiateMVars (← Term.withSynthesize (Term.elabTerm vs.getElems[0]! none))
    (attempt g p h.consumeMData).run
  if let some next := next? then
    replaceMainGoal [next]
  else
    saved.restore
    -- 原始语法保留局部变量的身份，原生 cases 才能正确搬运依赖假设。
    evalTactic native

end YesMetaZFC.Tactic.ObtainDep
