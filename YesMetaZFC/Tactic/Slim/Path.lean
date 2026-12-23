import YesMetaZFC.Tactic.Slim.Series

/-! # 双端等式路径
两端分别沿用户给出的等式移动。只接受有向改写确实适用于当前某一端的规则。
到达共同端点后，将两条证据直接相接。遇到一般项、未定参数或位置选项就交回 Lean。
-/
open Lean Meta Elab Tactic
namespace YesMetaZFC.Tactic.Slim.Path
open Proof

structure Edge where
  id : Syntax
  val : Expr
  src : Expr
  dst : Expr
  pf : Expr

def edge? (rel : Rel) (id : Syntax) (back : Bool) : TacticM (Option Edge) := do
  let some e ← Term.isLocalIdent? id | return none
  let t := (← inferType e).consumeMData
  unless t.isApp && t.appFn!.isApp && t.appFn!.appFn! == rel.head do return none
  let a := t.appFn!.appArg!
  let b := t.appArg!
  unless a.isFVar && b.isFVar do return none
  return some <| if back then ⟨id,e,b,a,rel.symm a b e⟩ else ⟨id,e,a,b,e⟩

structure Ray where
  stop : Expr
  edges : Steps := #[]

def Ray.step (q : Ray) (e : Edge) : Ray :=
  ⟨e.dst,q.edges.push (e.dst,e.pf)⟩

def join (r : Rel) (a b : Expr) (l u : Ray) : Expr := Id.run do
  if u.edges.isEmpty then return r.join a l.edges
  let q := r.symm b l.stop (r.join b u.edges)
  if l.edges.isEmpty then return q
  return r.trans a l.stop b (r.join a l.edges) q

def record (edges : Array Edge) : TacticM Unit := do
  for e in edges do
    if (← getInfoState).enabled then
      discard <| Term.addTermInfo e.id e.val (lctx? := ← getLCtx)

/-- 单层函数同余只在载体与函数域都能从原表达式直接读出时触发。 -/
def map? (r : Rel) (a b : Expr) (id : Syntax) (back : Bool) : TacticM (Option Expr) := do
  let .eq v β := r | return none
  unless a.isApp && b.isApp && a.appFn! == b.appFn! &&
      a.appArg!.isFVar && b.appArg!.isFVar do return none
  let f := a.appFn!
  let t := (← inferType f).consumeMData
  unless t.isForall && !t.bindingBody!.hasLooseBVars && t.bindingBody! == β do return none
  let α := t.bindingDomain!
  let u ← getLevel α
  let some e ← edge? (.eq u α) id back | return none
  let x := a.appArg!
  let y := b.appArg!
  let h ← if e.src == x && e.dst == y then pure e.pf
    else if e.src == y && e.dst == x then pure ((Rel.eq u α).symm y x e.pf)
    else return none
  record #[e]
  return some (mkApp6 (mkConst ``congrArg [u,v]) α β x y f h)

/-- `rw` 保持顺序，`simp only` 在无冲突的单出边图上允许交错排列。 -/
def against? (t : Expr) (rs : Array Syntax) (isSimp : Bool) : TacticM (Option Expr) := do
  if rs.isEmpty then return none
  let i := if isSimp then 2 else 1
  if isSimp && (!rs[0]!.isOfKind ``Lean.Parser.Tactic.simpLemma || !rs[0]![0].isNone) then return none
  unless rs[0]![i].isIdent do return none
  let some (r,a,b) := relation? t | return none
  if t.hasMVar then return none
  unless a.isFVar && b.isFVar do
    if rs.size == 1 then return ← map? r a b rs[0]![i] (!rs[0]![i-1].isNone)
    return none
  let mut x : Ray := {stop := a}
  let mut y : Ray := {stop := b}
  let mut edges := #[]
  let mut table : Std.HashMap Expr Edge := {}
  for s in rs do
    if isSimp && (!s.isOfKind ``Lean.Parser.Tactic.simpLemma || !s[0].isNone) then return none
    let some e ← edge? r s[i] (!s[i-1].isNone) | return none
    edges := edges.push e
    if isSimp then
      if table.contains e.src || e.src == e.dst then return none
      table := table.insert e.src e
    else
      if x.stop == y.stop then return none
      if x.stop == e.src then x := x.step e
      else if y.stop == e.src then y := y.step e
      else return none
  if isSimp then
    for _ in [:edges.size] do
      if x.stop == y.stop then return none
      if let some e := table[x.stop]? then
        table := table.erase x.stop
        x := x.step e
      else if let some e := table[y.stop]? then
        table := table.erase y.stop
        y := y.step e
      else return none
  if x.stop != y.stop then return none
  if isSimp && edges.any (·.src == x.stop) then return none
  record edges
  return some (join r a b x y)

def direct? (rs : Array Syntax) (isSimp : Bool) : TacticM (Option Expr) := do
  against? (← getMainTarget) rs isSimp

/-- 若两侧只是同一谓词的一次取值，先合成路径，最后只搬运一次。 -/
def transfer? (t : Expr) (arg : Syntax) (items : Syntax) : TacticM (Option Expr) := do
  unless arg.isIdent && t.isApp && t.appArg!.isFVar && !items.isNone do return none
  let rs := items[0][1]
  if rs.getNumArgs == 0 || !rs[0].isOfKind ``Lean.Parser.Tactic.simpLemma ||
      !rs[0][2].isIdent || !rs[0][2].getId.getPrefix.isAnonymous then return none
  let some h ← Term.isLocalIdent? arg | return none
  let v := (← inferType h).consumeMData
  unless v.isApp && t.appFn! == v.appFn! && v.appArg!.isFVar && t != v do return none
  let f := t.appFn!
  let ft := (← inferType f).consumeMData
  unless ft.isForall && ft.bindingBody!.isProp do return none
  let α := ft.bindingDomain!
  let u ← getLevel α
  let a := t.appArg!
  let b := v.appArg!
  let eq := mkApp3 (mkConst ``Eq [u]) α a b
  let some p ← against? eq rs.getSepArgs true | return none
  discard <| Term.addTermInfo arg h (lctx? := ← getLCtx)
  return some (mkApp6 (mkConst ``Eq.substr [u]) α f b a p h)

end YesMetaZFC.Tactic.Slim.Path
