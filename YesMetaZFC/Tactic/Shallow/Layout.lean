import YesMetaZFC.Tactic.Shallow.Plan
import YesMetaZFC.SetTheory.Shallow.Algebra
import YesMetaZFC.SetTheory.Shallow.Collection
import YesMetaZFC.SetTheory.Shallow.Order
import YesMetaZFC.SetTheory.Shallow.Selection

/-! # 内部参数的位置、守卫和见证
局部匹配和闭句生成共用这份布局。每个关系只记录模型中的谓词和实参，闭句出口另查满足性定理。
-/
namespace YesMetaZFC.Tactic.Shallow
open Lean SetTheory SetTheory.Shallow

inductive Relation where
  | plainPred (pred sat : Name)
  | selected (pred sat : Name)
  | mem | sub | disj | eq | nonempty | fn | inj | surj | edge | rel | pre | part | preserves | reflects
  | identity | constant
  | binary | assoc | comm | unit | leftInv | eval₂
  | inter | union | diff | power | image | preimage | singleton | empty | comp | inverse
  deriving Inhabited, Repr, BEq

def Relation.head : Relation → Name
  | .plainPred pred _ | .selected pred _ => pred
  | .identity => ``Identity_d
  | .constant => ``Constant_d
  | .binary => ``Binary_d
  | .assoc => ``Assoc_d
  | .comm => ``Comm_d
  | .unit => ``Unit_d
  | .leftInv => ``LeftInv_d
  | .eval₂ => ``Eval₂_d
  | .rel => ``Rel_d
  | .preserves => ``Preserves_d
  | .reflects => ``Reflects_d
  | .pre => ``Pre_d
  | .part => ``Part_d
  | .mem => ``Structure.mem
  | .sub => ``Structure.MemberSubset
  | .disj => ``Structure.IsDisjoint
  | .eq => ``Eq
  | .nonempty => ``Nonempty_d
  | .fn => ``Structure.IsSetFunctionFromTo
  | .inj => ``Structure.IsSetInjective
  | .surj => ``Structure.IsSetSurjectiveOnto
  | .edge => ``Structure.PairMember
  | .inter => ``Inter_d
  | .union => ``Structure.IsUnionOfTwo
  | .diff => ``Diff_d
  | .power => ``Structure.IsPowerSetOf
  | .image => ``Image_d
  | .preimage => ``Preimage_d
  | .singleton => ``Structure.IsSingletonOf
  | .empty => ``Empty_d
  | .inverse => ``Reverse_d
  | .comp => ``Comp_d

def Relation.pair : Relation → Bool
  | .selected .. | .identity | .constant | .binary | .assoc | .comm | .unit | .leftInv | .eval₂
  | .preserves | .reflects | .rel | .pre | .part | .fn | .inj | .surj | .edge | .image | .preimage | .comp | .inverse => true
  | _ => false

structure Atom where
  rel : Relation
  ids : Array Nat
  deriving Inhabited, Repr

inductive Statement where
  | atom (a : Atom)
  | neg (p : Statement)
  | conj (p q : Statement)
  | disj (p q : Statement)
  | imp (p q : Statement)
  | iff (p q : Statement)
  | plain (all : Bool) (x : Nat) (body : Statement)
  | quant (all : Bool) (x a : Nat) (body : Statement)
  | value (i : Nat) (e : Atom) (body : Statement)
  deriving Inhabited, Repr

def Plan.domain (p : Plan) (i : Nat) : Nat :=
  match p.nodes[i]!.sort with
  | .le a | .orderMap a _ _ | .algebra a _ | .emb a _ | .equiv a _ | .rel a _ | .pre a | .part a | .set a | .family a | .collection a _ | .query a _ | .map a _ | .point a => a
  | .carrier => i

def Plan.codomain (p : Plan) (i : Nat) : Nat :=
  match p.nodes[i]!.sort with
  | .collection _ (some b) | .orderMap _ b _ | .map _ b | .emb _ b | .equiv _ b | .rel _ b => b
  | _ => p.domain i

def Node.scopedValue (n : Node) : Bool :=
  [Op.bound, .dependent, .boundProduct].contains n.op

/-- 按绑定深度安放函数值。二元运算必须等到两个实参都进入作用域。 -/
def Plan.boundValues (p : Plan) (i : Nat) : Array Nat := Id.run do
  let mut scopes : Array (Option Nat) := #[]
  let mut values := #[]
  for n in p.nodes, j in [:p.nodes.size] do
    let owner := if n.op == .bound then some j else n.deps.foldl (fun o k => max o scopes[k]!) none
    scopes := scopes.push owner
    if n.op != .bound && owner == some i then values := values.push j
  return values

def Plan.evalAtom (p : Plan) (j : Nat) : Atom := Id.run do
  let n := p.nodes[j]!
  let d := n.deps
  if n.op == .boundProduct || n.op == .product then
    return ⟨.eval₂, #[d[0]!, d[1]!, d[2]!, j]⟩
  return ⟨.edge, #[d[1]!, j, d[0]!]⟩

def Plan.under (p : Plan) (x : Nat) (y : Option Nat) (q : Statement) (bounded := false) : Statement :=
  let ids := p.boundValues x ++ (y.map p.boundValues).getD #[]
  ids.foldr (fun j r =>
    let e := p.evalAtom j
    if bounded && p.nodes[j]!.op == .dependent then
      Statement.quant false j (p.domain j) (.conj (.atom e) r)
    else Statement.value j e r) q

private def Plan.toStmt (p : Plan) (bounded : Bool) : Claim → Statement
  | .query all x t s f =>
    let guard := match f with
      | none => Atom.mk .sub #[x,s.get!]
      | some k => ⟨.selected ``Covers_d ``covers_sat_l,#[k,s.getD (p.domain k),x]⟩
    let q := Statement.atom ⟨.mem,#[x,t]⟩
    if all then .plain true x (.imp (.atom guard) q) else .value x guard q
  | .post _ _ body => p.toStmt bounded body
  | .fiber w x y method body =>
    let q := p.under x y (p.toStmt true body) true
    let a := p.domain x
    match y with
    | none => .value w ⟨.sub,#[w,a]⟩ (.quant true x a q)
    | some i =>
      let b := p.domain i
      let edge := Statement.atom ⟨.edge,#[x,i,w]⟩
      let test := if method == .graph then Statement.iff q edge else Statement.imp edge q
      .value w ⟨.fn,#[w,a,b]⟩ (.quant true x a (.quant true i b test))
  | .selected pred sat _ _ ids _ => .atom ⟨.selected pred sat, ids⟩
  | .bit x s | .mem x s => .atom ⟨.mem, #[x,s]⟩
  | .sub s t => .atom ⟨.sub, #[s,t]⟩
  | .disj s t => .atom ⟨.disj, #[s,t]⟩
  | .eq x y => .atom ⟨.eq, #[x,y]⟩
  | .nonempty s | .inhabited s => .atom ⟨.nonempty, #[s]⟩
  | .edge r x y => .atom ⟨.edge, #[x,y,r]⟩
  | .inj f => .atom ⟨.inj, #[f]⟩
  | .surj f => .atom ⟨.surj, #[f,p.domain f,p.codomain f]⟩
  | .neg q => .neg (p.toStmt bounded q)
  | .packed _ _ q => p.toStmt bounded q
  | .conj a b => .conj (p.toStmt bounded a) (p.toStmt bounded b)
  | .disjunction a b => .disj (p.toStmt bounded a) (p.toStmt bounded b)
  | .imp a b => .imp (p.toStmt bounded a) (p.toStmt bounded b)
  | .iff a b | .propEq a b => .iff (p.toStmt bounded a) (p.toStmt bounded b)
  | .within all i h body => .quant all i h (p.under i none (p.toStmt bounded body) bounded)
  | .quant all i body =>
    let q := p.under i none (p.toStmt bounded body) bounded
    if p.direct then .plain all i q else .quant all i (p.domain i) q

def Plan.statement (p : Plan) (q : Claim) (bounded := false) := p.toStmt bounded q

/-- 输入集合用子集守卫。一个派生对象若需要两份证据，依照存在定理中的顺序排列。 -/
def Plan.conditions (p : Plan) (i : Nat) : Array Atom := Id.run do
  let n := p.nodes[i]!
  let d := n.deps
  let a := p.domain i
  if p.direct && n.op == .input then return #[]
  let fn := (⟨.fn, #[i,a,p.codomain i]⟩ : Atom)
  return match n.op with
  | .input =>
    match n.sort with
    | .carrier | .query .. => #[]
    | .collection _ none => #[⟨.plainPred ``Sets_d ``sets_sat_l,#[i,a]⟩]
    | .collection _ (some b) => #[⟨.selected ``Graphs_d ``graphs_sat_l,#[i,a,b]⟩]
    | .set _ | .family _ => #[⟨.sub, #[i,a]⟩]
    | .point _ => #[⟨.mem, #[i,a]⟩]
    | .map .. => #[fn]
    | .emb .. => #[fn, ⟨.inj, #[i]⟩]
    | .equiv .. => #[fn, ⟨.inj, #[i]⟩, ⟨.surj, #[i,a,p.codomain i]⟩]
    | .algebra _ laws => Id.run do
      let mut out : Array Atom := #[⟨.binary, #[i,a]⟩]
      if laws.assoc then out := out.push ⟨.assoc, #[i,a]⟩
      if laws.comm then out := out.push ⟨.comm, #[i,a]⟩
      if laws.unit then out := out.push ⟨.unit, #[i,a,d[0]!]⟩
      if laws.inv then out := out.push ⟨.leftInv, #[i,a,d[0]!,d[1]!]⟩
      return out
    | .rel .. => #[⟨.rel, #[i,a,p.codomain i]⟩]
    | .le _ => #[⟨.rel, #[i,a,a]⟩]
    | .orderMap _ b kind =>
      let maps := #[i,d[0]!,d[1]!]
      match kind with
      | .hom => #[fn, ⟨.preserves, maps⟩]
      | .embedding => #[fn, ⟨.inj, #[i]⟩, ⟨.reflects, maps⟩]
      | .iso => #[fn, ⟨.inj, #[i]⟩, ⟨.surj, #[i,a,b]⟩, ⟨.reflects, maps⟩]
    | .pre _ => #[⟨.pre, #[i,a]⟩]
    | .part _ => #[⟨.part, #[i,a]⟩]
  | .reuse =>
    let e : Atom := ⟨.eq,#[i,d[0]!]⟩
    if n.sort.usesPair then #[fn,e] else #[e]
  | .univ | .bound | .dependent | .boundProduct => #[]
  | .join => #[⟨.plainPred ``Join_d ``join_sat_l,#[i,d[0]!,a]⟩]
  | .meet => #[⟨.plainPred ``Meet_d ``meet_sat_l,#[i,d[0]!,a]⟩]
  | .seq => #[⟨.selected ``Seq_d ``seq_sat_l,#[i,d[0]!,d[1]!,a]⟩]
  | .empty => #[⟨.empty, #[i]⟩]
  | .singleton => #[⟨.singleton, #[i,d[0]!]⟩]
  | .inter => #[⟨.inter, #[i,d[0]!,d[1]!]⟩]
  | .union => #[⟨.union, #[i,d[0]!,d[1]!]⟩]
  | .diff => #[⟨.diff, #[i,d[0]!,d[1]!]⟩]
  | .compl => #[⟨.diff, #[i,a,d[0]!]⟩]
  | .power => #[⟨.power, #[i,d[0]!]⟩]
  | .wholeFamily => #[⟨.power, #[i,a]⟩]
  | .image => #[⟨.image, #[i,d[0]!,d[1]!]⟩]
  | .preimage => #[⟨.preimage, #[i,d[0]!,d[1]!]⟩]
  | .range => #[⟨.image, #[i,d[0]!,p.domain d[0]!]⟩]
  | .value | .product => #[p.evalAtom i]
  | .identity => #[fn, ⟨.identity, #[i,a]⟩]
  | .constant => #[fn, ⟨.constant, #[i,a,d[0]!]⟩]
  | .inverse => #[fn, ⟨.inverse, #[i,d[0]!]⟩]
  | .comp => #[fn, ⟨.comp, #[i,d[0]!,d[1]!,a]⟩]

def Plan.inputs (p : Plan) : Array Nat :=
  (Array.range p.nodes.size).filter fun i =>
    p.nodes[i]!.op == .input && !(p.direct && p.nodes[i]!.sort == .carrier)

def Plan.witnesses (p : Plan) : Array Nat :=
  (Array.range p.nodes.size).filter fun i => ![Op.input,.univ].contains p.nodes[i]!.op && !p.nodes[i]!.scopedValue

def Plan.globals (p : Plan) : Array Nat :=
  (Array.range p.nodes.size).filter fun i =>
    !p.nodes[i]!.scopedValue && !(p.direct && p.nodes[i]!.sort == .carrier)

def Plan.assumptions (p : Plan) : Array Claim :=
  p.args.filterMap fun a => match a with | .proof q _ => some q | _ => none

/-- 与新对象无关的假设先交给模型；含运算的假设必须等相应对象出现。 -/
def Statement.needsWitness (p : Plan) : Statement → Bool
  | .atom a => a.ids.any fun i => p.witnesses.contains i
  | .neg q | .plain _ _ q | .quant _ _ _ q => q.needsWitness p
  | .value _ e q => e.ids.any (fun i => p.witnesses.contains i) || q.needsWitness p
  | .conj l r | .disj l r | .imp l r | .iff l r => l.needsWitness p || r.needsWitness p

def Plan.premises (p : Plan) (late : Bool) : Array Nat :=
  (Array.range p.assumptions.size).filter fun i =>
    (p.statement p.assumptions[i]!).needsWitness p == late

/-- 闭句和局部战术共同构造的存在结论。依赖派生对象的前提留在其作用域内。 -/
def Plan.output (p : Plan) : Statement := Id.run do
  let mut q := p.statement p.goal
  for i in (p.premises true).reverse do
    q := .imp (p.statement p.assumptions[i]!) q
  for i in p.witnesses.reverse do
    let tests := p.conditions i
    for a in (tests.drop 1).reverse do q := .conj (.atom a) q
    q := .value i tests[0]! q
  return q

def Plan.reference (p : Plan) (i : Nat) : Nat :=
  if p.nodes[i]!.op == .univ then p.domain i else i

/-- 每个输入或构造均对应一个有意义的数学习惯用名。 -/
def Plan.label (p : Plan) (i : Nat) : Name := Id.run do
  let n := p.nodes[i]!
  let stem := match n.sort with
    | .collection .. => "H"
    | .query .. => "P"
    | .carrier => "A"
    | .algebra .. => "T"
    | .map .. | .emb .. | .equiv .. | .orderMap .. => "F"
    | .pre _ | .part _ | .rel .. | .le _ => "R"
    | .point .. => "x"
    | .set _ | .family _ => if n.op == .input then "X" else "U"
  return .mkSimple (stem ++ toString i)

end YesMetaZFC.Tactic.Shallow
