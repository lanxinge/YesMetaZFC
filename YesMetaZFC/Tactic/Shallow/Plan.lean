import YesMetaZFC.SetTheory.Shallow.Basis
import Lean.Meta.Basic
import Lean.Util.CollectAxioms

/-! # 浅反射的参数、命题、内部构造及理论需求
主库只记录结构的解释器名称，由可选前端提供具体的原生对象和读法。
-/
namespace YesMetaZFC.Tactic.Shallow
open Lean Meta SetTheory.Shallow

/-- 唯一需要登记的是结构的解释及其运算律；结构上的定理无需登记。 -/
structure Algebra where
  build : Name
  assoc : Bool := false
  comm : Bool := false
  unit : Bool := false
  inv : Bool := false
  deriving BEq, Repr, Inhabited

inductive Arrow where
  | hom | embedding | iso
  deriving BEq, Repr, Inhabited

inductive SortOf where
  | carrier
  | set (a : Nat)
  | family (a : Nat)
  | collection (a : Nat) (b : Option Nat)
  | query (a : Nat) (mode : Option Bool)
  | point (a : Nat)
  | map (a b : Nat)
  | emb (a b : Nat)
  | equiv (a b : Nat)
  | rel (a b : Nat)
  | algebra (a : Nat) (laws : Algebra)
  | le (a : Nat)
  | orderMap (a b : Nat) (kind : Arrow)
  | pre (a : Nat)
  | part (a : Nat)
  deriving BEq, Repr, Inhabited

inductive Op where
  | input | reuse | join | meet | seq
  | univ | empty | singleton
  | inter | union | diff | compl
  | image | preimage | range | power | wholeFamily | identity | constant
  | value | comp | inverse | bound | dependent | product | boundProduct
  deriving BEq, Repr, Inhabited

structure Node where
  sort : SortOf
  op : Op
  deps : Array Nat := #[]
  deriving BEq, Repr, Inhabited

inductive Method where
  | separate | predicate | choose | graph | output | input | unique (arg : Nat) | descend (g f : Nat)
  deriving BEq, Repr, Inhabited

/-- 项的编号同时指向模型对象和它的原生读法。 -/
inductive Claim where
  | bit (x s : Nat)
  | mem (x s : Nat)
  | sub (s t : Nat)
  | disj (s t : Nat)
  | eq (x y : Nat)
  | inhabited (a : Nat)
  | nonempty (s : Nat)
  | edge (r x y : Nat)
  | inj (f : Nat)
  | surj (f : Nat)
  | neg (p : Claim)
  | conj (p q : Claim)
  | disjunction (p q : Claim)
  | imp (p q : Claim)
  | iff (p q : Claim)
  | propEq (p q : Claim)
  | within (all : Bool) (x h : Nat) (body : Claim)
  | quant (all : Bool) (x : Nat) (body : Claim)
  | query (all : Bool) (x p : Nat) (s f : Option Nat)
  | post (rule : Name) (ids : Array Nat) (body : Claim)
  | fiber (w x : Nat) (y : Option Nat) (method : Method) (body : Claim)
  | selected (pred sat rule : Name) (choice : Bool) (ids args : Array Nat)
  | packed (name : Name) (args : Array Nat) (field : Claim)
  deriving Repr, Inhabited

inductive Arg where
  | data (i : Nat)
  | pred (i : Nat)
  | bundle (d b : Nat)
  | onFiber (d r : Nat)
  | proof (q : Claim) (opened : Array Nat)
  deriving Repr, Inhabited

structure Plan where
  source : Name
  nodes : Array Node
  args : Array Arg
  goal : Claim
  direct : Bool
  fixed : Option Nat
  lifts : Std.HashMap Nat Nat
  demand : Basis
  internal : Nat
  explicitIds : Array Nat
  deriving Repr, Inhabited

def SortOf.usesPair : SortOf → Bool
  | .collection _ (some _) | .le .. | .orderMap .. | .algebra .. | .map .. | .emb .. | .equiv .. | .rel .. | .pre _ | .part _ => true
  | _ => false

/-- 基础理论由需要实现的项决定。集合关系本身不构造见证。 -/
private def Plan.termStrength (p : Plan) : Basis := Id.run do
  if p.nodes.any fun n => n.op == .power || n.op == .wholeFamily then return .zf
  let mut b := Basis.ext
  for n in p.nodes do
    if n.sort.usesPair then b := .pair
    match n.op with
    | .singleton => b := .pair
    | .input | .reuse | .univ | .bound | .dependent | .value | .product | .boundProduct => pure ()
    | _ => return .kp
  return b

def Plan.strength (p : Plan) : Basis :=
  if p.termStrength.level < p.demand.level then p.demand else p.termStrength

def Plan.usesPair (p : Plan) : Bool := p.nodes.any (·.sort.usesPair)

/-- 源定理与导出的推导都只能依赖 Lean 的标准逻辑基础。 -/
def checkFoundation (n : Name) : MetaM Unit := do
  let .thmInfo _ ← getConstInfo n | throwError "{n} 不是定理"
  let axioms ← collectAxioms n
  for a in axioms do
    unless [``propext, ``Quot.sound, ``Classical.choice].contains a do
      throwError "{n} 依赖额外的宿主公理 {a}，不能自动反射"

end YesMetaZFC.Tactic.Shallow
