import YesMetaZFC.Tactic.ProofNodes
import YesMetaZFC.SetTheory.FunctionSpaceConstruction
import YesMetaZFC.SetTheory.FunctionSeparation
import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.KP.OrdinalCore
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Substitution

run_cmd ProofNodes.collect `YesMetaZFC

/-! # 有限赋值及闭公式有界性 -/
namespace YesMetaZFC.SetTheory.Witness

open Definitional.Project
universe u

/-- 用二分树解释一个有限参数行，两个分支沿用相同的整体下标。 -/
def row_at {α : Type u} {n : Nat} (cut : Nat) (l r : Fin n → α) (i : Fin n) : α :=
  cond (Nat.ble i.val cut) (l i) (r i)

/-- 把一整行放到另一行后面。取出任意一行只需一份函数等式。 -/
def row_cat {α : Type u} {m n} (l : Fin m → α) (r : Fin n → α) (j : Fin (m+n)) : α :=
  if h : j.val < n then r ⟨j.val,h⟩ else l ⟨j.val-n,by omega⟩

def row_left {m k} (n : Nat) (e : Fin k → Fin m) (i : Fin k) : Fin (m+n) :=
  (e i).addNat n

def row_right {n k} (m : Nat) (e : Fin k → Fin n) (i : Fin k) : Fin (m+n) :=
  ⟨(e i).val,Nat.lt_of_lt_of_le (e i).isLt (Nat.le_add_left n m)⟩

theorem row_left_l {α : Type u} {m n k} (l : Fin m → α) (r : Fin n → α)
    (e : Fin k → Fin m) (v : Fin k → α) (h : (fun i => l (e i)) = v) :
    (fun i => row_cat l r (row_left n e i)) = v := by
  subst v
  funext i
  simp [row_cat,row_left,Nat.not_lt_of_ge (Nat.le_add_left n (e i).val)]

theorem row_right_l {α : Type u} {m n k} (l : Fin m → α) (r : Fin n → α)
    (e : Fin k → Fin n) (v : Fin k → α) (h : (fun i => r (e i)) = v) :
    (fun i => row_cat l r (row_right m e i)) = v := by
  subst v
  funext i
  simp [row_cat,row_right]

/-- 有限坐标行进入已有 TermVector 谓词时仍表示同一份赋值。 -/
theorem row_eval_l {M : Structure.{u}} {m d} (ρ : Env M d) (v : Fin m → Term d) :
    (Definitional.TermVector.ofFn v).evalEnv ρ =
      (⟨fun j => (v j).eval ρ,ρ.free⟩ : Env M m) := by
  rw [Env.mk.injEq]
  refine ⟨funext fun i => ?_,rfl⟩
  change Definitional.Term.eval ρ ((Definitional.TermVector.ofFn v).get i) = _
  rw [Definitional.TermVector.get_ofFn]

theorem row_closed_l {m d} (e : Fin m → Fin d) :
    (Definitional.TermVector.ofFn fun j => .bound (e j)).FreeClosed :=
  (Definitional.TermVector.ofFn_freeClosed _).mpr fun _ => rfl

abbrev Code (d : Nat) := Definitional.ClosedFormula coreSignature 1 d

namespace Skew
variable {α : Type u}

/-- 一块存储连续位置上的对象。等长的两块与新首项组成下一层满二叉树。 -/
structure Block (α : Type u) where
  len : Nat
  atPos : Nat → α
def single (x : α) : Block α := ⟨1, fun _ => x⟩
def branch (i n : Nat) (a b : α) : α := cond (Nat.ble n i) b a

theorem branch_eq (i n : Nat) (a b : α) : branch i n a b = if i < n then a else b := by
  simp only [branch, Bool.cond_eq_ite, Nat.ble_eq, ← Nat.not_lt, ite_not]

def join (x : α) (l r : Block α) : Block α :=
  ⟨l.len + r.len + 1, fun
    | 0 => x
    | i+1 => branch i l.len (l.atPos i) (r.atPos (i-l.len))⟩

def push (x : α) : List (Block α) → List (Block α)
  | l :: r :: tail =>
    if l.len = r.len then join x l r :: tail else single x :: l :: r :: tail
  | xs => single x :: xs

def get (z : α) : List (Block α) → Nat → α
  | [], _ => z
  | b :: bs, i => branch i b.len (b.atPos i) (get z bs (i-b.len))

theorem get_zero (z x : α) (s : List (Block α)) : get z (push x s) 0 = x := by
  match s with
  | [] | [_] => simp [push,get,single,branch_eq]
  | a :: b :: bs =>
    simp only [push]
    split <;> simp [get,join,single,branch_eq]

theorem get_push (z x : α) (s : List (Block α)) (i : Nat) :
    get z (push x s) (i+1) = get z s i := by
  match s with
  | [] | [_] => simp [push,get,single,branch_eq]
  | a :: b :: bs =>
    simp only [push]
    split
    · simp only [get,branch_eq,join,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
      by_cases h : i < a.len
      · simp [h,show i < a.len+b.len by omega]
      by_cases e : i-a.len < b.len
      · simp [h,e,show i < a.len+b.len by omega]
      · simp [h,e,show ¬i < a.len+b.len by omega,Nat.sub_sub]
    · simp [get,single,branch_eq]

/-- 栈顶单独取用，后面的二进制行按需合并。 -/
inductive Cache (α : Type u) where
  | empty
  | head (x : α) (tail : List (Block α))

def Cache.pack : Cache α → List (Block α)
  | .empty => []
  | .head x s => push x s
def Cache.add (x : α) (s : Cache α) : Cache α := .head x s.pack

def Cache.lookup (z : α) : Cache α → Nat → α
  | .empty,_ => z
  | .head x _,0 => x
  | .head _ s,i+1 => get z s i

theorem Cache.advance (z x : α) (s : Cache α) (i : Nat) :
    (s.add x).lookup z (i+1) = s.lookup z i := by
  cases s with
  | empty => rfl
  | head y s => cases i <;> simp [add, lookup, pack, get_zero, get_push]

end Skew

abbrev Stack (M : Structure.{u}) := Skew.Cache M.Domain

def values {M : Structure.{u}} {n} (τ : Env M n) (k : Nat)
    (s : Stack M) (i : Fin (n+k)) : M.Domain :=
  if h : i.val < k then Skew.Cache.lookup (τ.free 0) s i.val else τ.bound ⟨i.val-k, by omega⟩

structure Tail {M : Structure.{u}} {n k} (τ : Env M n) (s : Stack M) (ρ : Env M (n+k)) : Prop where
  val : ∀ i, values τ k s i = ρ.bound i
  free : τ.free = ρ.free

theorem Tail.start {M : Structure.{u}} {n} (τ : Env M n) : Tail (k := 0) τ .empty τ := by
  constructor
  · intro i; simp [values]
  · rfl

theorem Tail.push {M : Structure.{u}} {n k} {τ : Env M n} {s : Stack M} {ρ : Env M (n+k)}
    (e : Tail (k := k) τ s ρ) (x : M.Domain) :
    Tail (k := k+1) τ (s.add x) (ρ.push x) := by
  refine ⟨?_,e.free⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change values τ (k+1) (s.add x) 0 = x
    simp [values,Skew.Cache.add,Skew.Cache.lookup]
  · change values τ (k+1) (s.add x) j.succ = ρ.bound j
    rw [← e.val]
    simp only [values,Fin.val_succ,Nat.succ_lt_succ_iff,Skew.Cache.advance,Nat.succ_sub_succ_eq_sub]

/-- 读法对所有与原赋值相符的参数行和栈成立，允许在任意量词下复用同一棵语法树。 -/
structure View (M : Structure.{u}) (n k : Nat) where
  code : Code (n+k)
  test : Env M n → Stack M → Prop
  read : ∀ τ s ρ, Tail (k := k) τ s ρ →
    (Definitional.ClosedFormula.denote (M := M) code ρ.bound ↔ test τ s)

namespace View
variable {M : Structure.{u}} {n k : Nat}

def mem (i j : Fin (n+k)) : View M n k where
  code := .mem i j
  test τ s := M.mem (values τ k s i) (values τ k s j)
  read τ s ρ e := by rw [e.val, e.val]; rfl
def neg (p : View M n k) : View M n k :=
  ⟨.neg p.code, fun τ s => ¬ p.test τ s,
    fun τ s ρ e => not_congr (p.read τ s ρ e)⟩
def conj (p q : View M n k) : View M n k :=
  ⟨.conj p.code q.code, fun τ s => p.test τ s ∧ q.test τ s,
    fun τ s ρ e => and_congr (p.read τ s ρ e) (q.read τ s ρ e)⟩
def disj (p q : View M n k) : View M n k :=
  ⟨.disj p.code q.code, fun τ s => p.test τ s ∨ q.test τ s,
    fun τ s ρ e => or_congr (p.read τ s ρ e) (q.read τ s ρ e)⟩
def imp (p q : View M n k) : View M n k :=
  ⟨.imp p.code q.code, fun τ s => p.test τ s → q.test τ s,
    fun τ s ρ e => imp_congr (p.read τ s ρ e) (q.read τ s ρ e)⟩
def iff (p q : View M n k) : View M n k :=
  ⟨.iff p.code q.code, fun τ s => p.test τ s ↔ q.test τ s,
    fun τ s ρ e => iff_congr (p.read τ s ρ e) (q.read τ s ρ e)⟩
def all (p : View M n (k+1)) : View M n k :=
  ⟨.forallE p.code, fun τ s => ∀ x, p.test τ (s.add x),
    fun τ s ρ e => forall_congr' fun x => p.read τ (s.add x) (ρ.push x) (e.push x)⟩
def ex (p : View M n (k+1)) : View M n k :=
  ⟨.existsE p.code, fun τ s => ∃ x, p.test τ (s.add x),
    fun τ s ρ e => exists_congr fun x => p.read τ (s.add x) (ρ.push x) (e.push x)⟩
def allIn (i : Fin (n+k)) (p : View M n (k+1)) : View M n k where
  code := .forallE (.imp (.mem 0 i.succ) p.code)
  test τ s := ∀ x, M.mem x (values τ k s i) → p.test τ (s.add x)
  read τ s ρ e := by
    rw [e.val]
    exact forall_congr' fun x => imp_congr Iff.rfl (p.read τ (s.add x) (ρ.push x) (e.push x))
def exIn (i : Fin (n+k)) (p : View M n (k+1)) : View M n k where
  code := .existsE (.conj (.mem 0 i.succ) p.code)
  test τ s := ∃ x, M.mem x (values τ k s i) ∧ p.test τ (s.add x)
  read τ s ρ e := by
    rw [e.val]
    exact exists_congr fun x => and_congr Iff.rfl (p.read τ (s.add x) (ρ.push x) (e.push x))
def D0 (p : View M n k) := Formula.IsDelta0 p.code.erase
theorem d_mem (i j : Fin (n+k)) : (mem (M := M) (n := n) (k := k) i j).D0 :=
  Formula.IsDelta0.mem (.bound i) (.bound j)
theorem d_neg {p : View M n k} (h : p.D0) : (neg p).D0 :=
  Formula.IsDelta0.neg (formula := p.code.erase) h
theorem d_conj {p q : View M n k} (h : p.D0) (g : q.D0) : (conj p q).D0 :=
  Formula.IsDelta0.conj (left := p.code.erase) (right := q.code.erase) h g
theorem d_disj {p q : View M n k} (h : p.D0) (g : q.D0) : (disj p q).D0 :=
  Formula.IsDelta0.disj (left := p.code.erase) (right := q.code.erase) h g
theorem d_imp {p q : View M n k} (h : p.D0) (g : q.D0) : (imp p q).D0 :=
  Formula.IsDelta0.imp (left := p.code.erase) (right := q.code.erase) h g
theorem d_iff {p q : View M n k} (h : p.D0) (g : q.D0) : (iff p q).D0 :=
  Formula.IsDelta0.iff (left := p.code.erase) (right := q.code.erase) h g
theorem d_all (i : Fin (n+k)) {p : View M n (k+1)} (h : p.D0) : (allIn i p).D0 :=
  Formula.IsDelta0.forallMem (.bound i) (body := p.code.erase) h
theorem d_ex (i : Fin (n+k)) {p : View M n (k+1)} (h : p.D0) : (exIn i p).D0 :=
  Formula.IsDelta0.existsMem (.bound i) (body := p.code.erase) h
def truth : View M n k := ⟨.truth, fun _ _ => True, fun _ _ _ _ => Iff.rfl⟩
def falsum : View M n k := ⟨.falsum, fun _ _ => False, fun _ _ _ _ => Iff.rfl⟩
theorem d_truth : (truth (M := M) (n := n) (k := k)).D0 :=
  Formula.IsDelta0.truth (depth := n+k)
theorem d_falsum : (falsum (M := M) (n := n) (k := k)).D0 :=
  Formula.IsDelta0.falsum (depth := n+k)
private def coords {d} (i j : Fin d) : Vector (Fin d) 2 := ⟨#[i,j],rfl⟩

def subset (i j : Fin (n+k)) : View M n k where
  code := .atom CoreAtom.subset (by decide) (coords i j)
  test τ s := ∀ x, M.mem x (values τ k s i) → M.mem x (values τ k s j)
  read τ s ρ e := by rw [e.val,e.val]; rfl

def eq (ext : Extensional M) (i j : Fin (n+k)) : View M n k where
  code := .atom CoreAtom.extensionalEq (by decide) (coords i j)
  test τ s := values τ k s i = values τ k s j
  read τ s ρ e := by
    rw [e.val,e.val]
    change (∀ x, M.mem x (ρ.bound i) ↔ M.mem x (ρ.bound j)) ↔ _
    exact ⟨ext.eq_of_same_members _ _, fun h _ => by rw [h]⟩
theorem d_subset (i j : Fin (n+k)) : (subset (M := M) (n := n) (k := k) i j).D0 :=
  Formula.IsDelta0.atom CoreAtom.subset (by decide) (Definitional.TermVector.of_slots (coords i j))
theorem d_eq (ext : Extensional M) (i j : Fin (n+k)) : (eq (n := n) (k := k) ext i j).D0 :=
  Formula.IsDelta0.atom CoreAtom.extensionalEq (by decide) (Definitional.TermVector.of_slots (coords i j))

/-- 直接接受项目语言已有的开公式及对所有赋值有效的读法。 -/
def atom (p : Formula 1 (n+k)) (h : p.FreeClosed) (P : Env M (n+k) → Prop)
    (r : ∀ ρ, Formula.satisfies ρ p ↔ P ρ) : View M n k where
  code := Definitional.ClosedFormula.of_open p h
  test τ s := P ⟨values τ k s, τ.free⟩
  read τ s ρ e := by
    have H : (⟨values τ k s,τ.free⟩ : Env M (n+k)) = ρ :=
      by rw [show values τ k s = ρ.bound from funext e.val,e.free]
    rw [H]
    exact (Definitional.ClosedFormula.denote_of_open p h ρ).trans (r ρ)
theorem d_atom (p : Formula 1 (n+k)) (h : p.FreeClosed) (P : Env M (n+k) → Prop)
    (r : ∀ ρ, Formula.satisfies ρ p ↔ P ρ) (z : p.IsDelta0) :
    (atom (n := n) (k := k) p h P r).D0 :=
  Formula.IsDelta0.of_open_l z h

def entry {C : OrderedPairConvention} (I : C.Interpretation M) (i j f : Fin (n+k)) : View M n k :=
  atom (Formula.orderedPairMem C (.bound i) (.bound j) (.bound f))
    (Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl)
    (fun ρ => M.PairMember I (ρ.bound i) (ρ.bound j) (ρ.bound f))
    (fun ρ => Formula.satisfies_orderedPairMem_iff I ρ (.bound i) (.bound j) (.bound f))

theorem unary_iff {a : Nat} (p : View M (a+1) 0) (ρ : Env M a) (x : M.Domain) :
    (UnarySchema.mk p.code).denote ρ x ↔ p.test (ρ.push x) .empty :=
  p.read _ _ _ (Tail.start _)

theorem sep_l {a : Nat} (φ : UnarySchema a) (ρ : Env M a) (P : M.Domain → Prop)
    (read : ∀ x, φ.denote ρ x ↔ P x)
    (s : ∀ A, ∃ B, ∀ x, M.mem x B ↔ M.mem x A ∧ φ.denote ρ x) (A : M.Domain) :
    ∃ B, ∀ x, M.mem x B ↔ M.mem x A ∧ P x := by
  obtain ⟨B,h⟩ := s A
  exact ⟨B,fun x => (h x).trans (and_congr Iff.rfl (read x))⟩

/-- 在已给出成员刻画的载体上分离，保留载体自己的纸面条件。 -/
theorem cut_l (P Q : M.Domain → Prop)
    (a : ∃ A, ∀ x, M.mem x A ↔ P x)
    (s : ∀ A, ∃ B, ∀ x, M.mem x B ↔ M.mem x A ∧ Q x) :
    ∃ B, ∀ x, M.mem x B ↔ P x ∧ Q x := by
  obtain ⟨A,h⟩ := a
  obtain ⟨B,r⟩ := s A
  exact ⟨B,fun x => (r x).trans (and_congr (h x) Iff.rfl)⟩

end View
/-! ## 二元条件下的图、关系及像集 -/
namespace View
variable {M : Structure.{u}} {n : Nat} (p : View M (n+2) 0) (ρ : Env M n)

def rel (x y : M.Domain) : Prop :=
  let σ := (ρ.push x).push y
  p.test σ .empty

theorem rel_iff (x y : M.Domain) :
    (BinarySchema.mk p.code).denote ρ x y ↔ p.rel ρ x y :=
  p.read _ _ _ (Tail.start _)

variable (φ : BinarySchema n) (P : M.Domain → M.Domain → Prop)
  (read : ∀ x y, φ.denote ρ x y ↔ P x y) (X : M.Domain)
include read
/-- 从读法中的全定义性和单值性得到二元模式上的相应性质。 -/
theorem total_l (t : ∀ x, M.mem x X → ∃ y, P x y) :
    ∀ x, M.mem x X → ∃ y, φ.denote ρ x y :=
  fun x hx => (t x hx).imp fun y => (read x y).mpr

theorem unique_l (u : ∀ x, M.mem x X → ∀ y z, P x y → P x z → y = z) :
    ∀ x, M.mem x X → ∀ y z, φ.denote ρ x y →
      φ.denote ρ x z → y = z :=
  fun x hx y z a b => u x hx y z ((read x y).mp a) ((read x z).mp b)

/-- 收集只要求全定义性，结果保证每个输入都能在该集合中找到一个见证。 -/
theorem collect_l
    (make : (∀ x, M.mem x X → ∃ y, φ.denote ρ x y) →
      ∃ S, ∀ x, M.mem x X → ∃ y, M.mem y S ∧ φ.denote ρ x y)
    (t : ∀ x, M.mem x X → ∃ y, P x y) :
    ∃ S, ∀ x, M.mem x X → ∃ y, M.mem y S ∧ P x y := by
  obtain ⟨S,s⟩ := make (total_l ρ φ P read X t)
  exact ⟨S,fun x h => (s x h).imp fun y hy => ⟨hy.1,(read x y).mp hy.2⟩⟩

theorem image_l (Z : M.Models ZF)
    (t : ∀ x, M.mem x X → ∃ y, P x y)
    (u : ∀ x, M.mem x X → ∀ y z, P x y → P x z → y = z) :
    ∃ A, ∀ y, M.mem y A ↔ ∃ x, M.mem x X ∧ P x y := by
  obtain ⟨A,h⟩ := ZF.exists_functionalImageOn Z φ ρ X
    (total_l ρ φ P read X t) (unique_l ρ φ P read X u)
  exact ⟨A, fun y => (h y).trans <| exists_congr fun x => and_congr Iff.rfl (read x y)⟩

variable {C : OrderedPairConvention} (I : C.Interpretation M) {T : Prop}

/-- 给定载体时，关系双方的界保留在结果里。 -/
theorem relation_l (Z : M.Models ZF)
    (k : ∀ R, M.IsSetRelationOn I R X →
      (∀ x y, M.PairMember I x y R ↔ M.mem x X ∧ M.mem y X ∧ P x y) → T) : T := by
  obtain_dep ⟨R,f,h⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ X
  exact k R f fun x y => (h x y).trans <|
    and_congr Iff.rfl (and_congr Iff.rfl (read x y))

/-- 两条现有函数图定理共有的换算。构造端分别由有界直积上的分离或 ZF 函数图定理提供。 -/
theorem graph_l (Y : M.Domain)
    (make :
      (∀ x, M.mem x X → ∃ y, φ.denote ρ x y) →
      (∀ x, M.mem x X → ∀ y z, φ.denote ρ x y →
        φ.denote ρ x z → y = z) →
      (∀ x y, M.mem x X → φ.denote ρ x y → M.mem y Y) →
      ∃ F, M.IsSetFunctionFromTo I F X Y ∧
        ∀ x y, M.PairMember I x y F ↔ M.mem x X ∧ φ.denote ρ x y)
    (t : ∀ x, M.mem x X → ∃ y, P x y)
    (u : ∀ x, M.mem x X → ∀ y z, P x y → P x z → y = z)
    (b : ∀ x y, M.mem x X → P x y → M.mem y Y)
    (k : ∀ F, M.IsSetFunctionFromTo I F X Y →
      (∀ x y, M.PairMember I x y F ↔ M.mem x X ∧ P x y) → T) : T := by
  obtain_dep ⟨F,f,h⟩ := make (total_l ρ φ P read X t) (unique_l ρ φ P read X u)
    (fun x y hx a => b x y hx ((read x y).mp a))
  exact k F f fun x y => (h x y).trans (and_congr Iff.rfl (read x y))

/-- 像集和以它为陪域的实际函数图共用同一条件、全定义性和单值性。 -/
theorem image_graph_l (Z : M.Models ZF)
    (t : ∀ x, M.mem x X → ∃ y, P x y)
    (u : ∀ x, M.mem x X → ∀ y z, P x y → P x z → y = z)
    (k : ∀ S, (∀ y, M.mem y S ↔ ∃ x, M.mem x X ∧ P x y) →
      ∀ F, M.IsSetFunctionFromTo I F X S →
        (∀ x y, M.PairMember I x y F ↔ M.mem x X ∧ P x y) → T) : T := by
  obtain ⟨S,s⟩ := image_l ρ φ P read X Z t u
  exact graph_l ρ φ P read X I S (ZF.exists_setFunctionFromTo_of_denote Z I φ ρ)
    t u (fun x y hx hy => (s y).mpr ⟨x,hx,hy⟩) (k S s)

end View

/-- 逐点形式与原有图构造使用同一份模型内存在定理。全定义、单值和陪域的换算只证明一次，
调用处只保存逐点证据和后续证明。 -/
theorem View.point_graph_l {M : Structure.{u}} {n : Nat} (ρ : Env M n) (φ : BinarySchema n)
    (P : M.Domain → M.Domain → Prop) (read : ∀ x y, φ.denote ρ x y ↔ P x y)
    (X : M.Domain) {C : OrderedPairConvention} (I : C.Interpretation M) {T : Prop}
    (Y : M.Domain)
    (make :
      (∀ x, M.mem x X → ∃ y, φ.denote ρ x y) →
      (∀ x, M.mem x X → ∀ y z, φ.denote ρ x y → φ.denote ρ x z → y = z) →
      (∀ x y, M.mem x X → φ.denote ρ x y → M.mem y Y) →
      ∃ F, M.IsSetFunctionFromTo I F X Y ∧
        ∀ x y, M.PairMember I x y F ↔ M.mem x X ∧ φ.denote ρ x y)
    (v : ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ P x y ∧ ∀ z, P x z → y = z)
    (k : ∀ F, M.IsSetFunctionFromTo I F X Y →
      (∀ x y, M.PairMember I x y F ↔ M.mem x X ∧ P x y) → T) : T := by
  refine View.graph_l ρ φ P read X I Y make (fun x h => (v x h).imp fun _ a => a.2.1) ?_ ?_ k
  · intro x hx y z hy hz
    obtain ⟨_, _, _, u⟩ := v x hx
    exact (u y hy).symm.trans (u z hz)
  · intro x y hx hy
    obtain ⟨_, hm, _, u⟩ := v x hx
    exact u y hy ▸ hm

end YesMetaZFC.SetTheory.Witness
