import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SyntaxDecode

/-! # 内在语法的逆向编码与往返定理 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.SyntaxEncode
open Nonlogical.BasicSetTheory NatPacket
set_option autoImplicit false

noncomputable def context (free : SetContext) : Tree := leaf free.length

@[simp] theorem context_roundtrip (free : SetContext) : SyntaxDecode.context (context free) = some free := by
  have h : List.replicate free.length SetSort.set = free := by
    induction free with
    | nil => rfl
    | cons sort tail ih => cases sort; simp only [List.length_cons, List.replicate_succ, ih]
  simp [context, SyntaxDecode.context, scalar, leaf, h]

@[simp] theorem variable_roundtrip {free : SetContext} (entry : Variable free SetSort.set) :
    SyntaxDecode.decodeVariable free entry.index = some entry := by
  induction free with
  | nil => cases entry
  | cons sort tail ih =>
      cases sort
      cases entry with
      | here => rfl
      | there entry => simp only [Variable.index, SyntaxDecode.decodeVariable]; rw [ih entry]; rfl

mutual

noncomputable def term {bound free : SetContext} {sort : SetSort} : Term signature bound free sort → Tree
  | .bvar entry => .node 0 [leaf entry.index]
  | .fvar entry => .node 1 [leaf entry.index]
  | .app symbol args => .node 2 (leaf symbol.ctorIdx :: argumentsList args)

noncomputable def argumentsList {bound free sorts : SetContext} : Arguments signature bound free sorts → List Tree
  | .nil => []
  | .cons head tail => term head :: argumentsList tail
end

@[simp] theorem term_bvar {bound free : SetContext} {sort : SetSort} (entry : Variable bound sort) :
    term (.bvar entry : Term signature bound free sort) = .node 0 [leaf entry.index] := rfl
@[simp] theorem term_fvar {bound free : SetContext} {sort : SetSort} (entry : Variable free sort) :
    term (.fvar entry : Term signature bound free sort) = .node 1 [leaf entry.index] := rfl
@[simp] theorem term_app {bound free : SetContext} (symbol : FunctionSymbol)
    (args : Arguments signature bound free (signature.funcDomain symbol)) :
    term (.app symbol args) = .node 2 (leaf symbol.ctorIdx :: argumentsList args) := rfl

noncomputable def arguments {bound free sorts : SetContext} (args : Arguments signature bound free sorts) : Tree :=
  .node 0 (argumentsList args)

/-- 顺序读取一项后，只需在读出的值上继续验证剩余字段。 -/
theorem read_m {α β : Type} {o : Option α} {a : α} {k : α → Option β} {b : β}
    (h : o = some a) (next : k a = some b) : o.bind k = some b := by
  cases h
  exact next

mutual
@[simp] theorem term_roundtrip {bound free : SetContext} : (input : SetTerm bound free) →
    SyntaxDecode.term bound free (term input) = some input
  | .bvar entry => by
      rw [term_bvar]
      exact read_m (variable_roundtrip entry) rfl
  | .fvar entry => by
      rw [term_fvar]
      exact read_m (variable_roundtrip entry) rfl
  | .app symbol args => by
      rw [term_app]
      balance [read_m, function_roundtrip, argumentsList_roundtrip, Eq.refl]

termination_by input => sizeOf (term input)
decreasing_by rw [term_app]; simp_wf; omega

@[simp] theorem argumentsList_roundtrip {bound free : SetContext} :
    {sorts : SetContext} → (args : Arguments signature bound free sorts) →
    SyntaxDecode.argumentsList bound free sorts (argumentsList args) = some args
  | [] , .nil => rfl
  | .set :: _, .cons head tail => by
      rw [argumentsList]
      exact read_m (term_roundtrip head) (read_m (argumentsList_roundtrip tail) rfl)
termination_by _ args => sizeOf (argumentsList args)
decreasing_by all_goals simp only [argumentsList]; all_goals simp_wf; all_goals omega
end

@[simp] theorem arguments_roundtrip {bound free sorts : SetContext} (args : Arguments signature bound free sorts) :
    SyntaxDecode.arguments bound free sorts (arguments args) = some args := by
  simp [arguments, SyntaxDecode.arguments]

noncomputable def formula {bound free : SetContext} : SetFormula bound free → Tree
  | .falsum => leaf 0
  | .truth => leaf 1
  | .rel symbol args => .node 2 (leaf symbol.ctorIdx :: argumentsList args)
  | .equal left right => .node 3 [term left, term right]
  | .neg body => .node 4 [formula body]
  | .conj left right => .node 5 [formula left, formula right]
  | .disj left right => .node 6 [formula left, formula right]
  | .imp left right => .node 7 [formula left, formula right]
  | .iff left right => .node 8 [formula left, formula right]
  | .forallE _ body => .node 9 [formula body]
  | .existsE _ body => .node 10 [formula body]

@[simp] theorem formula_roundtrip {bound free : SetContext} (input : SetFormula bound free) :
    SyntaxDecode.formula bound free (formula input) = some input := by
  induction input with
  | falsum | truth => rw [formula, leaf]; rfl
  | rel symbol args =>
    rw [formula]
    exact read_m (relation_roundtrip symbol) (read_m (argumentsList_roundtrip args) rfl)
  | @equal _ _ sort left right =>
    cases sort
    rw [formula]
    exact read_m (term_roundtrip left) (read_m (term_roundtrip right) rfl)
  | neg _ ih =>
    rw [formula]
    exact read_m ih rfl
  | conj _ _ hl hr | disj _ _ hl hr | imp _ _ hl hr | iff _ _ hl hr =>
    rw [formula]
    balance [read_m, Eq.refl]
  | forallE sort _ ih | existsE sort _ ih =>
    cases sort
    rw [formula]
    exact read_m ih rfl

/-- 把函数形式的统一替换按源上下文顺序还原成有限参数列。 -/
noncomputable def substitutionArguments {bound free : SetContext} : (source : SetContext) →
    VariableSubstitution signature source bound free → Arguments signature bound free source
  | [] , _ => .nil
  | .set :: tail, subst => .cons (subst .here) (substitutionArguments tail (fun entry => subst (.there entry)))

@[simp] theorem substitution_roundtrip {bound free : SetContext} (source : SetContext)
    (subst : VariableSubstitution signature source bound free) :
    @SyntaxDecode.substitution bound free source (substitutionArguments source subst) = @subst := by
  induction source with
  | nil => funext sort entry; cases entry
  | cons sort tail ih =>
      cases sort
      funext sort entry
      cases entry with
      | here => rfl
      | there entry => exact congrFun (congrFun (ih (fun entry => subst (.there entry))) _) entry
end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.SyntaxEncode
