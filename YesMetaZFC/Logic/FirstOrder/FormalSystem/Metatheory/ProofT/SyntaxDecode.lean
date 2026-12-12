import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SymbolTable
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.NatPacket
import YesMetaZFC.Logic.FirstOrder.FormalSystem.QuineEncoding.SyntaxCoding

/-!
# 自然数数据树到内在语法的解码

符号编号沿用 `FunctionSymbol.ctorIdx` 与 `RelationSymbol.ctorIdx`。
项标签为 bound/free/application 三类；公式标签沿用宿主 `SyntaxCoding.FormulaCode`
的构造子顺序。越界变量、未知符号、参数数目错误与多余子树均返回 `none`。
-/

namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.SyntaxDecode

open Nonlogical.BasicSetTheory NatPacket
open QuineEncoding.SyntaxCoding
set_option autoImplicit false

/-- 自由上下文用叶子的数值记录其长度；唯一排序由语言固定。 -/
noncomputable def context (tree : Tree) : Option SetContext :=
  (scalar tree).map (fun count => List.replicate count SetSort.set)

noncomputable def decodeVariable : (context : SetContext) → Nat → Option (Variable context SetSort.set)
  | [] , _ => none
  | .set :: _, 0 => some .here
  | .set :: tail, index + 1 => (decodeVariable tail index).map Variable.there

noncomputable def application {bound free : SetContext} (symbol : FunctionSymbol)
    (arguments : Arguments signature bound free (signature.funcDomain symbol)) :
    SetTerm bound free :=
  .app symbol arguments

-- 先读标签，再检查该行的参数个数，使错误分支只涉及当前行。
mutual

noncomputable def term (bound free : SetContext) (tree : Tree) : Option (SetTerm bound free) :=
  match tree with
  | .node 0 xs => do
    let [index] := xs | none
    return .bvar (← decodeVariable bound (← scalar index))
  | .node 1 xs => do
    let [index] := xs | none
    return .fvar (← decodeVariable free (← scalar index))
  | .node 2 xs => do
    let symbol :: arguments := xs | none
    let function ← functionSymbols[← scalar symbol]?
    let terms ← argumentsList bound free (signature.funcDomain function) arguments
    return application function terms
  | _ => none

termination_by structural tree

noncomputable def argumentsList (bound free : SetContext) (sorts : SetContext) (trees : List Tree) :
    Option (Arguments signature bound free sorts) :=
  match sorts, trees with
  | [] , [] => some .nil
  | .set :: sorts, head :: tail => do
      let headTerm ← term bound free head
      let terms ← argumentsList bound free sorts tail
      return .cons headTerm terms
  | _, _ => none
termination_by structural trees

end

/-- 参数列长度严格匹配源上下文。 -/
noncomputable def arguments (bound free sorts : SetContext) : Tree →
    Option (Arguments signature bound free sorts)
  | .node 0 children => argumentsList bound free sorts children
  | _ => none

/-- 沿有限语法树直接递归，无额外燃料参数。 -/
noncomputable def formula (bound free : SetContext) (tree : Tree) : Option (SetFormula bound free) :=
  match tree with
  | .node 0 xs => do
    let [] := xs | none
    return .falsum
  | .node 1 xs => do
    let [] := xs | none
    return .truth
  | .node 2 xs => do
    let symbol :: args := xs | none
    let relation ← relationSymbols[← scalar symbol]?
    let terms ← argumentsList bound free (signature.relDomain relation) args
    return .rel relation terms
  | .node 3 xs => do
    let [left, right] := xs | none
    return .equal (← term bound free left) (← term bound free right)
  | .node 4 xs => do
    let [body] := xs | none
    return .neg (← formula bound free body)
  | .node 5 xs => do
    let [left, right] := xs | none
    return .conj (← formula bound free left) (← formula bound free right)
  | .node 6 xs => do
    let [left, right] := xs | none
    return .disj (← formula bound free left) (← formula bound free right)
  | .node 7 xs => do
    let [left, right] := xs | none
    return .imp (← formula bound free left) (← formula bound free right)
  | .node 8 xs => do
    let [left, right] := xs | none
    return .iff (← formula bound free left) (← formula bound free right)
  | .node 9 xs => do
    let [body] := xs | none
    return .forallE .set (← formula (.set :: bound) free body)
  | .node 10 xs => do
    let [body] := xs | none
    return .existsE .set (← formula (.set :: bound) free body)
  | _ => none

termination_by structural tree

/-- 用已证明单射的结构码提供内在公式的可计算相等判定。 -/
noncomputable def formulaEq {bound free : SetContext} (left right : SetFormula bound free) :
    Decidable (left = right) :=
  if h : formula_code left = formula_code right then
    isTrue (formula_code_injective h)
  else isFalse (fun hEq => h (congrArg formula_code hEq))

/-- 异质参数列直接组成统一 free 替换，替换范围由类型保证。 -/
noncomputable def substitution {bound free : SetContext} : {sorts : SetContext} →
    Arguments signature bound free sorts → VariableSubstitution signature sorts bound free
  | [] , .nil => VariableSubstitution.empty
  | _ :: _, .cons head tail => VariableSubstitution.cons head (substitution tail)

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.SyntaxDecode
