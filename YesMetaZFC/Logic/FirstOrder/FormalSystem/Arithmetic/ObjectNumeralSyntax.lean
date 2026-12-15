import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectExpressionIteration

/-! # 当前内核中自然数项的 quotation 图

零为 emptySet 的应用，后继为 successor 的一元应用。只使用两个固定规则，
不沿用旧 Hilbert quotation 的常项与应用标签。
-/
namespace YesMetaZFC.Automation.ObjectNumeralSyntax
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT IntrinsicQuotation NatPacket QuineEncoding
open ObjectHorn ObjectCodeProjection
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable abbrev node {n : Nat} (tag : Nat) (fields : List (Expr n)) : Expr n := .node (.literal tag) fields
noncomputable abbrev zeroCode : Nat := treeValue (SyntaxEncode.term (numₘ(0) : Code))
noncomputable abbrev successorSymbol : Nat := treeValue (leaf FunctionSymbol.successor.ctorIdx)
noncomputable def value : Nat → Nat
  | 0 => zeroCode
  | n + 1 => nodeValue 2 [successorSymbol, value n]

theoremₛ value_encode_m {bound free} (number : Nat) :
    value number = treeValue (SyntaxEncode.term (numₘ(number) : SetTerm bound free)) := by
  induction number with
  | zero => rfl
  | succ number ih =>
    change nodeValue 2 [successorSymbol, value number] =
      nodeValue 2 [successorSymbol, treeValue (SyntaxEncode.term (numₘ(number) : SetTerm bound free))]
    rw [ih]

theoremₛ value_encode (number) : value number = treeValue (SyntaxEncode.term (numₘ(number) : Code)) :=
  value_encode_m number

noncomputable abbrev zeroRule : Rule where
  arity := 0
  head := node 0 [.literal 0, .literal zeroCode]
noncomputable abbrev successorRule : Rule where
  arity := 2
  head := node 0 [.succ (.var 0), node 2 [.literal successorSymbol, .var 1]]
  premises := [node 0 [.var 0, .var 1]]
noncomputable def rules : List Rule := [zeroRule, successorRule]
noncomputable def rank (row : Nat) : Nat := field row 0

/- 数码图是固定表达式迭代的特例。后继节点保留上一步的值，故仍有行码界。 -/
local notation "succExpr" => (node 2 [Expr.literal successorSymbol, Expr.var 1] : Expr 2)

private theorem value_iteration (n : Nat) :
    ObjectExpressionIteration.value_m zeroCode succExpr n = value n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ObjectExpressionIteration.value_m, ih]
    rfl

theoremₛ descending : Descending rules rank :=
  ObjectExpressionIteration.descending_m zeroCode succExpr

noncomputable def checked (number output : Nat) : Bool := check rules rank (nodeValue 0 [number, output])
theoremₛ checked_iff (number output : Nat) : checked number output = true ↔ value number = output := by
  rw [← value_iteration]
  exact ObjectExpressionIteration.checked_iff_m zeroCode succExpr (by decide) number output

noncomputable def condition {bound free : SetContext} (number output : SetTerm bound free) : SetFormula bound free :=
  ObjectHorn.condition rules (IntrinsicQuotation.node 0 [number, output])
@[simp] theoremₛ condition_substituteMapped {sb sf tb tf : SetContext} (number output : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (condition number output).substituteMapped bs fs = condition (number.substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp [condition]

theoremₛ positive {T} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    (hInfinity : ∀ {φ}, infinity_theory φ → T φ) (number) :
    Derives T [] (condition (numₘ(number)) (numₘ(value number) : Code)) := by
  rw [← value_iteration]
  exact ObjectExpressionIteration.positive_m C S hPower hInfinity zeroCode succExpr (by decide) number

theoremₛ negative {T} (C) (A : ArithmeticSupport T)
    (number output) (h : value number ≠ output) :
    Derives T [] (¬ₘ condition (numₘ(number)) (numₘ(output) : Code)) := by
  rw [← value_iteration] at h
  exact ObjectExpressionIteration.negative_m C A zeroCode succExpr (by decide) number output h

end YesMetaZFC.Automation.ObjectNumeralSyntax
