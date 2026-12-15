import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectHornCheck
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectCodeProjection
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectTermSyntax

/-! # 完整类型安全内核公式的固定识别图

复用全部函数符号和定长项列，补齐全部关系符号及十一个公式构造子。
bound 与 free 的长度分别记录；进入对象量词只增加 bound 长度。
递归秩只读取输入语法码，因此量词下增加上下文不会破坏下降。
-/
namespace YesMetaZFC.Automation.ObjectFormulaSyntax
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding NatPacket IntrinsicQuotation
open ObjectHorn ObjectTermSyntax
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def constantRule (tag : Nat) : Rule where
  arity := 2
  head := node 4 [.var 0, .var 1, node tag []]

noncomputable def relationRule (symbol : RelationSymbol) : Rule where
  arity := 3
  head := node 4 [.var 0, .var 1, rawNode 2 (cons (node symbol.ctorIdx []) (.var 2))]
  premises := [node 1 [.var 0, .var 1, .literal (signature.relDomain symbol).length, .var 2]]

noncomputable def equalityRule : Rule where
  arity := 4
  head := node 4 [.var 0, .var 1, node 3 [.var 2, .var 3]]
  premises := [node 0 [.var 0, .var 1, .var 2] , node 0 [.var 0, .var 1, .var 3]]

noncomputable def unaryRule (tag : Nat) (binder : Bool) : Rule where
  arity := 3
  head := node 4 [.var 0, .var 1, node tag [.var 2]]
  premises := [node 4 [if binder then .succ (.var 0) else .var 0, .var 1, .var 2]]

noncomputable def binaryRule (tag : Nat) : Rule where
  arity := 4
  head := node 4 [.var 0, .var 1, node tag [.var 2, .var 3]]
  premises := [node 4 [.var 0, .var 1, .var 2] , node 4 [.var 0, .var 1, .var 3]]

noncomputable def formulaRules : List Rule :=
  [constantRule 0, constantRule 1] ++ SyntaxDecode.relationSymbols.toList.map relationRule ++
  [equalityRule, unaryRule 4 false, binaryRule 5, binaryRule 6, binaryRule 7, binaryRule 8,
    unaryRule 9 true, unaryRule 10 true]

noncomputable def rules : List Rule := termRules ++ argumentRules ++ formulaRules

/-- 接受证书和内部反射共用同一张公式规则表。 -/
theoremₛ head_variables (rule : Rule) (h : rule ∈ rules) : ∀ i, i ∈ rule.head.variables :=
  variables_m h (by decide +kernel)

noncomputable def rank (row : Nat) : Nat :=
  ObjectCodeProjection.field row (if ObjectCodeProjection.tag row = 1 then 3 else 2)

@[simp] theoremₛ rank_term (bound free input : Nat) : rank (nodeValue 0 [bound, free, input]) = input := by
  simp [rank]

@[simp] theoremₛ rank_arguments (bound free count input : Nat) :
    rank (nodeValue 1 [bound, free, count, input]) = input := by simp [rank]

@[simp] theoremₛ rank_formula (bound free input) : rank (nodeValue 4 [bound, free, input]) = input := by
  simp [rank]

end YesMetaZFC.Automation.ObjectFormulaSyntax

namespace YesMetaZFC.Automation.ObjectSyntaxReflection
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem Logic.FirstOrder.Nonlogical.BasicSetTheory
open ObjectHorn ObjectTermSyntax ObjectFormulaSyntax
set_option autoImplicit false
universe u v

inductive Row (α : Type u) where
  | term (bound free input : α)
  | arguments (bound free count input : α)
  | formula (bound free input : α)

noncomputable def Row.tag {α : Type u} : Row α → Nat
  | .term .. => 0
  | .arguments .. => 1
  | .formula .. => 4
noncomputable def Row.fields {α : Type u} : Row α → List α
  | .term b f input | .formula b f input => [b, f, input]
  | .arguments b f count input => [b, f, count, input]
noncomputable def Row.input {α : Type u} : Row α → α
  | .term _ _ input | .arguments _ _ _ input | .formula _ _ input => input
noncomputable def Row.map {α : Type u} {β : Type v} (f : α → β) : Row α → Row β
  | .term b c input => .term (f b) (f c) (f input)
  | .arguments b c count input => .arguments (f b) (f c) (f count) (f input)
  | .formula b c input => .formula (f b) (f c) (f input)

@[simp] theoremₛ Row.map_tag {α : Type u} {β : Type v} (f : α → β) (row : Row α) :
    (row.map f).tag = row.tag := by cases row <;> rfl
@[simp] theoremₛ Row.map_fields .. (f row) :
    (row.map f).fields = row.fields.map f := by cases row <;> rfl
@[simp] theoremₛ Row.map_input .. (f row) :
    (row.map f).input = f row.input := by cases row <;> rfl
theoremₛ Row.input_mem .. (row) : row.input ∈ row.fields := by
  cases row <;> simp [Row.input, Row.fields]

noncomputable def Row.expr {n : Nat} (row : Row (Expr n)) : Expr n := .node (.literal row.tag) row.fields

/-- 每个递归输入都出现在头输入最外层后继的内部，因此严格小于头输入。 -/
noncomputable def Below {n : Nat} (child parent : Expr n) : Prop :=
  ∃ index body, child = .var index ∧ parent = .succ body ∧ index ∈ body.variables

noncomputable def Ranked (rule : Rule) : Prop :=
  ∃ head : Row (Expr rule.arity), head.expr = rule.head ∧
    ∀ premise ∈ rule.premises, ∃ child : Row (Expr rule.arity),
      child.expr = premise ∧ Below child.input head.input

theoremₛ ranked (rule : Rule) (hRule : rule ∈ ObjectFormulaSyntax.rules) : Ranked rule := by
  simp only [ObjectFormulaSyntax.rules, termRules, argumentRules, formulaRules,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hRule
  rcases hRule with (((rfl | rfl) | hRule) | rfl | rfl) |
    ((rfl | rfl) | hRule) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try obtain ⟨symbol, _, rfl⟩ := List.mem_map.mp hRule
  -- 规则的头及每个前提都必须确实是三种行之一。
  all_goals
    first
    | refine ⟨.term _ _ _, rfl, ?_⟩
    | refine ⟨.arguments _ _ _ _, rfl, ?_⟩
    | refine ⟨.formula _ _ _, rfl, ?_⟩
  all_goals
    intro premise hp
    first
    | exact False.elim (List.not_mem_nil hp)
    | rcases List.mem_cons.mp hp with rfl | hp
  all_goals try exact False.elim (List.not_mem_nil hp)
  all_goals try obtain rfl := List.mem_singleton.mp hp
  all_goals
    first
    | refine ⟨.term _ _ _, rfl, ?_⟩
    | refine ⟨.arguments _ _ _ _, rfl, ?_⟩
    | refine ⟨.formula _ _ _, rfl, ?_⟩
  all_goals
    exact ⟨_, _, rfl, rfl, by
      first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- 同一份行形状证据同时给出外部检查器和内部反射所需的下降。 -/
theorem Row.rank_eval {n : Nat} (row : Row (Expr n)) (v : Fin n → Nat) :
    ObjectFormulaSyntax.rank (row.expr.eval v) = row.input.eval v := by
  cases row <;> simp [Row.expr, Row.tag, Row.fields, Row.input, Expr.eval]

end YesMetaZFC.Automation.ObjectSyntaxReflection

namespace YesMetaZFC.Automation.ObjectFormulaSyntax
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding IntrinsicQuotation
open ObjectHorn ObjectSyntaxReflection
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

theoremₛ descending : Descending rules rank := by
  intro rule hr v _ _ p hp
  obtain ⟨parent, he, children⟩ := ranked rule hr
  obtain ⟨child, rfl, i, body, hi, hb, hm⟩ := children p hp
  rw [← he, Row.rank_eval, Row.rank_eval, hi, hb]
  exact Nat.lt_succ_of_le (body.variable_le v hm)

/-- 检查器覆盖所有自然数，包括不编码任何语法树的输入。 -/
noncomputable def checked (bound free input : Nat) : Bool := ObjectHorn.check rules rank (nodeValue 4 [bound, free, input])

noncomputable def condition {bound free : SetContext} (b f input : SetTerm bound free) : SetFormula bound free :=
  ObjectHorn.condition rules (IntrinsicQuotation.node 4 [b, f, input])

@[simp] theoremₛ condition_substituteMapped {sb sf tb tf : SetContext} (b f input : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (condition b f input).substituteMapped bs fs =
      condition (b.substituteMapped bs fs) (f.substituteMapped bs fs) (input.substituteMapped bs fs) := by
  simp [condition]

noncomputable def template : FormulaTemplate.Ternary where
  body := condition (.fvar .here) (.fvar (.there .here)) (.fvar (.there (.there .here)))

@[simp] theoremₛ template_apply {bound free} (b f input : SetTerm bound free) :
    template b f input = condition b f input := by
  simp [template, FormulaTemplate.apply_three, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

theoremₛ delta0 {bound free} (b f input) :
    Formula.IsDelta0 set_levy_bound (condition b f input) := ObjectHorn.condition_delta0 _ _

theoremₛ positive {T} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    (bound free input : Nat) (h : checked bound free input = true) :
    Derives T [] (condition (numₘ(bound)) (numₘ(free)) (numₘ(input) : Code)) :=
  ObjectHorn.node_positive C S hPower hInfinity 4 [bound, free, input]
    (check_acceptance rules rank descending _ h)

theoremₛ negative {T} (C) (A : ArithmeticSupport T)
    (bound free input) (h : checked bound free input = false) :
    Derives T [] (¬ₘ condition (numₘ(bound)) (numₘ(free)) (numₘ(input) : Code)) :=
  ObjectHorn.node_negative C A 4 [bound, free, input]
    (check_rejection rules rank descending _ h)

end YesMetaZFC.Automation.ObjectFormulaSyntax
