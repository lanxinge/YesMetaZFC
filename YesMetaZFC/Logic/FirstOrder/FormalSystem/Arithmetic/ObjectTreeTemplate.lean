import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectHornValues

/-!
# 带正文槽位的固定树模板

模板只负责按固定结构填槽，不识别槽内语法，也不执行重命名。编译结果只使用已有
数码项与相等；同一个带标签公式同时表示所有分支，任意错误输出均可在有限算术核中否定。
-/
namespace YesMetaZFC.Automation.ObjectTreeTemplate
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding NatPacket
open ObjectHorn
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

inductive Template (arity : Nat) where
  | hole (index : Fin arity)
  | leaf (tag : Nat)
  | unary (tag : Nat) (body : Template arity)
  | binary (tag : Nat) (left right : Template arity)
  deriving Repr

namespace Template
noncomputable def plug {n : Nat} (inputs : Fin n → Tree) : Template n → Tree
  | .hole i => inputs i
  | .leaf tag => .node tag []
  | .unary tag body => .node tag [body.plug inputs]
  | .binary tag left right => .node tag [left.plug inputs, right.plug inputs]

noncomputable def expr {n : Nat} : Template n → Expr n
  | .hole i => .var i
  | .leaf tag => .node (.literal tag) []
  | .unary tag body => .node (.literal tag) [body.expr]
  | .binary tag left right => .node (.literal tag) [left.expr, right.expr]

/-- 固定模板的结构求值与实际填槽逐节点交换。 -/
theoremₛ value_plug {n} (shape : Template n) (inputs : Fin n → Tree) :
    IntrinsicQuotation.treeValue (shape.plug inputs) =
      shape.expr.eval (fun i => IntrinsicQuotation.treeValue (inputs i)) := by
  induction shape <;> simp_all [plug, expr, Expr.eval]

theoremₛ term_plug .. (shape inputs) :
    shape.expr.term (fun i => IntrinsicQuotation.tree (inputs i)) =
      IntrinsicQuotation.tree (shape.plug inputs) := by
  induction shape <;> simp_all [plug, expr, Expr.term,
    IntrinsicQuotation.tree, IntrinsicQuotation.forest]

noncomputable def condition {n : Nat} (shape : Template n) {bound free : SetContext}
    (inputs : Fin n → SetTerm bound free) (output : SetTerm bound free) : SetFormula bound free :=
  shape.expr.term inputs ≐ₘ output

theoremₛ positive {T} (C : CertificateCore T) {n}
    (shape) (inputs : Fin n → Nat) (output : Nat)
    (h : shape.expr.eval inputs = output) :
    Derives T [] (shape.condition (fun i => numₘ(inputs i)) (numₘ(output) : Code)) := by
  rw [← h]
  balance [shape.expr.evaluate]

theoremₛ negative .. (C)
    (shape inputs output)
    (h : shape.expr.eval inputs ≠ output) :
    Derives T [] (¬ₘ shape.condition (fun i => numₘ(inputs i)) (numₘ(output) : Code)) := by
  unfold condition
  change Derives T [] _
  deriveₘ only [shape.expr.evaluate C inputs, (show Derives T [] _ from C.numeral_ne h)]

theoremₛ positive_at_tree {T : SetTheory} {n : Nat}
    (shape inputs) (output : Tree)
    (h : shape.plug inputs = output) :
    Derives T [] (shape.condition (fun i => IntrinsicQuotation.tree (inputs i))
      (IntrinsicQuotation.tree output)) := by
  unfold condition
  rw [term_plug, h]
  exact Metatheory.Derives.equality_refl _

theoremₛ negative_at_tree .. (C)
    (shape inputs output)
    (h : shape.plug inputs ≠ output) :
    Derives T [] (¬ₘ shape.condition (fun i => IntrinsicQuotation.tree (inputs i))
      (IntrinsicQuotation.tree output)) := by
  unfold condition
  rw [term_plug]
  have he : IntrinsicQuotation.treeValue (shape.plug inputs) ≠ IntrinsicQuotation.treeValue output :=
    fun hEq => h (IntrinsicQuotation.treeValue_injective hEq)
  change Derives T [] _
  deriveₘ only [IntrinsicQuotation.tree_evaluate C (shape.plug inputs),
    IntrinsicQuotation.tree_evaluate C output, (show Derives T [] _ from C.numeral_ne he)]

end Template

/-- 标签也是对象输入；有限分支表与正文大小、参数数目和候选输出无关。 -/
noncomputable def graph {n : Nat} (program : List (Nat × Template n)) {bound free : SetContext}
    (tag : SetTerm bound free) (inputs : Fin n → SetTerm bound free)
    (output : SetTerm bound free) : SetFormula bound free :=
  anyOf (program.map (fun entry => (tag ≐ₘ numₘ(entry.1)) ∧ₘ entry.2.condition inputs output))

theoremₛ graph_delta0 {n} (program : List (Nat × Template n)) {bound free}
    (tag : SetTerm bound free) (inputs : Fin n → SetTerm bound free) (output : SetTerm bound free) :
    Formula.IsDelta0 set_levy_bound (graph program tag inputs output) := by
  induction program with
  | nil => exact .falsum
  | cons entry rest ih => exact .disj (.conj (.equal _ _) (.equal _ _)) ih

@[simp] theoremₛ graph_substituteMapped {n : Nat} (program)
    {sb sf tb tf : SetContext} (tag : SetTerm sb sf) (inputs : Fin n → SetTerm sb sf)
    (output : SetTerm sb sf) (bs : VariableSubstitution signature sb tb tf)
    (fs : VariableSubstitution signature sf tb tf) :
    (graph program tag inputs output).substituteMapped bs fs =
      graph program (tag.substituteMapped bs fs)
        (fun i => (inputs i).substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp only [graph, anyOf_substituteMapped, List.map_map, Function.comp_def,
    Template.condition, Formula.substituteMapped, finite_numeral_term_substituteMapped,
    Expr.term_substituteMapped]

theoremₛ graph_positive {T : SetTheory} {n : Nat} (program)
    (tag : Nat) (inputs : Fin n → Code) (output : Code) (shape : Template n)
    (hEntry : (tag, shape) ∈ program) (h : Derives T [] (shape.condition inputs output)) :
    Derives T [] (graph program (numₘ(tag)) inputs output) := by
  exact anyOf_intro (List.mem_map.mpr ⟨(tag, shape), hEntry, rfl⟩)
    (.conj_intro (.eq_refl _) h)

/-- 负向覆盖所有匹配分支；未知标签不需要关于正文的任何假设。 -/
theoremₛ graph_negative {T} (C : CertificateCore T) {n}
    (program tag inputs output)
    (h : ∀ entry, entry ∈ program → tag = entry.1 →
      Derives T [] (¬ₘ entry.2.condition inputs output)) :
    Derives T [] (¬ₘ graph program (numₘ(tag)) inputs output) := by
  apply anyOf_negative
  rw [List.forall_mem_map]
  intro entry hEntry
  by_cases hTag : tag = entry.1
  · deriveₘ only [h entry hEntry hTag]
  · deriveₘ only [(show Derives T [] _ from C.numeral_ne hTag)]

end YesMetaZFC.Automation.ObjectTreeTemplate
