import YesMetaZFC.Tactic.TableMem
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectLogicalAxiom

/-! # 当前 Hilbert 公理证书的局部接受完备性 -/
namespace YesMetaZFC.Automation.ObjectLogicalAxiom
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT NatPacket IntrinsicQuotation ObjectHorn
set_option autoImplicit false

local notation "fcode(" φ ")" => treeValue (SyntaxEncode.formula φ)
local notation "tcode(" t ")" => treeValue (SyntaxEncode.term t)

private theoremₛ formula_accept {bound free} (input : SetFormula bound free) :
    queryChecked false (nodeValue 4 [bound.length, free.length, fcode(input)]) = true :=
  ObjectFormulaSyntax.checked_encode input
private theoremₛ term_accept {free} (input : SetOpenTerm free) :
    queryChecked false (nodeValue 0 [0, free.length, tcode(input)]) = true :=
  (ObjectFormulaSyntax.checked_term_iff [] free _).mpr ⟨input, rfl⟩
private theoremₛ abstract_accept {free : SetContext} (input : SetOpenFormula (SetSort.set :: free)) :
    queryChecked true (nodeValue 3 [1, 0, 0, fcode(input), fcode(input.abstractFreeTop)]) = true :=
  (ObjectSyntaxTransform.checked_abstractTop input _).mpr rfl
private theoremₛ instantiate_accept {free} (input : SetFormula [SetSort.set] free) (point : SetOpenTerm free) :
    queryChecked true (nodeValue 3 [2, 0, tcode(point), fcode(input),
      fcode(input.instantiateTop point)]) = true :=
  (ObjectSyntaxTransform.checked_instantiateTop input point _).mpr rfl

theoremₛ accept_shape (shape : Shape) (hShape : shape ∈ shapes) (values : Fin shape.arity → Nat)
    (hQueries : ∀ query, query ∈ shape.queries → queryChecked query.1 (query.2.eval values) = true) :
    checked (shape.head.eval values) = true :=
  (checked_iff _).mpr ⟨shape, hShape, values,
    (fun i => shape.head.variable_le values (head_variables shape hShape i)), rfl, hQueries⟩

/-- 命题公理的参数列统一满足完整公式语法查询。 -/
private noncomputable def formulaValues {free : SetContext} {count : Nat}
    (formulas : Fin count → SetOpenFormula free) : Fin (count + 1) → Nat :=
  Fin.cases free.length (fun i => fcode(formulas i))

private theoremₛ formula_queries_accept {free} {count}
    (formulas : Fin count → SetOpenFormula free) :
    ∀ query, query ∈ (List.finRange count).map
        (fun i => grammar false (.literal 0) (.var 0) (.var i.succ)) →
      queryChecked query.1 (query.2.eval (formulaValues formulas)) = true := by
  rw [List.forall_mem_map]
  exact fun i _ => formula_accept (formulas i)

attribute [local simp] LogicalAxiomEncode.encode SyntaxEncode.formula Formula.forallFreeTop
  Formula.existsFreeTop SyntaxCodeRenaming.vacuous_body head node imp neg conj disj iffE allE exE eqE leaf

set_option maxHeartbeats 1000000 in
theoremₛ checked_encode {free : SetContext} {formula : SetOpenFormula free}
    (certificate : HilbertBaseAxiom signature formula) :
    checked (nodeValue 0 [free.length, treeValue (LogicalAxiomEncode.encode certificate), fcode(formula)]) = true := by
  -- 先固定规则的参数列，再核对结论，避免对整条 Gödel 码反向求值。
  cases certificate with
  | implication_distribution a b c =>
    have h := accept_shape rule0 (by table_mem) _ (formula_queries_accept (fun i : Fin 3 => [a, b, c][i]))
    exact h
  | self_implication a =>
    have h := accept_shape rule1 (by table_mem) _ (formula_queries_accept (fun i : Fin 1 => [a][i]))
    exact h
  | weakening a b =>
    have h := accept_shape rule2 (by table_mem) _ (formula_queries_accept (fun i : Fin 2 => [a, b][i]))
    exact h
  | contradiction a b =>
    have h := accept_shape rule3 (by table_mem) _ (formula_queries_accept (fun i : Fin 2 => [a, b][i]))
    exact h
  | classical a =>
    have h := accept_shape rule4 (by table_mem) _ (formula_queries_accept (fun i : Fin 1 => [a][i]))
    exact h
  | explosion a b =>
    have h := accept_shape rule5 (by table_mem) _ (formula_queries_accept (fun i : Fin 2 => [a, b][i]))
    exact h
  | case_analysis a b =>
    have h := accept_shape rule6 (by table_mem) _ (formula_queries_accept (fun i : Fin 2 => [a, b][i]))
    exact h
  | truth_intro =>
    have h := accept_shape rule7 (by table_mem) _ (formula_queries_accept (free := free) Fin.elim0)
    exact h
  | falsum_elimination a =>
    have h := accept_shape rule8 (by table_mem) _ (formula_queries_accept (fun i : Fin 1 => [a][i]))
    exact h
  | negation_intro a =>
    have h := accept_shape rule9 (by table_mem) _ (formula_queries_accept (fun i : Fin 1 => [a][i]))
    exact h
  | negation_elimination a =>
    have h := accept_shape rule10 (by table_mem) _ (formula_queries_accept (fun i : Fin 1 => [a][i]))
    exact h
  | conjunction_intro a b =>
    have h := accept_shape rule11 (by table_mem) _ (formula_queries_accept (fun i : Fin 2 => [a, b][i]))
    exact h
  | conjunction_elim_left a b =>
    have h := accept_shape rule12 (by table_mem) _ (formula_queries_accept (fun i : Fin 2 => [a, b][i]))
    exact h
  | conjunction_elim_right a b =>
    have h := accept_shape rule13 (by table_mem) _ (formula_queries_accept (fun i : Fin 2 => [a, b][i]))
    exact h
  | disjunction_intro_left a b =>
    have h := accept_shape rule14 (by table_mem) _ (formula_queries_accept (fun i : Fin 2 => [a, b][i]))
    exact h
  | disjunction_intro_right a b =>
    have h := accept_shape rule15 (by table_mem) _ (formula_queries_accept (fun i : Fin 2 => [a, b][i]))
    exact h
  | disjunction_elimination a b c =>
    have h := accept_shape rule16 (by table_mem) _ (formula_queries_accept (fun i : Fin 3 => [a, b, c][i]))
    exact h
  | biconditional_intro a b =>
    have h := accept_shape rule17 (by table_mem) _ (formula_queries_accept (fun i : Fin 2 => [a, b][i]))
    exact h
  | biconditional_elim_left a b =>
    have h := accept_shape rule18 (by table_mem) _ (formula_queries_accept (fun i : Fin 2 => [a, b][i]))
    exact h
  | biconditional_elim_right a b =>
    have h := accept_shape rule19 (by table_mem) _ (formula_queries_accept (fun i : Fin 2 => [a, b][i]))
    exact h
  | forall_specialization sort body point =>
    cases ‹SetSort›
    have h := accept_shape rule20 (by table_mem)
      (fun i : Fin 4 => [free.length, fcode(body), tcode(point), fcode(body.instantiateTop point)][i])
      (by
        simp only [rule20, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨formula_accept body, term_accept point, instantiate_accept body point⟩)
    exact h
  | forall_distribution sort a b =>
    cases ‹SetSort›
    have h := accept_shape rule21 (by table_mem)
      (fun i : Fin 5 => [free.length, fcode(a), fcode(b), fcode(a.abstractFreeTop), fcode(b.abstractFreeTop)][i])
      (by
        simp only [rule21, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨formula_accept a, formula_accept b, abstract_accept a, abstract_accept b⟩)
    exact h
  | vacuous_forall sort body =>
    cases ‹SetSort›
    have h := accept_shape rule22 (by table_mem)
      (fun i : Fin 2 => [free.length, fcode(body)][i])
      (List.forall_mem_singleton.mpr (formula_accept body))
    simpa [rule22, Expr.eval] using h
  | exists_introduction sort body point =>
    cases ‹SetSort›
    have h := accept_shape rule23 (by table_mem)
      (fun i : Fin 4 => [free.length, fcode(body), tcode(point), fcode(body.instantiateTop point)][i])
      (by
        simp only [rule23, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨formula_accept body, term_accept point, instantiate_accept body point⟩)
    exact h
  | exists_elimination sort body conclusion =>
    cases ‹SetSort›
    have h := accept_shape rule24 (by table_mem)
      (fun i : Fin 4 => [free.length, fcode(body), fcode(conclusion), fcode(body.abstractFreeTop)][i])
      (by
        simp only [rule24, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨formula_accept body, formula_accept conclusion, abstract_accept body⟩)
    change checked (nodeValue 0 [free.length,
      nodeValue 24 [fcode(body), fcode(conclusion)] ,
      nodeValue 7 [nodeValue 9 [nodeValue 7 [fcode(body.abstractFreeTop), fcode(conclusion)]] ,
        nodeValue 7 [nodeValue 10 [fcode(body.abstractFreeTop)] , fcode(conclusion)]]]) = true at h
    simpa using h
  | equality_substitution sort left right body =>
    cases ‹SetSort›
    have h := accept_shape rule25 (by table_mem)
      (fun i : Fin 6 => [free.length, tcode(left), tcode(right), fcode(body),
        fcode(body.instantiateTop left), fcode(body.instantiateTop right)][i])
      (by
        simp only [rule25, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨term_accept left, term_accept right, formula_accept body,
          instantiate_accept body left, instantiate_accept body right⟩)
    exact h
  | equality_reflexivity point =>
    cases ‹SetSort›
    have h := accept_shape rule26 (by table_mem)
      (fun i : Fin 2 => [free.length, tcode(point)][i])
      (List.forall_mem_singleton.mpr (term_accept point))
    exact h

end YesMetaZFC.Automation.ObjectLogicalAxiom
