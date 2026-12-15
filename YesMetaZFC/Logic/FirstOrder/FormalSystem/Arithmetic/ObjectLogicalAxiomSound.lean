import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectLogicalAxiom

/-! # 逻辑公理局部模式的类型可靠性

任意被接受的数码都重构为实际 HilbertBaseAxiom 证书，并保留参数码与结论码。
-/
namespace YesMetaZFC.Automation.ObjectLogicalAxiom
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT NatPacket IntrinsicQuotation ObjectHorn ObjectCodeProjection
set_option autoImplicit false

local notation "fcode(" φ ")" => treeValue (SyntaxEncode.formula φ)
local notation "tcode(" t ")" => treeValue (SyntaxEncode.term t)

noncomputable abbrev ctx (n : Nat) : SetContext := List.replicate n SetSort.set

inductive Meaning : Nat → Prop where
  | logical (free : Nat) (formula : SetOpenFormula (ctx free)) (certificate : HilbertBaseAxiom signature formula) :
      Meaning (nodeValue 0 [free, treeValue (LogicalAxiomEncode.encode certificate), fcode(formula)])

private theoremₛ formula_query (bound free input : Nat)
    (h : queryChecked false (nodeValue 4 [bound, free, input]) = true) :
    ∃ formula : SetFormula (ctx bound) (ctx free), fcode(formula) = input := by
  exact (ObjectFormulaSyntax.checked_iff (ctx bound) (ctx free) input).mp
    (by simpa [ctx, queryChecked, ObjectFormulaSyntax.checked] using h)

private theoremₛ term_query (free input)
    (h : queryChecked false (nodeValue 0 [0, free, input]) = true) :
    ∃ term : SetOpenTerm (ctx free), tcode(term) = input := by
  exact (ObjectFormulaSyntax.checked_term_iff [] (ctx free) input).mp (by simpa [ctx, queryChecked] using h)

private theorem abstract_query {free : SetContext} (input : SetOpenFormula (SetSort.set :: free))
    {a : Nat} (ha : fcode(input) = a) (output : Nat)
    (h : queryChecked true (nodeValue 3 [1, 0, 0, a, output]) = true) :
    fcode(input.abstractFreeTop) = output := by
  rw [← ha] at h
  exact (ObjectSyntaxTransform.checked_abstractTop input output).mp h

private theorem instantiate_query {free} (input : SetFormula [SetSort.set] free)
    (point : SetOpenTerm free) {a b : Nat} (ha : fcode(input) = a)
    (hb : tcode(point) = b) (output : Nat)
    (h : queryChecked true (nodeValue 3 [2, 0, b, a, output]) = true) :
    fcode(input.instantiateTop point) = output := by
  rw [← ha, ← hb] at h
  exact (ObjectSyntaxTransform.checked_instantiateTop input point output).mp h

/-- 参数查询逐槽给出实际公式。按槽数归纳汇集整列，不需要选择公理。 -/
private theorem recover_prop {n : Nat} (v : Fin (n+1) → Nat)
    (h : ∀ q ∈ (List.finRange n).map
        (fun i => grammar false (.literal 0) (.var 0) (.var i.succ)),
      queryChecked q.1 (q.2.eval v) = true) :
    ∃ ps : Fin n → SetOpenFormula (ctx (v 0)),
      ∀ i, fcode(ps i) = v i.succ := by
  have collect (m : Nat) (xs : Fin m → Nat)
      (hx : ∀ i, queryChecked false (nodeValue 4 [0, v 0, xs i]) = true) :
      ∃ ps : Fin m → SetOpenFormula (ctx (v 0)), ∀ i, fcode(ps i) = xs i := by
    induction m with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨p, hp⟩ := formula_query 0 (v 0) (xs 0) (hx 0)
      obtain ⟨ps, hs⟩ := ih (fun i => xs i.succ) (fun i => hx i.succ)
      exact ⟨Fin.cases p ps, Fin.cases hp hs⟩
  exact collect n (fun i => v i.succ)
    (fun i => h _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

attribute [local simp] LogicalAxiomEncode.encode SyntaxEncode.formula Formula.forallFreeTop
  Formula.existsFreeTop SyntaxCodeRenaming.vacuous_body head node imp neg conj disj iffE allE exE eqE
  List.finRange_succ leaf

set_option maxHeartbeats 1000000 in
private theoremₛ rule_sound (shape : Shape) (hShape : shape ∈ shapes) (values : Fin shape.arity → Nat)
    (hQueries : ∀ query, query ∈ shape.queries → queryChecked query.1 (query.2.eval values) = true) :
    Meaning (shape.head.eval values) := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hShape
  rcases hShape with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | other
  -- 后七条还需要验证量词替换、抽象化或项的语法。
  rotate_right
  · rcases other with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only [rule20, rule21, rule22, rule23, rule24, rule25, rule26] at values hQueries ⊢
    all_goals simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hQueries
    · obtain ⟨q1, q2, q3⟩ := hQueries
      obtain_dep ⟨body, hbody⟩ := formula_query 1 (values 0) (values 1) q1
      obtain_dep ⟨point, hpoint⟩ := term_query (values 0) (values 2) q2
      have hResult3 := instantiate_query body point hbody hpoint (values 3) q3
      simpa [Expr.eval, hbody, hpoint, hResult3] using
        Meaning.logical (values 0) _ (.forall_specialization SetSort.set body point)
    · obtain ⟨q1, q2, q3, q4⟩ := hQueries
      obtain_dep ⟨a, ha⟩ := formula_query 0 (values 0 + 1) (values 1) q1
      obtain_dep ⟨b, hb⟩ := formula_query 0 (values 0 + 1) (values 2) q2
      have hResult3 := abstract_query a ha (values 3) q3
      have hResult4 := abstract_query b hb (values 4) q4
      simpa [Expr.eval, ha, hb, hResult3, hResult4] using
        Meaning.logical (values 0) _ (.forall_distribution SetSort.set a b)
    · obtain_dep ⟨body, hbody⟩ := formula_query 0 (values 0) (values 1) hQueries
      simpa [Expr.eval, hbody] using
        Meaning.logical (values 0) _ (.vacuous_forall SetSort.set body)
    · obtain ⟨q1, q2, q3⟩ := hQueries
      obtain_dep ⟨body, hbody⟩ := formula_query 1 (values 0) (values 1) q1
      obtain_dep ⟨point, hpoint⟩ := term_query (values 0) (values 2) q2
      have hResult3 := instantiate_query body point hbody hpoint (values 3) q3
      simpa [Expr.eval, hbody, hpoint, hResult3] using
        Meaning.logical (values 0) _ (.exists_introduction SetSort.set body point)
    · obtain ⟨q1, q2, q3⟩ := hQueries
      obtain_dep ⟨body, hbody⟩ := formula_query 0 (values 0 + 1) (values 1) q1
      obtain_dep ⟨conclusion, hconclusion⟩ := formula_query 0 (values 0) (values 2) q2
      have hResult3 := abstract_query body hbody (values 3) q3
      simpa [Expr.eval, hbody, hconclusion, hResult3] using
        Meaning.logical (values 0) _ (.exists_elimination SetSort.set body conclusion)
    · obtain ⟨q1, q2, q3, q4, q5⟩ := hQueries
      obtain_dep ⟨left, hleft⟩ := term_query (values 0) (values 1) q1
      obtain_dep ⟨right, hright⟩ := term_query (values 0) (values 2) q2
      obtain_dep ⟨body, hbody⟩ := formula_query 1 (values 0) (values 3) q3
      have hResult4 := instantiate_query body left hbody hleft (values 4) q4
      have hResult5 := instantiate_query body right hbody hright (values 5) q5
      simpa [Expr.eval, hleft, hright, hbody, hResult4, hResult5] using
        Meaning.logical (values 0) _ (.equality_substitution SetSort.set left right body)
    · obtain_dep ⟨point, hpoint⟩ := term_query (values 0) (values 1) hQueries
      simpa [Expr.eval, hpoint] using
        Meaning.logical (values 0) _ (.equality_reflexivity point)
  -- 仅改写实际参数的码，保持配数和整行求值的封装。
  all_goals
    dsimp only [rule0, rule1, rule2, rule3, rule4, rule5, rule6, rule7, rule8, rule9,
      rule10, rule11, rule12, rule13, rule14, rule15, rule16, rule17, rule18, rule19, prop] at values hQueries ⊢
    obtain ⟨ps, hp⟩ := recover_prop values hQueries
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.implication_distribution (ps 0) (ps 1) (ps 2))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.self_implication (ps 0))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.weakening (ps 0) (ps 1))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.contradiction (ps 0) (ps 1))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.classical (ps 0))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.explosion (ps 0) (ps 1))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.case_analysis (ps 0) (ps 1))
  · simpa [Expr.eval] using Meaning.logical (values 0) _ (.truth_intro)
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.falsum_elimination (ps 0))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.negation_intro (ps 0))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.negation_elimination (ps 0))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.conjunction_intro (ps 0) (ps 1))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.conjunction_elim_left (ps 0) (ps 1))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.conjunction_elim_right (ps 0) (ps 1))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.disjunction_intro_left (ps 0) (ps 1))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.disjunction_intro_right (ps 0) (ps 1))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.disjunction_elimination (ps 0) (ps 1) (ps 2))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.biconditional_intro (ps 0) (ps 1))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.biconditional_elim_left (ps 0) (ps 1))
  · simpa [Expr.eval, hp] using Meaning.logical (values 0) _ (.biconditional_elim_right (ps 0) (ps 1))

/-- 全自然数的可靠性；结论确实有当前 Hilbert 核的逻辑公理证书。 -/
theoremₛ checked_sound (root : Nat) (h : checked root = true) : Meaning root := by
  obtain_dep ⟨shape, hShape, values, _, rfl, hQueries⟩ := (checked_iff root).mp h
  balance [rule_sound]

end YesMetaZFC.Automation.ObjectLogicalAxiom
