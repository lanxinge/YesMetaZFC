import YesMetaZFC.Logic.FirstOrder.FormalSystem.QuineEncoding.FormulaStructuralCorrectness
import YesMetaZFC.Tactic.Metatheory

/-!
# 自由变量出现性在 Quine 编码下的保持

先按节点给出出现关系的见证，再沿项与参数列的相互递归、公式的结构归纳传递出现性。
量词只增加约束变量上下文，自由变量的索引始终保持不变。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.QuineEncoding

open Nonlogical.BasicSetTheory
open scoped Nonlogical.BasicSetTheory.Symbols
open scoped FormalSystem.Symbols

set_option autoImplicit false

mutual

noncomputable def Term.free_index_occurs {σ : Signature} {bound free : SortContext σ}
    {sort : σ.SortSymbol} (index : Nat) : Term σ bound free sort → Prop
  | .bvar _ => False
  | .fvar entry => entry.index = index
  | .app _ arguments => Arguments.free_index_occurs index arguments

noncomputable def Arguments.free_index_occurs {σ : Signature} {bound free : SortContext σ}
    {sorts : List σ.SortSymbol} (index : Nat) : Arguments σ bound free sorts → Prop
  | .nil => False
  | .cons head tail =>
      Term.free_index_occurs index head ∨
        Arguments.free_index_occurs index tail

noncomputable def Formula.free_index_occurs {σ : Signature} {bound free : SortContext σ}
    (index : Nat) : Formula σ bound free → Prop
  | .falsum => False
  | .truth => False
  | .rel _ arguments => Arguments.free_index_occurs index arguments
  | .equal left right =>
      Term.free_index_occurs index left ∨
        Term.free_index_occurs index right
  | .neg body => Formula.free_index_occurs index body
  | .conj left right =>
      Formula.free_index_occurs index left ∨
        Formula.free_index_occurs index right
  | .disj left right =>
      Formula.free_index_occurs index left ∨
        Formula.free_index_occurs index right
  | .imp left right =>
      Formula.free_index_occurs index left ∨
        Formula.free_index_occurs index right
  | .iff left right =>
      Formula.free_index_occurs index left ∨
        Formula.free_index_occurs index right
  | .forallE _ body => Formula.free_index_occurs index body
  | .existsE _ body => Formula.free_index_occurs index body

end

open FirstOrder.Derives (iff_elim_right exists_intro existsFreePrefix_intro)

local notation:40 "⊢ₑ " φ:40 => ([] : Context signature []) ⊢ₘ[expression_encoding_theory] φ
local notation "Occₘ(" k ", " i ", " c ")" =>
  free_var_occursₘ(syntax_code_kind_term k, numₘ(i), c)

/-! ## 出现关系的节点见证 -/

private theorem occ_num_subst {s t : SetContext}
    (τ : VariableSubstitution signature s [] t) (n : Nat) :
    (numₘ(n) : SetOpenTerm s).substituteFree τ = numₘ(n) :=
  finite_numeral_term_substituteMapped VariableSubstitution.boundId τ n

private theorem occ_node_subst {s t : SetContext}
    (τ : VariableSubstitution signature s [] t) (k : StructuralCodeTag)
    (xs : List (SetOpenTerm s)) :
    (structural_node_code_term k xs).substituteFree τ =
      structural_node_code_term k (xs.map fun x => x.substituteFree τ) :=
  structural_node_code_term_substituteMapped VariableSubstitution.boundId τ k xs

/-- 二元节点由节点等式及任一子项的出现性作证。 -/
private theorem occ_pair (c : Code) {p q : SetSentence}
    (h : (⊢ₑ p) ∨ (⊢ₑ q)) : ⊢ₑ (c ≐ₘ c) ∧ₘ (p ∨ₘ q) := by
  rcases h with h | h <;> deriveₘ

/-- 节点的类别和索引、符号的元数和编号都用一对自然数作守卫。 -/
private theorem occ_params (a b : Nat) {p : SetSentence} (h : ⊢ₑ p) :
    ⊢ₑ ((numₘ(a) ∈ₘ ωₘ) ∧ₘ (numₘ(b) ∈ₘ ωₘ)) ∧ₘ p := by
  deriveₘ [finite_numeral_mem_expression (free := []) (Γ := []) a,
    finite_numeral_mem_expression (free := []) (Γ := []) b]

private theorem occ_leaf (i : Nat) (hc : ⊢ₑ free_var_codeₘ(numₘ(i)) ∈ₘ ωₘ) :
    ⊢ₑ Occₘ(.term, i, free_var_codeₘ(numₘ(i))) := by
  apply iff_elim_right (free_variable_occurs_definition_instance_derives _ _ _)
  refine .conj_intro (occ_params (syntax_code_kind .term) i hc)
    (.disj_intro_left (.conj_intro (.eq_refl _) (.disj_intro_left ?_)))
  apply exists_intro (numₘ(i) : Code)
  simp only [subst_free, Formula.instantiateTop_abstractFreeTop, occ_node_subst, List.map]
  exact .conj_intro (finite_numeral_mem_expression i) (.conj_intro (.eq_refl _) (.eq_refl _))

private theorem occ_app (i a s : Nat) (xs : Code)
    (hc : ⊢ₑ app_codeₘ(numₘ(a), numₘ(s), xs) ∈ₘ ωₘ)
    (h : ⊢ₑ Occₘ(.termList, i, xs)) :
    ⊢ₑ Occₘ(.term, i, app_codeₘ(numₘ(a), numₘ(s), xs)) := by
  apply iff_elim_right (free_variable_occurs_definition_instance_derives _ _ _)
  refine .conj_intro (occ_params (syntax_code_kind .term) i hc)
    (.disj_intro_left (.conj_intro (.eq_refl _) (.disj_intro_right ?_)))
  dsimp
  apply existsFreePrefix_intro (.cons xs (.cons (numₘ(s)) (.cons (numₘ(a)) .nil)))
  simp only [subst_free, occ_node_subst, List.map, syntax_code_kind_term, occ_num_subst,
    term_weaken_free_three]
  exact occ_params a s (.conj_intro (.eq_refl _) h)

private theorem occ_cons (i : Nat) (x xs : Code)
    (hc : ⊢ₑ code_consₘ(x, xs) ∈ₘ ωₘ)
    (h : (⊢ₑ Occₘ(.term, i, x)) ∨ (⊢ₑ Occₘ(.termList, i, xs))) :
    ⊢ₑ Occₘ(.termList, i, code_consₘ(x, xs)) := by
  apply iff_elim_right (free_variable_occurs_definition_instance_derives _ _ _)
  refine .conj_intro (occ_params (syntax_code_kind .termList) i hc)
    (.disj_intro_right (.disj_intro_left (.conj_intro (.eq_refl _) ?_)))
  dsimp
  apply existsFreePrefix_intro (.cons xs (.cons x .nil))
  simp only [subst_free, occ_num_subst, term_weaken_free_two]
  exact occ_pair _ h

/- 公式节点的分支顺序与出现关系的定义一致，依次为等号、隶属、谓词、否定、蕴含和全称量词。 -/
private theorem occ_binary (k : StructuralCodeTag) (hk : k = .equality ∨ k = .membership)
    (i : Nat) (x y : Code)
    (hc : ⊢ₑ structural_node_code_term k [x, y] ∈ₘ ωₘ)
    (h : (⊢ₑ Occₘ(.term, i, x)) ∨ (⊢ₑ Occₘ(.term, i, y))) :
    ⊢ₑ Occₘ(.formula, i, structural_node_code_term k [x, y]) := by
  apply iff_elim_right (free_variable_occurs_definition_instance_derives _ _ _)
  refine .conj_intro (occ_params (syntax_code_kind .formula) i hc)
    (.disj_intro_right (.disj_intro_right (.conj_intro (.eq_refl _) ?_)))
  rcases hk with rfl | rfl
  case' inl => refine .disj_intro_left ?_
  case' inr => refine .disj_intro_right (.disj_intro_left ?_)
  all_goals
    dsimp
    apply existsFreePrefix_intro (.cons y (.cons x .nil))
    simp only [subst_free, occ_node_subst, List.map, syntax_code_kind_term, occ_num_subst,
      term_weaken_free_two]
    exact occ_pair _ h

private theorem occ_pred (i a s : Nat) (xs : Code)
    (hc : ⊢ₑ pred_codeₘ(numₘ(a), numₘ(s), xs) ∈ₘ ωₘ)
    (h : ⊢ₑ Occₘ(.termList, i, xs)) :
    ⊢ₑ Occₘ(.formula, i, pred_codeₘ(numₘ(a), numₘ(s), xs)) := by
  apply iff_elim_right (free_variable_occurs_definition_instance_derives _ _ _)
  refine .conj_intro (occ_params (syntax_code_kind .formula) i hc)
    (.disj_intro_right (.disj_intro_right (.conj_intro (.eq_refl _) ?_)))
  refine .disj_intro_right (.disj_intro_right (.disj_intro_left ?_))
  dsimp
  apply existsFreePrefix_intro (.cons xs (.cons (numₘ(s)) (.cons (numₘ(a)) .nil)))
  simp only [subst_free, occ_node_subst, List.map, syntax_code_kind_term, occ_num_subst,
    term_weaken_free_three]
  exact occ_params a s (.conj_intro (.eq_refl _) h)

private theorem occ_unary (k : StructuralCodeTag) (hk : k = .negation ∨ k = .universal)
    (i : Nat) (x : Code)
    (hc : ⊢ₑ structural_node_code_term k [x] ∈ₘ ωₘ)
    (h : ⊢ₑ Occₘ(.formula, i, x)) :
    ⊢ₑ Occₘ(.formula, i, structural_node_code_term k [x]) := by
  apply iff_elim_right (free_variable_occurs_definition_instance_derives _ _ _)
  refine .conj_intro (occ_params (syntax_code_kind .formula) i hc)
    (.disj_intro_right (.disj_intro_right (.conj_intro (.eq_refl _) ?_)))
  refine .disj_intro_right (.disj_intro_right (.disj_intro_right ?_))
  rcases hk with rfl | rfl
  case' inl => refine .disj_intro_left ?_
  case' inr => refine .disj_intro_right (.disj_intro_right ?_)
  all_goals
    dsimp
    apply existsFreePrefix_intro (.cons x .nil)
    simp only [subst_free, occ_node_subst, List.map, syntax_code_kind_term, occ_num_subst]
    exact .conj_intro (.eq_refl _) h

private theorem occ_imp (i : Nat) (x y : Code)
    (hc : ⊢ₑ imp_codeₘ(x, y) ∈ₘ ωₘ)
    (h : (⊢ₑ Occₘ(.formula, i, x)) ∨ (⊢ₑ Occₘ(.formula, i, y))) :
    ⊢ₑ Occₘ(.formula, i, imp_codeₘ(x, y)) := by
  apply iff_elim_right (free_variable_occurs_definition_instance_derives _ _ _)
  refine .conj_intro (occ_params (syntax_code_kind .formula) i hc)
    (.disj_intro_right (.disj_intro_right (.conj_intro (.eq_refl _) ?_)))
  refine .disj_intro_right (.disj_intro_right (.disj_intro_right ?_))
  refine .disj_intro_right (.disj_intro_left ?_)
  dsimp
  apply existsFreePrefix_intro (.cons y (.cons x .nil))
  simp only [subst_free, occ_node_subst, List.map, syntax_code_kind_term, occ_num_subst,
    term_weaken_free_two]
  exact occ_pair _ h

/-! ## 项和异质参数列 -/

private theorem occ_cast {σ : Signature} {bound free : SortContext σ}
    {s t : List σ.SortSymbol} {i : Nat} (e : s = t) {xs : Arguments σ bound free s}
    (h : Arguments.free_index_occurs i xs) : Arguments.free_index_occurs i (e ▸ xs) := by
  subst e
  exact h

mutual

/-- 项的出现性沿参数列递归传递到结构码。 -/
theoremₛ quote_term_free_index_occurs
    {σ} [QuotationNumbering σ] {bound free} {sort}
    (index : Nat) (term : Term σ bound free sort)
    (h : Term.free_index_occurs index term) :
    ⊢ₑ Occₘ(.term, index, quote_term term) := by
  match term with
  | .bvar _ => exact False.elim h
  | .fvar x =>
      have e : x.index = index := h
      subst index
      exact occ_leaf x.index (quote_term_code_mem_expression (.fvar (bound := bound) x))
  | .app f xs =>
      have hx : Arguments.free_index_occurs index xs := h
      cases e : σ.funcDomain f with
      | nil =>
          -- 零元函数编码为常量，空参数列中不可能出现自由变量。
          have hn := occ_cast e hx
          generalize e ▸ xs = ys at hn
          cases ys
          exact False.elim hn
      | cons _ _ =>
          have hc := quote_term_code_mem_expression (.app f xs)
          simp only [quote_term, e] at hc ⊢
          exact occ_app index _ _ _ hc (quote_arguments_free_index_occurs index xs hx)

/-- 参数列的出现性来自首项或余列。 -/
theoremₛ quote_arguments_free_index_occurs
    {σ} [QuotationNumbering σ] {bound free} {sorts}
    (index : Nat) (arguments : Arguments σ bound free sorts)
    (h : Arguments.free_index_occurs index arguments) :
    ⊢ₑ Occₘ(.termList, index, quote_arguments arguments) := by
  match arguments with
  | .nil => exact False.elim h
  | .cons x xs =>
      apply occ_cons index (quote_term x) (quote_arguments xs)
        (quote_arguments_code_mem_expression (.cons x xs))
      exact h.imp (quote_term_free_index_occurs index x)
        (quote_arguments_free_index_occurs index xs)

end

/-- 自由变量在它自身的编码中出现。 -/
theoremₛ quote_free_variable_term_occurs
    {σ : Signature} [QuotationNumbering σ]
    {bound free : SortContext σ} {sort : σ.SortSymbol} (entry : Variable free sort) :
    ⊢ₑ Occₘ(.term, entry.index, quote_term (bound := bound) (.fvar entry)) :=
  quote_term_free_index_occurs entry.index (.fvar entry) rfl

/-! ## 公式的 Hilbert 编译像 -/

/-- 双条件把两个分量各编码两次，但不改变出现的自由变量。 -/
private theorem occ_hilbertize {σ : Signature} {bound free : SortContext σ}
    (s : σ.SortSymbol) (i : Nat) (φ : Formula σ bound free) :
    Formula.free_index_occurs i (Formula.hilbertize s φ) ↔ Formula.free_index_occurs i φ := by
  induction φ <;>
    simp [Formula.hilbertize, Formula.hilbert_truth, Formula.hilbert_falsum,
      Formula.hilbert_conj, Formula.hilbert_iff, Formula.free_index_occurs, Term.free_index_occurs,
      *, or_comm]

/-- 隶属关系的两个参数直接编码为子项，普通谓词则保存整列参数。 -/
private theorem occ_relation {σ : Signature} [QuotationNumbering σ]
    {bound free : SortContext σ} (i : Nat) (r : σ.RelSymbol)
    (xs : Arguments σ bound free (σ.relDomain r)) (h : Arguments.free_index_occurs i xs) :
    ⊢ₑ Occₘ(.formula, i, quote_relation r xs) := by
  have hc := quote_hilbert_code_mem_expression (.rel r xs)
  change ⊢ₑ quote_relation r xs ∈ₘ ωₘ at hc
  cases e : QuotationNumbering.relation_kind r with
  | membership =>
      have hy := occ_cast (QuotationNumbering.membership_domain r e) h
      generalize he : QuotationNumbering.membership_domain r e ▸ xs = ys at hy
      match ys with
      | .cons x (.cons y .nil) =>
          simp only [Arguments.free_index_occurs, or_false] at hy
          rw [quote_relation_membership_eq r xs e,
            quote_membership_arguments_cons_eq r xs e x y he] at hc ⊢
          exact occ_binary .membership (Or.inr rfl) i (quote_term x) (quote_term y) hc
            (hy.imp (quote_term_free_index_occurs i x) (quote_term_free_index_occurs i y))
  | predicate =>
      rw [quote_relation_predicate_eq r xs e] at hc ⊢
      exact occ_pred i _ _ _ hc (quote_arguments_free_index_occurs i xs h)

/-- 公式中出现的自由变量，在该公式的 Quine 码中也可证出现。 -/
theoremₛ quote_formula_free_index_occurs
    {σ : Signature} [QuotationNumbering σ] {bound free : SortContext σ}
    (index : Nat) (formula : Formula σ bound free) (h : Formula.free_index_occurs index formula) :
    ⊢ₑ Occₘ(.formula, index, quote formula) := by
  have step := Formula.hilbertize_induction (σ := σ) QuotationNumbering.objectSort
    (motive := fun {_ _} φ => Formula.free_index_occurs index φ →
      ⊢ₑ Occₘ(.formula, index, quote_hilbert φ))
    (fun r xs h => occ_relation index r xs h)
    (fun x y h => occ_binary .equality (Or.inl rfl) index (quote_term x) (quote_term y)
      (quote_hilbert_code_mem_expression (.equal x y))
      (h.imp (quote_term_free_index_occurs index x) (quote_term_free_index_occurs index y)))
    (fun φ ih h => occ_unary .negation (Or.inl rfl) index (quote_hilbert φ)
      (quote_hilbert_code_mem_expression (.neg φ)) (ih h))
    (fun φ ψ ih jh h => occ_imp index (quote_hilbert φ) (quote_hilbert ψ)
      (quote_hilbert_code_mem_expression (.imp φ ψ)) (h.imp ih jh))
    (fun s φ ih h => occ_unary .universal (Or.inr rfl) index (quote_hilbert φ)
      (quote_hilbert_code_mem_expression (.forallE s φ)) (ih h))
    formula
  exact step ((occ_hilbertize _ index formula).mpr h)

end YesMetaZFC.Logic.FirstOrder.FormalSystem.QuineEncoding
