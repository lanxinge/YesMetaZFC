import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaJoinGraph

section _merged_0_SchemaJoinMatrix
/-! # 中间码矩阵的正负推导与真实模式流水线规格 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaJoin
open Nonlogical.BasicSetTheory QuineEncoding NatPacket IntrinsicQuotation
open _root_.YesMetaZFC.Automation ObjectHorn ObjectArithmeticTerm
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def witnesses (kind : SchemaTemplate.Kind) (n : Nat) (bodies : Fin 3 → Tree) (i : Fin 7) : Nat :=
  ([listValue ((site kind 0).table n), listValue ((site kind 1).table n), listValue ((site kind 2).table n),
    treeValue (bodies 0), treeValue (bodies 1), treeValue (bodies 2), treeValue (SchemaTemplate.build kind bodies)])[i.val]

@[simp] theorem witnesses_table (kind : SchemaTemplate.Kind) (n : Nat) (bodies : Fin 3 → Tree) (i : Fin 3) :
    witnesses kind n bodies (tableSlot i) = listValue ((site kind i).table n) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rfl

@[simp] theorem witnesses_body (kind : SchemaTemplate.Kind) (n : Nat) (bodies : Fin 3 → Tree) (i : Fin 3) :
    witnesses kind n bodies (bodySlot i) = treeValue (bodies i) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rfl

@[simp] theorem witnesses_core (kind : SchemaTemplate.Kind) (n : Nat) (bodies : Fin 3 → Tree) :
    witnesses kind n bodies 6 = treeValue (SchemaTemplate.build kind bodies) := rfl

theorem witnesses_bound (kind : SchemaTemplate.Kind) (n : Nat) (input : Tree) (bodies : Fin 3 → Tree)
    (h : CorrectInputs kind n input bodies) (i : Fin 7) :
    witnesses kind n bodies i < limitValue n (treeValue (SchemaClosure.close n (SchemaTemplate.build kind bodies))) := by
  have ht : ∀ j : Fin 3, witnesses kind n bodies (tableSlot j) < limitValue n (treeValue (SchemaClosure.close n (SchemaTemplate.build kind bodies))) := by
    intro j
    rw [witnesses_table]
    exact Nat.lt_succ_of_le (Nat.le_trans (table_bound _ n) (ProofCode.left_le_godel_pair_value _ _))
  have hc : treeValue (SchemaTemplate.build kind bodies) ≤ treeValue (SchemaClosure.close n (SchemaTemplate.build kind bodies)) := by
    rw [SchemaClosure.close, ObjectUnaryIteration.tree_value]
    exact core_le_close _ _
  have hb : ∀ j : Fin 3, witnesses kind n bodies (bodySlot j) < limitValue n (treeValue (SchemaClosure.close n (SchemaTemplate.build kind bodies))) := by
    intro j
    rw [witnesses_body]
    exact Nat.lt_succ_of_le (Nat.le_trans (body_le_core kind n input bodies h j)
      (Nat.le_trans hc (ProofCode.right_le_godel_pair_value _ _)))
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact hb 0
  · exact hb 1
  · exact hb 2
  · exact Nat.lt_succ_of_le (Nat.le_trans hc (ProofCode.right_le_godel_pair_value _ _))

theorem matrix_positive (kind : SchemaTemplate.Kind) (n : Nat) (input : Tree) (bodies : Fin 3 → Tree)
    (h : CorrectInputs kind n input bodies) :
    Derives intrinsic_zfc_theory [] (matrix kind (fun i => (numₘ(witnesses kind n bodies i) : Code))
      (numₘ(n)) (numₘ(treeValue input)) (numₘ(treeValue (SchemaClosure.close n (SchemaTemplate.build kind bodies))))) := by
  apply allOf_intro
  intro φ hφ
  simp only [checks, List.mem_append, List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with (⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl)
  · rw [witnesses_table]
    exact SchemaTable.positive _ _
  · rw [target_numeral, witnesses_table, witnesses_body]
    exact SchemaObjectGraph.Rename.positive _ _ _ _ (h i)
  · simp only [witnesses_body, witnesses_core]
    exact SchemaTemplate.positive kind _ _ (ObjectTreeTemplate.Template.value_plug _ _).symm
  · rw [witnesses_core]
    exact SchemaClosure.positive n _ _ (ObjectUnaryIteration.tree_value 9 n _).symm

private theorem table_mem (kind : SchemaTemplate.Kind) (env : Fin 7 → Code) (n input output : Code) (i : Fin 3) :
    SchemaTable.condition (numₘ((SchemaTable.entry (site kind i)).tag)) n (env (tableSlot i)) ∈ checks kind env n input output :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

private theorem rename_mem (kind : SchemaTemplate.Kind) (env : Fin 7 → Code) (n input output : Code) (i : Fin 3) :
    SchemaObjectGraph.Rename.condition (target (site kind i) n) (env (tableSlot i)) input (env (bodySlot i)) ∈ checks kind env n input output :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

private theorem core_mem (kind : SchemaTemplate.Kind) (env : Fin 7 → Code) (n input output : Code) :
    SchemaTemplate.condition (numₘ(kind.tag)) (fun i => env (bodySlot i)) (env 6) ∈ checks kind env n input output :=
  List.mem_append_right _ List.mem_cons_self

private theorem close_mem (kind : SchemaTemplate.Kind) (env : Fin 7 → Code) (n input output : Code) :
    SchemaClosure.condition n (env 6) output ∈ checks kind env n input output :=
  List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- 此处的中间见证是任意自然数，不要求预先解码成表或正文。 -/
theorem matrix_negative (kind : SchemaTemplate.Kind) (n : Nat) (input : Tree) (output : Nat)
    (hBad : (SchemaClosure.run kind n input).map treeValue ≠ some output) (values : Fin 7 → Nat) :
    Derives intrinsic_zfc_theory [] (¬ₘ matrix kind (fun i => (numₘ(values i) : Code))
      (numₘ(n)) (numₘ(treeValue input)) (numₘ(output))) := by
  by_cases hTables : ∀ i, listValue ((site kind i).table n) = values (tableSlot i)
  · by_cases hRenames : ∀ i, (rename kind n input i).map treeValue = some (values (bodySlot i))
    · have hExists : ∀ i, ∃ body, rename kind n input i = some body ∧ treeValue body = values (bodySlot i) :=
        fun i => Option.map_eq_some_iff.mp (hRenames i)
      obtain_dep ⟨body0, hBody0, hValue0⟩ := hExists 0
      obtain_dep ⟨body1, hBody1, hValue1⟩ := hExists 1
      obtain_dep ⟨body2, hBody2, hValue2⟩ := hExists 2
      let bodies : Fin 3 → Tree := SchemaTemplate.three body0 body1 body2
      have hBodies : CorrectInputs kind n input bodies := by
        intro i
        exact Fin.cases hBody0 (Fin.cases hBody1 (Fin.cases hBody2 (fun j => Fin.elim0 j))) i
      have hValues : ∀ i, treeValue (bodies i) = values (bodySlot i) := by
        intro i
        exact Fin.cases hValue0 (Fin.cases hValue1 (Fin.cases hValue2 (fun j => Fin.elim0 j))) i
      by_cases hCore : kind.shape.expr.eval (fun i => values (bodySlot i)) = values 6
      · apply allOf_negative_of_member (close_mem kind _ _ _ _)
        apply SchemaClosure.negative
        intro hClosed
        apply hBad
        rw [run_of_inputs kind n input bodies hBodies, Option.map_some]
        congr 1
        rw [SchemaClosure.close, ObjectUnaryIteration.tree_value, SchemaTemplate.build,
          ObjectTreeTemplate.Template.value_plug]
        simp only [hValues]
        exact hCore ▸ hClosed
      · exact allOf_negative_of_member (core_mem kind _ _ _ _) (SchemaTemplate.negative kind _ _ hCore)
    · obtain ⟨i, hi⟩ : ∃ i, (rename kind n input i).map treeValue ≠ some (values (bodySlot i)) := Decidable.not_forall.mp hRenames
      apply allOf_negative_of_member (rename_mem kind _ _ _ _ i)
      rw [target_numeral, ← hTables i]
      exact SchemaObjectGraph.Rename.negative_number _ _ _ _ hi
  · obtain ⟨i, hi⟩ : ∃ i, listValue ((site kind i).table n) ≠ values (tableSlot i) := Decidable.not_forall.mp hTables
    exact allOf_negative_of_member (table_mem kind _ _ _ _ i) (SchemaTable.negative _ _ _ hi)

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaJoin
end _merged_0_SchemaJoinMatrix

section _merged_1_SchemaJoinDerives
/-! # 统一模式对象公式的无合同正负 Derives -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaJoin
open Nonlogical.BasicSetTheory QuineEncoding NatPacket IntrinsicQuotation
open _root_.YesMetaZFC.Automation ObjectHorn ObjectArithmeticTerm
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

theorem limit_evaluate (n output : Nat) :
    Derives intrinsic_zfc_theory [] ((limitTerm (numₘ(n)) (numₘ(output)) : Code) ≐ₘ numₘ(limitValue n output)) :=
  successor_term_congr_of_equality _ _ (Metatheory.Derives.equality_trans
    (IntrinsicPairing.pair_congr_of_equalities _ _ _ _
      (tableBound_evaluate intrinsic_zfc_arithmetic_support n) (Metatheory.Derives.equality_refl _))
    (intrinsic_zfc_certificate_core.pair_value _ _))

theorem bounded_positive (kind : SchemaTemplate.Kind) (n : Nat) (input : Tree) (bodies : Fin 3 → Tree)
    (h : CorrectInputs kind n input bodies) :
    Derives intrinsic_zfc_theory [] (bounded kind
      (numₘ(limitValue n (treeValue (SchemaClosure.close n (SchemaTemplate.build kind bodies)))))
      (numₘ(n)) (numₘ(treeValue input)) (numₘ(treeValue (SchemaClosure.close n (SchemaTemplate.build kind bodies))) : Code)) := by
  unfold bounded FormulaTemplate.instantiate boundedTemplate
  apply quantify_positive (values := witnesses kind n bodies)
  · intro i
    simpa [arguments, Term.substituteMapped, VariableSubstitution.cons] using
      numeral_mem_of_lt intrinsic_zfc_arithmetic_support.contains_successor (witnesses_bound kind n input bodies h i)
  · simpa [arguments, Term.substituteMapped, VariableSubstitution.cons] using matrix_positive kind n input bodies h

theorem bounded_negative (kind : SchemaTemplate.Kind) (limit n : Nat) (input : Tree) (output : Nat)
    (h : (SchemaClosure.run kind n input).map treeValue ≠ some output) :
    Derives intrinsic_zfc_theory [] (¬ₘ bounded kind (numₘ(limit)) (numₘ(n)) (numₘ(treeValue input)) (numₘ(output) : Code)) := by
  unfold bounded FormulaTemplate.instantiate boundedTemplate
  apply quantify_negative intrinsic_zfc_certificate_core.toFiniteCore (limit := limit)
  · rfl
  · intro values _
    simpa [arguments, Term.substituteMapped, VariableSubstitution.cons] using matrix_negative kind n input output h values

@[simp] theorem bounded_instantiateTop (kind : SchemaTemplate.Kind) (point n input output : Code) :
    (bounded kind (.bvar .here) (n.weakenBound SetSort.set) (input.weakenBound SetSort.set)
      (output.weakenBound SetSort.set)).instantiateTop point = bounded kind point n input output := by
  simp [Formula.instantiateTop, Formula.substitute, Substitution.instantiateTop,
    Term.substituteMapped, VariableSubstitution.instantiateTop]

theorem bounded_transport (kind : SchemaTemplate.Kind) (n input output : Code) {left right : Code}
    (hEq : Derives intrinsic_zfc_theory [] (left ≐ₘ right))
    (h : Derives intrinsic_zfc_theory [] (bounded kind left n input output)) :
    Derives intrinsic_zfc_theory [] (bounded kind right n input output) := by
  have h := FirstOrder.Derives.eq_subst
    (body := bounded kind (.bvar .here) (n.weakenBound SetSort.set)
      (input.weakenBound SetSort.set) (output.weakenBound SetSort.set)) hEq
    (by rw [bounded_instantiateTop]; exact h)
  rwa [bounded_instantiateTop] at h

theorem bounded_transport_negative (kind : SchemaTemplate.Kind) (n input output : Code) {left right : Code}
    (hEq : Derives intrinsic_zfc_theory [] (left ≐ₘ right))
    (h : Derives intrinsic_zfc_theory [] (¬ₘ bounded kind left n input output)) :
    Derives intrinsic_zfc_theory [] (¬ₘ bounded kind right n input output) := by
  have h := FirstOrder.Derives.eq_subst
    (body := ¬ₘ bounded kind (.bvar .here) (n.weakenBound SetSort.set)
      (input.weakenBound SetSort.set) (output.weakenBound SetSort.set)) hEq
    (by rw [Formula.instantiateTop_neg, bounded_instantiateTop]; exact h)
  rwa [Formula.instantiateTop_neg, bounded_instantiateTop] at h

theorem branch_positive (kind : SchemaTemplate.Kind) (n : Nat) (input : Tree) (output : Nat)
    (h : (SchemaClosure.run kind n input).map treeValue = some output) :
    Derives intrinsic_zfc_theory [] (branch kind (numₘ(n)) (numₘ(treeValue input)) (numₘ(output) : Code)) := by
  obtain ⟨closed, hRun, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨bodies, hBodies, rfl⟩ := inputs_of_run kind n input closed hRun
  exact bounded_transport kind _ _ _ (Metatheory.Derives.equality_symm (limit_evaluate _ _))
    (bounded_positive kind n input bodies hBodies)

theorem branch_negative (kind : SchemaTemplate.Kind) (n : Nat) (input : Tree) (output : Nat)
    (h : (SchemaClosure.run kind n input).map treeValue ≠ some output) :
    Derives intrinsic_zfc_theory [] (¬ₘ branch kind (numₘ(n)) (numₘ(treeValue input)) (numₘ(output) : Code)) :=
  bounded_transport_negative kind _ _ _ (Metatheory.Derives.equality_symm (limit_evaluate _ _))
    (bounded_negative kind (limitValue n output) n input output h)

theorem positive (kind : SchemaTemplate.Kind) (n : Nat) (input : Tree) (output : Nat)
    (h : (SchemaClosure.run kind n input).map treeValue = some output) :
    Derives intrinsic_zfc_theory [] (condition (numₘ(kind.tag)) (numₘ(n)) (numₘ(treeValue input)) (numₘ(output) : Code)) := by
  apply anyOf_intro (List.mem_map.mpr ⟨kind, by cases kind <;> simp [kinds] , rfl⟩)
  exact FirstOrder.Derives.conj_intro (Metatheory.Derives.equality_refl _) (branch_positive kind n input output h)

/-- 原始输入可为任意树，输出为任意自然数；七个对象见证均被消去。 -/
theorem negative (kind : SchemaTemplate.Kind) (n : Nat) (input : Tree) (output : Nat)
    (h : (SchemaClosure.run kind n input).map treeValue ≠ some output) :
    Derives intrinsic_zfc_theory [] (¬ₘ condition (numₘ(kind.tag)) (numₘ(n)) (numₘ(treeValue input)) (numₘ(output) : Code)) := by
  apply anyOf_negative
  intro φ hφ
  obtain ⟨candidate, _, rfl⟩ := List.mem_map.mp hφ
  apply FirstOrder.Derives.neg_intro
  have hBoth := FirstOrder.Derives.assumption (T := intrinsic_zfc_theory)
    (Γ := [(numₘ(kind.tag) ≐ₘ numₘ(candidate.tag)) ∧ₘ branch candidate (numₘ(n)) (numₘ(treeValue input)) (numₘ(output) : Code)])
    List.mem_cons_self
  by_cases hTag : kind.tag = candidate.tag
  · have hSame : candidate = kind := by cases candidate <;> cases kind <;> simp_all [SchemaTemplate.Kind.tag]
    subst candidate
    exact FirstOrder.Derives.neg_elim (FirstOrder.Derives.conj_elim_right hBoth)
      (FirstOrder.Derives.context_weaken_cons (branch_negative kind n input output h))
  · exact FirstOrder.Derives.neg_elim (FirstOrder.Derives.conj_elim_left hBoth)
      (FirstOrder.Derives.context_weaken_cons (intrinsic_zfc_certificate_core.numeral_ne hTag))

theorem unknown_tag_negative (tag : Nat) (n input output : Code)
    (h0 : tag ≠ 0) (h1 : tag ≠ 1) (h2 : tag ≠ 2) :
    Derives intrinsic_zfc_theory [] (¬ₘ condition (numₘ(tag)) n input output) := by
  apply anyOf_negative
  intro φ hφ
  obtain ⟨kind, _, rfl⟩ := List.mem_map.mp hφ
  apply FirstOrder.Derives.neg_intro
  have hBoth := FirstOrder.Derives.assumption (T := intrinsic_zfc_theory)
    (Γ := [(numₘ(tag) ≐ₘ numₘ(kind.tag)) ∧ₘ branch kind n input output]) List.mem_cons_self
  exact FirstOrder.Derives.neg_elim (FirstOrder.Derives.conj_elim_left hBoth)
    (FirstOrder.Derives.context_weaken_cons (intrinsic_zfc_certificate_core.numeral_ne
      (by cases kind; exact h0; exact h1; exact h2)))

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaJoin
end _merged_1_SchemaJoinDerives
