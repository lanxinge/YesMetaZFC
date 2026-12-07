import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaTable
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaClosure
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectCodeBounds
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectArithmeticTerm
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaRenameNumeric
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectFiniteJoin

section _merged_0_SchemaJoinData
/-! # 模式流水线的固定槽位和量词见证界 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaJoin
open Nonlogical.BasicSetTheory QuineEncoding NatPacket IntrinsicQuotation
open _root_.YesMetaZFC.Automation ObjectHorn ObjectCodeBounds ObjectArithmeticTerm
set_option autoImplicit false

noncomputable def site (kind : SchemaTemplate.Kind) (i : Fin 3) : SchemaRename.Site :=
  match kind with
  | .separation => .separation
  | .collection => if i.val = 0 then .collectionPremise else .collectionImage
  | .replacement => if i.val = 0 then .replacementFirst else if i.val = 1 then .replacementSecond else .replacementImage

noncomputable def rename (kind : SchemaTemplate.Kind) (n : Nat) (input : Tree) (i : Fin 3) : Option Tree :=
  SchemaRename.run ((site kind i).targetDepth n) ((site kind i).table n) input

noncomputable def assemble (kind : SchemaTemplate.Kind) (n : Nat) (input : Tree) : Option Tree := do
  let first ← rename kind n input 0
  let second ← rename kind n input 1
  let third ← rename kind n input 2
  pure (SchemaClosure.close n (SchemaTemplate.build kind (SchemaTemplate.three first second third)))

theorem assemble_eq (kind : SchemaTemplate.Kind) (n : Nat) (input : Tree) :
    assemble kind n input = SchemaClosure.run kind n input := by
  cases kind
  · cases h : SchemaRename.run (SchemaRename.Site.separation.targetDepth n) (SchemaRename.Site.separation.table n) input <;>
      simp [assemble, rename, site, SchemaClosure.run, SchemaTemplate.run, SchemaTemplate.renameInputs,
        h] <;> rfl
  · cases h0 : SchemaRename.run (SchemaRename.Site.collectionPremise.targetDepth n) (SchemaRename.Site.collectionPremise.table n) input <;>
      cases h1 : SchemaRename.run (SchemaRename.Site.collectionImage.targetDepth n) (SchemaRename.Site.collectionImage.table n) input <;>
      simp [assemble, rename, site, SchemaClosure.run, SchemaTemplate.run, SchemaTemplate.renameInputs,
        h0, h1] <;> rfl
  · cases h0 : SchemaRename.run (SchemaRename.Site.replacementFirst.targetDepth n) (SchemaRename.Site.replacementFirst.table n) input <;>
      cases h1 : SchemaRename.run (SchemaRename.Site.replacementSecond.targetDepth n) (SchemaRename.Site.replacementSecond.table n) input <;>
      cases h2 : SchemaRename.run (SchemaRename.Site.replacementImage.targetDepth n) (SchemaRename.Site.replacementImage.table n) input <;>
      simp [assemble, rename, site, SchemaClosure.run, SchemaTemplate.run, SchemaTemplate.renameInputs, h0, h1, h2]

/-- 所有槽位确实来自同一正文的指定重命名位置。 -/
noncomputable def CorrectInputs (kind : SchemaTemplate.Kind) (n : Nat) (input : Tree) (bodies : Fin 3 → Tree) : Prop :=
  ∀ i, rename kind n input i = some (bodies i)

theorem run_of_inputs (kind : SchemaTemplate.Kind) (n : Nat) (input : Tree) (bodies : Fin 3 → Tree)
    (h : CorrectInputs kind n input bodies) :
    SchemaClosure.run kind n input = some (SchemaClosure.close n (SchemaTemplate.build kind bodies)) := by
  rw [← assemble_eq, assemble, h 0]
  dsimp only [Bind.bind, Option.bind]
  rw [h 1]
  dsimp only [Bind.bind, Option.bind]
  rw [h 2]
  have hBodies : SchemaTemplate.three (bodies 0) (bodies 1) (bodies 2) = bodies := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> rfl
  simp only [hBodies, Pure.pure]

theorem inputs_of_run (kind : SchemaTemplate.Kind) (n : Nat) (input output : Tree)
    (h : SchemaClosure.run kind n input = some output) :
    ∃ bodies, CorrectInputs kind n input bodies ∧ SchemaClosure.close n (SchemaTemplate.build kind bodies) = output := by
  rw [← assemble_eq] at h
  unfold assemble at h
  obtain_dep ⟨first, hFirst, h⟩ := Option.bind_eq_some_iff.mp h
  obtain_dep ⟨second, hSecond, h⟩ := Option.bind_eq_some_iff.mp h
  obtain_dep ⟨third, hThird, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨SchemaTemplate.three first second third, ?_, Option.some.inj h⟩
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact hFirst
  · exact hSecond
  · exact hThird

theorem table_bound (which : SchemaRename.Site) (n : Nat) :
    listValue (which.table n) ≤ tableBoundValue n := by
  have h := list_bound (n + 8) (by omega) (which.table n) (by
    intro value hValue
    have hv := (List.all_eq_true.mp (which.table_valid n)) value hValue
    have hv : value < which.targetDepth n := of_decide_eq_true hv
    cases which <;> simp only [SchemaRename.Site.targetDepth] at hv <;> omega)
  apply Nat.le_trans h
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.pow_le_pow_right (by decide)
  rw [SchemaRename.Site.table_length]
  cases which <;> simp [SchemaRename.Site.sourceDepth]

theorem core_le_close (count core : Nat) : core ≤ ObjectUnaryIteration.value 9 count core := by
  induction count with
  | zero => exact Nat.le_refl _
  | succ count ih => exact Nat.le_trans ih (node_field_le 9 _ _ List.mem_cons_self)

theorem body_le_core (kind : SchemaTemplate.Kind) (n : Nat) (input : Tree) (bodies : Fin 3 → Tree)
    (h : CorrectInputs kind n input bodies) (i : Fin 3) :
    treeValue (bodies i) ≤ treeValue (SchemaTemplate.build kind bodies) := by
  rw [SchemaTemplate.build, ObjectTreeTemplate.Template.value_plug]
  have hSame : ∀ a b, site kind a = site kind b → bodies a = bodies b := by
    intro a b hSite
    have he : rename kind n input a = rename kind n input b := by simp only [rename, hSite]
    rw [h a, h b] at he
    exact Option.some.inj he
  cases kind
  · have he := hSame i 0 rfl
    rw [he]
    exact SchemaTemplate.separation.expr.variable_le (fun j => treeValue (bodies j)) (index := 0) (by decide)
  · by_cases hi : i.val = 0
    · have hi : i = 0 := Fin.ext hi
      subst i
      exact SchemaTemplate.collection.expr.variable_le (fun j => treeValue (bodies j)) (index := 0) (by decide)
    · have he := hSame i 1 (by simp [site, hi])
      rw [he]
      exact SchemaTemplate.collection.expr.variable_le (fun j => treeValue (bodies j)) (index := 1) (by decide)
  · apply SchemaTemplate.replacement.expr.variable_le (fun j => treeValue (bodies j)) (index := i)
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> decide

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaJoin
end _merged_0_SchemaJoinData

section _merged_1_SchemaJoinGraph
/-!
# 七个中间数码的真正对象层存在连接

槽位依次是三张重命名表、三个重命名正文及模式核心。所有中间码都在对象公式中
被量化；界只由公开的参数数目和候选结论给出，公式大小不随输入改变。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaJoin
open Nonlogical.BasicSetTheory QuineEncoding NatPacket IntrinsicQuotation
open _root_.YesMetaZFC.Automation ObjectHorn ObjectArithmeticTerm
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def tableSlot (i : Fin 3) : Fin 7 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
noncomputable def bodySlot (i : Fin 3) : Fin 7 := ⟨i.val + 3, Nat.lt_trans (Nat.add_lt_add_right i.isLt 3) (by decide)⟩

noncomputable def target {bound free : SetContext} (which : SchemaRename.Site) (n : SetTerm bound free) : SetTerm bound free :=
  shift (SchemaTable.entry which).start n

@[simp] theorem target_numeral {bound free : SetContext} (which : SchemaRename.Site) (n : Nat) :
    target which (numₘ(n) : SetTerm bound free) = numₘ(which.targetDepth n) := by
  cases which <;> simp [target, SchemaTable.entry, SchemaRename.Site.targetDepth]

noncomputable def checks {bound free : SetContext} (kind : SchemaTemplate.Kind) (env : Fin 7 → SetTerm bound free)
    (n input output : SetTerm bound free) : List (SetFormula bound free) :=
  List.ofFn (fun i : Fin 3 => SchemaTable.condition (numₘ((SchemaTable.entry (site kind i)).tag)) n (env (tableSlot i))) ++
  List.ofFn (fun i : Fin 3 => SchemaObjectGraph.Rename.condition (target (site kind i) n)
    (env (tableSlot i)) input (env (bodySlot i))) ++
  [SchemaTemplate.condition (numₘ(kind.tag)) (fun i => env (bodySlot i)) (env 6),
    SchemaClosure.condition n (env 6) output]

noncomputable def matrix {bound free : SetContext} (kind : SchemaTemplate.Kind) (env : Fin 7 → SetTerm bound free)
    (n input output : SetTerm bound free) : SetFormula bound free := allOf (checks kind env n input output)

theorem matrix_delta0 {bound free : SetContext} (kind : SchemaTemplate.Kind) (env : Fin 7 → SetTerm bound free)
    (n input output : SetTerm bound free) : Formula.IsDelta0 set_levy_bound (matrix kind env n input output) := by
  apply allOf_delta0
  intro φ hφ
  simp only [checks, List.mem_append, List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with (⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl)
  · exact SchemaTable.condition_delta0 _ _ _
  · exact SchemaObjectGraph.Rename.condition_delta0 _ _ _ _
  · exact SchemaTemplate.condition_delta0 _ _ _
  · exact SchemaClosure.condition_delta0 _ _ _

@[simp] theorem matrix_substituteMapped {sb sf tb tf : SetContext} (kind : SchemaTemplate.Kind)
    (env : Fin 7 → SetTerm sb sf) (n input output : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (matrix kind env n input output).substituteMapped bs fs =
      matrix kind (fun i => (env i).substituteMapped bs fs)
        (n.substituteMapped bs fs) (input.substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp [matrix, checks, SchemaObjectGraph.Rename.condition, SchemaClosure.condition,
    ObjectUnaryIteration.condition, target]

/-- 内部的有限界槽位随公开项实例化；不会出现在最终四元公式的接口中。 -/
noncomputable def boundedTemplate (kind : SchemaTemplate.Kind) : FormulaTemplate (project_bound_context 4) where
  body := quantify 7 (.fvar .here)
    (matrix kind (fun i => .bvar (project_bound_variable i))
      (.fvar (.there .here)) (.fvar (.there (.there .here))) (.fvar (.there (.there (.there .here)))))

noncomputable def arguments {bound free : SetContext} (limit n input output : SetTerm bound free) :
    VariableSubstitution signature (project_bound_context 4) bound free :=
  VariableSubstitution.cons limit (VariableSubstitution.cons n
    (VariableSubstitution.cons input (VariableSubstitution.cons output VariableSubstitution.empty)))

noncomputable def bounded {bound free : SetContext} (kind : SchemaTemplate.Kind) (limit n input output : SetTerm bound free) :
    SetFormula bound free := (boundedTemplate kind).instantiate (arguments limit n input output)

theorem bounded_delta0 {bound free : SetContext} (kind : SchemaTemplate.Kind) (limit n input output : SetTerm bound free) :
    Formula.IsDelta0 set_levy_bound (bounded kind limit n input output) :=
  FormulaTemplate.instantiate_delta0 _ (quantify_delta0 _ _ _ (matrix_delta0 _ _ _ _ _)) _

@[simp] theorem bounded_substituteMapped {sb sf tb tf : SetContext} (kind : SchemaTemplate.Kind)
    (limit n input output : SetTerm sb sf) (bs : VariableSubstitution signature sb tb tf)
    (fs : VariableSubstitution signature sf tb tf) :
    (bounded kind limit n input output).substituteMapped bs fs =
      bounded kind (limit.substituteMapped bs fs) (n.substituteMapped bs fs)
        (input.substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp only [bounded, FormulaTemplate.instantiate_substituteMapped]
  apply Formula.substituteMapped_congr (hBound := fun _ => rfl)
  intro sort v
  cases v with
  | here => rfl
  | there v => cases v with
    | here => rfl
    | there v => cases v with
      | here => rfl
      | there v => cases v with
        | here => rfl
        | there v => cases v

noncomputable def limitTerm {bound free : SetContext} (n output : SetTerm bound free) : SetTerm bound free :=
  Sₘ(godel_pairₘ(tableBound n, output))

noncomputable def limitValue (n output : Nat) : Nat := ProofCode.godel_pair_value (tableBoundValue n) output + 1

noncomputable def branch {bound free : SetContext} (kind : SchemaTemplate.Kind) (n input output : SetTerm bound free) : SetFormula bound free :=
  bounded kind (limitTerm n output) n input output

noncomputable def kinds : List SchemaTemplate.Kind := [.separation, .collection, .replacement]

noncomputable def condition {bound free : SetContext} (tag n input output : SetTerm bound free) : SetFormula bound free :=
  anyOf (kinds.map (fun kind => (tag ≐ₘ numₘ(kind.tag)) ∧ₘ branch kind n input output))

@[simp] theorem condition_substituteMapped {sb sf tb tf : SetContext} (tag n input output : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (condition tag n input output).substituteMapped bs fs =
      condition (tag.substituteMapped bs fs) (n.substituteMapped bs fs)
        (input.substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp [condition, branch, limitTerm, tableBound, Formula.substituteMapped,
    Term.substituteMapped, Arguments.substituteMapped, Function.comp_def]

noncomputable def template : FormulaTemplate.Quaternary where
  body := condition (.fvar .here) (.fvar (.there .here))
    (.fvar (.there (.there .here))) (.fvar (.there (.there (.there .here))))

@[simp] theorem template_apply {bound free : SetContext} (tag n input output : SetTerm bound free) :
    template tag n input output = condition tag n input output := by
  simp [template, FormulaTemplate.apply_four, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

theorem condition_delta0 {bound free : SetContext} (tag n input output : SetTerm bound free) :
    Formula.IsDelta0 set_levy_bound (condition tag n input output) := by
  apply anyOf_delta0
  intro φ hφ
  obtain ⟨kind, _, rfl⟩ := List.mem_map.mp hφ
  exact .conj (.equal _ _) (bounded_delta0 _ _ _ _ _)

theorem template_delta0 : Formula.IsDelta0 set_levy_bound template.body := condition_delta0 _ _ _ _

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaJoin
end _merged_1_SchemaJoinGraph
