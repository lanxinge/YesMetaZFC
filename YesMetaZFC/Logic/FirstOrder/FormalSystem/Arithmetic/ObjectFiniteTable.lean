import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectFiniteJoin
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.FixedAxiomTable

/-! # 自然数到当前树码的有限表表示

输出常量保留为紧凑树项。正负推导只依赖有限算术核；表可以有重复键，
否定接口明确要求排除所有匹配行，不偷偷把关系表解释为首项查找。
-/
namespace YesMetaZFC.Automation.ObjectFiniteTable
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding NatPacket IntrinsicQuotation
open ObjectHorn
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable abbrev Entry := Nat × Tree

noncomputable def branch {bound free : SetContext} (entry : Entry)
    (input output : SetTerm bound free) : SetFormula bound free :=
  (input ≐ₘ numₘ(entry.1)) ∧ₘ (FixedAxiomTable.row_term (IntrinsicQuotation.tree entry.2) ≐ₘ output)

noncomputable def condition {bound free : SetContext} (entries : List Entry)
    (input output : SetTerm bound free) : SetFormula bound free :=
  anyOf (entries.map (fun entry => branch entry input output))

@[simp] theoremₛ condition_substituteMapped (entries : List Entry)
    {sb sf tb tf : SetContext} (input output : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (condition entries input output).substituteMapped bs fs =
      condition entries (input.substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp only [condition, anyOf_substituteMapped, List.map_map, Function.comp_def,
    branch, Formula.substituteMapped, finite_numeral_term_substituteMapped,
    FixedAxiomTable.row_term, Term.embedClosed_substituteMapped]

noncomputable def template (entries : List Entry) : FormulaTemplate.Binary where
  body := condition entries (.fvar .here) (.fvar (.there .here))

@[simp] theoremₛ template_apply (entries) {bound free}
    (input output : SetTerm bound free) : template entries input output = condition entries input output := by
  balance [condition_substituteMapped]

theoremₛ condition_delta0 (entries) {bound free}
    (input output) : Formula.IsDelta0 set_levy_bound (condition entries input output) := by
  induction entries with
  | nil => exact .falsum
  | cons entry _ ih => exact .disj (.conj (.equal _ _) (.equal _ _)) ih

theoremₛ template_delta0 (entries) :
    Formula.IsDelta0 set_levy_bound (template entries).body := condition_delta0 entries _ _

theoremₛ positive_at_tree {T : SetTheory} (entries) (entry : Entry)
    (hEntry : entry ∈ entries) :
    Derives T [] (condition entries (numₘ(entry.1)) (IntrinsicQuotation.tree entry.2)) := by
  apply anyOf_intro (List.mem_map.mpr ⟨entry, hEntry, rfl⟩)
  unfold branch
  rw [FixedAxiomTable.row_term_empty]
  exact .conj_intro (.eq_refl _) (.eq_refl _)

theoremₛ positive {T} (C : CertificateCore T) (entries entry hEntry) :
    Derives T [] (condition entries (numₘ(entry.1)) (numₘ(treeValue entry.2) : Code)) := by
  apply anyOf_intro (List.mem_map.mpr ⟨entry, hEntry, rfl⟩)
  unfold branch
  rw [FixedAxiomTable.row_term_empty]
  exact .conj_intro (.eq_refl _) (tree_evaluate C _)

/-- 键可重复。只对键相等的每一行要求输出不等，其余行由数码不等排除。 -/
theorem reject_output {T : SetTheory} (N : NumeralArithmetic T) (entries : List Entry)
    (input : Nat) (output : Code)
    (h : ∀ e ∈ entries, input = e.1 → Derives T [] (¬ₘ (IntrinsicQuotation.tree e.2 ≐ₘ output))) :
    Derives T [] (¬ₘ condition entries (numₘ(input)) output) := by
  apply anyOf_negative
  rw [List.forall_mem_map]
  intro e he
  rw [branch, FixedAxiomTable.row_term_empty]
  by_cases hk : input = e.1
  · deriveₘ only [h e he hk]
  · deriveₘ only [(show Derives T ([] : Context signature []) _ from N.numeral_ne hk)]

/-- 候选输出是任意自然数，无须预先证明它表示树。 -/
theoremₛ negative .. (C entries) (input output : Nat)
    (h : ∀ entry, entry ∈ entries → input = entry.1 → treeValue entry.2 ≠ output) :
    Derives T [] (¬ₘ condition entries (numₘ(input)) (numₘ(output) : Code)) := by
  apply reject_output C.toNumeralArithmetic
  intro e he hk
  have hn : Derives T [] (¬ₘ ((numₘ(treeValue e.2) : Code) ≐ₘ numₘ(output))) := C.numeral_ne (h e he hk)
  change Derives T [] _
  deriveₘ only [tree_evaluate C e.2, hn]

end YesMetaZFC.Automation.ObjectFiniteTable
