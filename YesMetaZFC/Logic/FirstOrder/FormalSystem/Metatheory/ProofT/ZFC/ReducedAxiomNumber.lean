import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.ReducedAxiomPacket
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectBinaryTest

/-! # 完整等价公理基的任意数值输出表示

输出无需预先给出闭句类型。实际证书解码器决定唯一结论，固定表与模式图
共同证明同一数值关系的正负实例，供证明节点读取数码头部。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.ReducedAxiomNumber
open Nonlogical.BasicSetTheory NatPacket IntrinsicQuotation QuineEncoding ReducedAxioms
open _root_.YesMetaZFC.Automation ObjectHorn
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false
attribute [local irreducible] ReducedAxioms.basis

noncomputable def value (certificate : ReducedAxiomPacket.Certificate) : Nat :=
  treeValue (SyntaxEncode.formula (axiomPresentation.sentence certificate))
noncomputable def run (packet : Nat) : Option Nat := (ReducedAxiomPacket.decode packet).map value

noncomputable def checked (packet output : Nat) : Bool := decide (run packet = some output)

theoremₛ checked_iff (packet output : Nat) : checked packet output = true ↔
    ∃ certificate, ReducedAxiomPacket.encode certificate = packet ∧ value certificate = output := by
  rw [checked, decide_eq_true_eq]
  simp only [run, Option.map_eq_some_iff, ReducedAxiomPacket.decode_eq_some_iff]

noncomputable def entries : List ObjectFiniteTable.Entry := ObjectFiniteAxioms.entries basis.axioms key

noncomputable def condition {bound free : SetContext} (packet output : SetTerm bound free) : SetFormula bound free :=
  BaseAxiomPacket.condition packet output ∨ₘ ObjectFiniteTable.condition entries packet output

@[simp] theoremₛ condition_substituteMapped {sb sf tb tf : SetContext} (packet output : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (condition packet output).substituteMapped bs fs =
      condition (packet.substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp [condition, Formula.substituteMapped]

noncomputable def template : FormulaTemplate.Binary where
  body := condition (.fvar .here) (.fvar (.there .here))

@[simp] theoremₛ template_apply {bound free} (packet output : SetTerm bound free) :
    template packet output = condition packet output := by
  simp [template, FormulaTemplate.apply_two, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

/-- 有限表恰好给出公理并右支的各个数值。先对任意句子表证明，保留具体基的抽象边界。 -/
private theoremₛ entry_iff_l (xs : List SetSentence) (e : ObjectFiniteTable.Entry) :
    e ∈ ObjectFiniteAxioms.entries xs key ↔ ∃ i ∈ List.finRange xs.length,
      (key i.val, SyntaxEncode.formula ((AxiomPresentation.union
        intrinsic_zfc_base_axiom_presentation (ObjectFiniteAxioms.certificates xs)).sentence (.inr i))) = e :=
  List.mem_map

theoremₛ positive (packet output) (h : checked packet output = true) :
    Derives intrinsic_zfc_theory [] (condition (numₘ(packet)) (numₘ(output) : Code)) := by
  obtain ⟨c, rfl, rfl⟩ := (checked_iff packet output).mp h
  cases c with
  | inl c =>
    apply FirstOrder.Derives.disj_intro_left
    exact BaseAxiomPacket.positive_number _ _ (by
      unfold ReducedAxiomPacket.encode ReducedAxiomPacket.encodeTree
      rw [BaseAxiomPacket.run_encode]
      rfl)
  | inr i =>
    apply FirstOrder.Derives.disj_intro_right
    exact ObjectFiniteTable.positive intrinsic_zfc_certificate_core entries
      (key i.val, SyntaxEncode.formula (axiomPresentation.sentence (.inr i)))
      ((entry_iff_l basis.axioms _).mpr ⟨i, List.mem_finRange i, rfl⟩)

theoremₛ negative (packet output) (h : checked packet output = false) :
    Derives intrinsic_zfc_theory [] (¬ₘ condition (numₘ(packet)) (numₘ(output) : Code)) := by
  have no := mt (checked_iff packet output).mpr (Bool.eq_false_iff.mp h)
  apply IntrinsicSchema.disj_neg
  · apply BaseAxiomPacket.negative
    intro hb
    obtain_dep ⟨t, ht, hv⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨c, hc, rfl⟩ := (BaseAxiomPacket.run_eq_some_iff packet t).mp ht
    exact no ⟨.inl c, hc, hv⟩
  · apply ObjectFiniteTable.negative intrinsic_zfc_certificate_core
    intro e he hp hv
    obtain ⟨i, _, rfl⟩ := (entry_iff_l basis.axioms _).mp he
    exact no ⟨.inr i, hp.symm, hv⟩

noncomputable def binaryTest : ObjectBinaryTest.Test intrinsic_zfc_theory where
  condition := template
  delta0 := .disj (BaseAxiomPacket.condition_delta0 _ _) (ObjectFiniteTable.condition_delta0 _ _ _)
  checked := checked
  positive packet output h := by rw [template_apply]; exact positive packet output h
  negative packet output h := by rw [template_apply]; exact negative packet output h

noncomputable def localTest : ObjectCheckedTrace.LocalTest intrinsic_zfc_theory :=
  ObjectBinaryTest.localTest intrinsic_zfc_certificate_core intrinsic_zfc_arithmetic_support.contains_successor binaryTest

@[simp] theoremₛ localTest_checked_pair (packet output) :
    localTest.checked (nodeValue 0 [packet, output]) = checked packet output := by
  balance [ObjectBinaryTest.checked_pair]

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.ReducedAxiomNumber
