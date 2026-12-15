import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectFiniteTable
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.AxiomPresentation
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.Delta1AxiomPresentation

/-! # 任意有限闭公理表的具体对象表示

公理表及其证书编号固定，待检查闭句和自然数证书任意。比较保留当前内核 quotation，
接受与拒绝均编译为普通 Hilbert 推导；编号允许重复，检查遍历所有匹配行。
-/
namespace YesMetaZFC.Automation.ObjectFiniteAxioms
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding IntrinsicQuotation ObjectHorn
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def axioms (sentences : List SetSentence) : SetTheory := fun φ => φ ∈ sentences

noncomputable def certificates (sentences : List SetSentence) : AxiomPresentation (axioms sentences) where
  Certificate := Fin sentences.length
  sentence i := sentences[i]
  sound i := List.getElem_mem i.isLt
  complete := by
    intro φ h
    obtain_dep ⟨i, hi, hφ⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨i, hi⟩, hφ⟩

noncomputable def entries (sentences : List SetSentence) (key : Nat → Nat) : List ObjectFiniteTable.Entry :=
  (List.finRange sentences.length).map (fun i => (key i.val, SyntaxEncode.formula sentences[i]))

noncomputable def checked (sentences : List SetSentence) (key : Nat → Nat) (packet : Nat) (φ : SetSentence) : Bool :=
  (List.finRange sentences.length).any (fun i =>
    decide (packet = key i.val) && (AxiomPresentation.singleton sentences[i]).check () φ)

theoremₛ checked_eq_true_iff (sentences : List SetSentence) (key : Nat → Nat) (packet : Nat) (φ : SetSentence) :
    checked sentences key packet φ = true ↔
      ∃ i : Fin sentences.length, packet = key i.val ∧ sentences[i] = φ := by
  simp [checked, List.any_eq_true, AxiomPresentation.check_eq_true_iff, AxiomPresentation.singleton]

theoremₛ checked_sound {sentences} {key} {packet} {φ}
    (h : checked sentences key packet φ = true) : axioms sentences φ := by
  obtain ⟨i, _, rfl⟩ := (checked_eq_true_iff sentences key packet φ).mp h
  exact List.getElem_mem i.isLt

theoremₛ checked_complete (sentences key) {φ : SetSentence}
    (h : axioms sentences φ) : ∃ packet, checked sentences key packet φ = true := by
  obtain_dep ⟨i, hi, hφ⟩ := List.mem_iff_getElem.mp h
  exact ⟨key i, (checked_eq_true_iff sentences key (key i) φ).mpr ⟨⟨i, hi⟩, rfl, hφ⟩⟩

theoremₛ positive {T : SetTheory} (sentences key)
    {packet : Nat} {φ : SetSentence} (h : checked sentences key packet φ = true) :
    Derives T [] (ObjectFiniteTable.condition (entries sentences key) (numₘ(packet)) (IntrinsicQuotation.quote φ)) := by
  obtain ⟨i, rfl, rfl⟩ := (checked_eq_true_iff sentences key packet φ).mp h
  exact ObjectFiniteTable.positive_at_tree _ _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

theoremₛ negative {T} (C : CertificateCore T) (sentences key)
    {packet} {φ} (h : checked sentences key packet φ = false) :
    Derives T [] (¬ₘ ObjectFiniteTable.condition (entries sentences key) (numₘ(packet)) (IntrinsicQuotation.quote φ)) := by
  apply ObjectFiniteTable.reject_output C.toNumeralArithmetic
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  intro hk
  apply IntrinsicQuotation.quote_ne C
  intro hφ
  exact Bool.false_ne_true <| h.symm.trans
    ((checked_eq_true_iff sentences key packet φ).mpr ⟨i, hk, hφ⟩)

/-- 有限公理成员关系的全部表示字段，不要求额外表示假设。 -/
noncomputable def presentation {T : SetTheory} (C : CertificateCore T) (sentences : List SetSentence) (key : Nat → Nat) :
    Delta1AxiomPresentation T (axioms sentences) where
  condition := ObjectFiniteTable.template (entries sentences key)
  delta0 packet output := by
    rw [ObjectFiniteTable.template_apply]
    balance [ObjectFiniteTable.condition_delta0]
  checked := checked sentences key
  checked_sound := checked_sound
  checked_complete := checked_complete sentences key
  condition_positive h := by
    rw [ObjectFiniteTable.template_apply]
    balance [positive]
  condition_negative h := by
    rw [ObjectFiniteTable.template_apply]
    balance [negative]

end YesMetaZFC.Automation.ObjectFiniteAxioms
