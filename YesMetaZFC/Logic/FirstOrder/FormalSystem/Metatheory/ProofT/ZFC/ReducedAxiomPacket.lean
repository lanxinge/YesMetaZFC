import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.ReducedAxioms

/-! # 完整等价公理基的实际证书包与对象公式连接

ZFC 原分支使用标签 0–9；有限支撑基使用标签 10 和一个自然数索引。
新格式有明确边界，不与原完整 union 路径混用。往返及规范性覆盖全部证书和失败输入。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.ReducedAxiomPacket
open Nonlogical.BasicSetTheory NatPacket ReducedAxioms
open _root_.YesMetaZFC.Automation
set_option autoImplicit false
attribute [local irreducible] ReducedAxioms.basis

noncomputable abbrev Certificate := ZFCAxiomCertificate ⊕ Fin basis.axioms.length

noncomputable def encodeTree : Certificate → Tree
  | .inl certificate => zfc_base_axiom_encode certificate
  | .inr index => .node 10 [leaf index.val]

noncomputable def decodeTree : Tree → Option Certificate
  | .node 10 [.node index []] =>
    if h : index < basis.axioms.length then some (.inr ⟨index, h⟩) else none
  | input => (zfc_base_axiom_decode input).map Sum.inl

theoremₛ tree_roundtrip (certificate : Certificate) : decodeTree (encodeTree certificate) = some certificate := by
  cases certificate with
  | inl c =>
    refine Eq.trans ?_ (congrArg (Option.map Sum.inl) (zfc_base_axiom_roundtrip c))
    cases c <;> rfl
  | inr i =>
    simp only [encodeTree, leaf, decodeTree.eq_def]
    delta Certificate
    generalize basis.axioms.length = n at i ⊢
    exact dite_eq_left i.isLt

theoremₛ tree_canonical {input} {certificate}
    (h : decodeTree input = some certificate) : encodeTree certificate = input := by
  unfold decodeTree at h
  split at h
  · split at h
    · cases h
      rfl
    · cases h
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    exact zfc_base_axiom_encode_of_decode hc

noncomputable def encode (certificate : Certificate) : Nat := NatPacket.encode (encodeTree certificate)
noncomputable def decode (packet : Nat) : Option Certificate := (NatPacket.decode packet).bind decodeTree

theoremₛ decode_encode (certificate) : decode (encode certificate) = some certificate := by
  simp only [decode, encode, NatPacket.decode_encode, Option.bind_some, tree_roundtrip]

theoremₛ decode_eq_some_iff (packet : Nat) (certificate) :
    decode packet = some certificate ↔ encode certificate = packet := by
  constructor
  · intro h
    obtain ⟨_, hp, hc⟩ := Option.bind_eq_some_iff.mp h
    exact (congrArg NatPacket.encode (tree_canonical hc)).trans (NatPacket.encode_of_decode hp)
  · exact fun e => e ▸ decode_encode certificate

/-- 实际解码后使用原有精确语法比较，不以对象公式的真假定义检查器。 -/
noncomputable def checked (packet : Nat) (φ : SetSentence) : Bool :=
  match decode packet with
  | none => false
  | some certificate => axiomPresentation.check certificate φ

theoremₛ checked_eq_true_iff (packet) (φ : SetSentence) :
    checked packet φ = true ↔ ∃ certificate,
      encode certificate = packet ∧ axiomPresentation.sentence certificate = φ := by
  simp only [← decode_eq_some_iff, checked]
  cases decode packet <;> simp
  exact axiomPresentation.check_eq_true_iff _ _

/-- 独立包检查器与公理对象表示的有限表、模式分支逐项一致。 -/
theoremₛ checked_agrees (packet φ) :
    checked packet φ = ReducedAxioms.presentation.checked packet φ := by
  have table (xs : List SetSentence) :
      ObjectFiniteAxioms.checked xs key packet φ = true ↔
        ∃ i : Fin xs.length, key i.val = packet ∧
          (AxiomPresentation.union intrinsic_zfc_base_axiom_presentation
            (ObjectFiniteAxioms.certificates xs)).sentence (.inr i) = φ := by
    rw [ObjectFiniteAxioms.checked_eq_true_iff]
    exact exists_congr fun _ => and_congr eq_comm Iff.rfl
  apply Bool.eq_iff_iff.mpr
  change checked packet φ = true ↔
    (BaseAxiomPacket.checked packet φ || ObjectFiniteAxioms.checked basis.axioms key packet φ) = true
  rw [checked_eq_true_iff, Sum.exists, Bool.or_eq_true_iff, BaseAxiomPacket.checked_eq_true_iff, table]
  simp only [BaseAxiomPacket.decode_eq_some_iff]
  exact Iff.rfl

/-- 使用实际包解码器的完整公理基表示；目标理论仍明确保留为等价公理基。 -/
noncomputable def presentation : Delta1AxiomPresentation intrinsic_zfc_theory ReducedAxioms.theory where
  condition := ReducedAxioms.presentation.condition
  delta0 := ReducedAxioms.presentation.delta0
  checked := checked
  checked_sound h := ReducedAxioms.presentation.checked_sound (by rwa [← checked_agrees])
  checked_complete h := by
    obtain_dep ⟨packet, hPacket⟩ := ReducedAxioms.presentation.checked_complete h
    exact ⟨packet, by rwa [checked_agrees]⟩
  condition_positive h := ReducedAxioms.presentation.condition_positive (by rwa [← checked_agrees])
  condition_negative h := ReducedAxioms.presentation.condition_negative (by rwa [← checked_agrees])

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.ReducedAxiomPacket
