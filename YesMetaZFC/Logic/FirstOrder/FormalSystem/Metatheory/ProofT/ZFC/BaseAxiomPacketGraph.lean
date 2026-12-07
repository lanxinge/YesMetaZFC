import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaBody
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaEnvelope
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.NatPacketCanonical
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaPacketSpec
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectFiniteTable

section _merged_0_AxiomCanonical
/-! # 基础公理证书的规范性

成功解码后的重新编码逐节点恢复输入，包括任意参数数目的两个模式。
因此实际自然数包的成功可以直接转成规范证书的正向对象推导。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open Nonlogical.BasicSetTheory NatPacket
open _root_.YesMetaZFC.SetTheory.Definitional
set_option autoImplicit false

namespace ProjectDecode
theorem unarySchema_encode_of_decode {n : Nat} {input : Tree} {schema : Project.UnarySchema n}
    (h : unarySchema n input = some schema) : ProjectEncode.formula schema.code.erase = input := by
  obtain_dep ⟨body, hBody, hResult⟩ := Option.bind_eq_some_iff.mp h
  have hClosed := (SchemaBody.decode_spec _ _ _ hBody).1
  simp only [dite_eq_left hClosed, Option.some.injEq] at hResult
  cases hResult
  simpa only [ClosedFormula.erase_of_open] using (SchemaBody.decode_spec _ _ _ hBody).2

theorem binarySchema_encode_of_decode {n : Nat} {input : Tree} {schema : Project.BinarySchema n}
    (h : binarySchema n input = some schema) : ProjectEncode.formula schema.code.erase = input := by
  obtain_dep ⟨body, hBody, hResult⟩ := Option.bind_eq_some_iff.mp h
  have hClosed := (SchemaBody.decode_spec _ _ _ hBody).1
  simp only [dite_eq_left hClosed, Option.some.injEq] at hResult
  cases hResult
  simpa only [ClosedFormula.erase_of_open] using (SchemaBody.decode_spec _ _ _ hBody).2
end ProjectDecode

theorem zfc_base_axiom_encode_of_decode {input : Tree} {certificate : ZFCAxiomCertificate}
    (h : zfc_base_axiom_decode input = some certificate) : zfc_base_axiom_encode certificate = input := by
  fun_cases zfc_base_axiom_decode input
  case case1 | case2 | case3 | case4 | case5 | case6 | case7 | case8 => cases h; rfl
  case case9 countTree body =>
    obtain_dep ⟨count, hCount, hRest⟩ := Option.bind_eq_some_iff.mp h
    obtain_dep ⟨schema, hSchema, hResult⟩ := Option.bind_eq_some_iff.mp hRest
    cases hResult
    have hBody := ProjectDecode.unarySchema_encode_of_decode hSchema
    cases countTree with
    | node tag fields =>
      cases fields with
      | nil => cases hCount; simp [zfc_base_axiom_encode, hBody, leaf]
      | cons _ _ => cases hCount
  case case10 countTree body =>
    obtain_dep ⟨count, hCount, hRest⟩ := Option.bind_eq_some_iff.mp h
    obtain_dep ⟨schema, hSchema, hResult⟩ := Option.bind_eq_some_iff.mp hRest
    cases hResult
    have hBody := ProjectDecode.binarySchema_encode_of_decode hSchema
    cases countTree with
    | node tag fields =>
      cases fields with
      | nil => cases hCount; simp [zfc_base_axiom_encode, hBody, leaf]
      | cons _ _ => cases hCount
  case case11 =>
    unfold zfc_base_axiom_decode at h
    split at h <;> simp_all

theorem zfc_base_axiom_decode_eq_some_iff (input : Tree) (certificate : ZFCAxiomCertificate) :
    zfc_base_axiom_decode input = some certificate ↔ zfc_base_axiom_encode certificate = input :=
  ⟨zfc_base_axiom_encode_of_decode, fun h => h ▸ zfc_base_axiom_roundtrip certificate⟩

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
end _merged_0_AxiomCanonical

section _merged_1_BaseAxiomPacketData
/-! # 完整 ZFC 基础公理包的独立规格

规格直接调用原证书解码器，输出当前类型安全内核 AST；固定表和两类模式
只在对象图层分支。本层不包含外层支撑公理和，也不改变原有标签约定。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.BaseAxiomPacket
open Nonlogical.BasicSetTheory QuineEncoding NatPacket IntrinsicQuotation
open _root_.YesMetaZFC.Automation
set_option autoImplicit false

noncomputable def conclusion (certificate : ZFCAxiomCertificate) : Tree :=
  SyntaxEncode.formula (project_sentence certificate.sentence)

noncomputable def decode (packet : Nat) : Option ZFCAxiomCertificate :=
  (NatPacket.decode packet).bind zfc_base_axiom_decode

noncomputable def run (packet : Nat) : Option Tree := (decode packet).map conclusion

noncomputable def fixedCertificates : List ZFCAxiomCertificate :=
  [.extensionality, .emptySet, .pairing, .union, .powerSet, .infinity, .foundation, .choice]

noncomputable def fixedEntry (certificate : ZFCAxiomCertificate) : ObjectFiniteTable.Entry :=
  (NatPacket.encode (zfc_base_axiom_encode certificate), conclusion certificate)

noncomputable def fixedEntries : List ObjectFiniteTable.Entry := fixedCertificates.map fixedEntry

@[simp] theorem decode_encode (certificate : ZFCAxiomCertificate) :
    decode (NatPacket.encode (zfc_base_axiom_encode certificate)) = some certificate := by
  simp [decode]

@[simp] theorem run_encode (certificate : ZFCAxiomCertificate) :
    run (NatPacket.encode (zfc_base_axiom_encode certificate)) = some (conclusion certificate) := by
  simp [run]

/-- 成功包与规范编码相等；不需要额外的标准性或规范性假设。 -/
theorem decode_eq_some_iff (packet : Nat) (certificate : ZFCAxiomCertificate) :
    decode packet = some certificate ↔ NatPacket.encode (zfc_base_axiom_encode certificate) = packet := by
  constructor
  · intro h
    obtain_dep ⟨input, hPacket, hCertificate⟩ := Option.bind_eq_some_iff.mp h
    rw [zfc_base_axiom_encode_of_decode hCertificate]
    exact NatPacket.encode_of_decode hPacket
  · intro h
    rw [← h]
    exact decode_encode certificate

theorem run_eq_some_iff (packet : Nat) (output : Tree) :
    run packet = some output ↔ ∃ certificate,
      NatPacket.encode (zfc_base_axiom_encode certificate) = packet ∧ conclusion certificate = output := by
  simp only [run, Option.map_eq_some_iff, decode_eq_some_iff]

theorem schema_actual (packet : Nat) :
    SchemaPacket.actual packet = (decode packet).bind SchemaPacket.schemaConclusion := by
  simp [SchemaPacket.actual, decode, Option.bind_assoc]

/-- 旧模式图的成功严格包含在完整基础公理规格的成功中。 -/
theorem schema_success (packet : Nat) (output : Tree) (h : SchemaPacket.run packet = some output) :
    run packet = some output := by
  rw [SchemaPacket.run_eq_actual, schema_actual] at h
  obtain_dep ⟨certificate, hCertificate, hOutput⟩ := Option.bind_eq_some_iff.mp h
  have hConclusion : conclusion certificate = output := by
    cases certificate <;> simp [SchemaPacket.schemaConclusion] at hOutput
    all_goals exact hOutput
  simp [run, hCertificate, hConclusion]

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.BaseAxiomPacket
end _merged_1_BaseAxiomPacketData

section _merged_2_BaseAxiomPacketGraph
/-! # 八条固定公理与两个无界模式的统一二元对象公式 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.BaseAxiomPacket
open Nonlogical.BasicSetTheory QuineEncoding NatPacket IntrinsicQuotation
open _root_.YesMetaZFC.Automation ObjectHorn
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def condition {bound free : SetContext} (packet output : SetTerm bound free) : SetFormula bound free :=
  anyOf [ObjectFiniteTable.condition fixedEntries packet output, SchemaPacket.condition packet output]

@[simp] theorem condition_substituteMapped {sb sf tb tf : SetContext} (packet output : SetTerm sb sf)
    (bs : VariableSubstitution signature sb tb tf) (fs : VariableSubstitution signature sf tb tf) :
    (condition packet output).substituteMapped bs fs =
      condition (packet.substituteMapped bs fs) (output.substituteMapped bs fs) := by
  simp [condition]

noncomputable def template : FormulaTemplate.Binary where
  body := condition (.fvar .here) (.fvar (.there .here))

@[simp] theorem template_apply {bound free : SetContext} (packet output : SetTerm bound free) :
    template packet output = condition packet output := by
  simp [template, FormulaTemplate.apply_two, FormulaTemplate.instantiate,
    Term.substituteMapped, VariableSubstitution.cons]

theorem condition_delta0 {bound free : SetContext} (packet output : SetTerm bound free) :
    Formula.IsDelta0 set_levy_bound (condition packet output) :=
  .disj (ObjectFiniteTable.condition_delta0 _ _ _) (.disj (SchemaPacket.condition_delta0 _ _) .falsum)

theorem template_delta0 : Formula.IsDelta0 set_levy_bound template.body := condition_delta0 _ _

theorem fixed_positive (certificate : ZFCAxiomCertificate) (h : certificate ∈ fixedCertificates) :
    Derives intrinsic_zfc_theory [] (condition
      (numₘ(NatPacket.encode (zfc_base_axiom_encode certificate)))
      (IntrinsicQuotation.quote (project_sentence certificate.sentence))) :=
  anyOf_intro List.mem_cons_self (ObjectFiniteTable.positive_at_tree fixedEntries (fixedEntry certificate)
    (List.mem_map.mpr ⟨certificate, h, rfl⟩))

/-- 所有实际证书共用同一个公式；模式参数数目不受界限限制。 -/
theorem certificate_positive (certificate : ZFCAxiomCertificate) :
    Derives intrinsic_zfc_theory [] (condition
      (numₘ(NatPacket.encode (zfc_base_axiom_encode certificate)))
      (IntrinsicQuotation.quote (project_sentence certificate.sentence))) := by
  cases certificate
  case separation n schema =>
    exact anyOf_intro (List.mem_cons_of_mem _ List.mem_cons_self) (SchemaPacket.separation_positive schema)
  case collection n schema =>
    exact anyOf_intro (List.mem_cons_of_mem _ List.mem_cons_self) (SchemaPacket.collection_positive schema)
  all_goals
    exact fixed_positive _ (by simp [fixedCertificates])

theorem positive_at_tree (packet : Nat) (output : Tree) (h : run packet = some output) :
    Derives intrinsic_zfc_theory [] (condition (numₘ(packet)) (IntrinsicQuotation.tree output)) := by
  obtain ⟨certificate, rfl, rfl⟩ := (run_eq_some_iff packet output).mp h
  exact certificate_positive certificate

/-- 任意失败包与错误候选数码，都得到同一个二元公式的普通否定推导。 -/
theorem negative (packet output : Nat) (h : (run packet).map treeValue ≠ some output) :
    Derives intrinsic_zfc_theory [] (¬ₘ condition (numₘ(packet)) (numₘ(output) : Code)) := by
  apply anyOf_negative
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl
  · apply ObjectFiniteTable.negative intrinsic_zfc_certificate_core
    intro entry hEntry hPacket hOutput
    obtain ⟨certificate, _, rfl⟩ := List.mem_map.mp hEntry
    apply h
    rw [hPacket]
    change Option.map treeValue (run (NatPacket.encode (zfc_base_axiom_encode certificate))) = some output
    rw [run_encode]
    exact congrArg some hOutput
  · apply SchemaPacket.negative
    intro hSchema
    obtain ⟨result, hResult, rfl⟩ := Option.map_eq_some_iff.mp hSchema
    exact h (by rw [schema_success packet result hResult]; rfl)

theorem positive (packet : Nat) (output : Tree) (h : run packet = some output) :
    Derives intrinsic_zfc_theory [] (condition (numₘ(packet)) (numₘ(treeValue output) : Code)) := by
  have h := FirstOrder.Derives.eq_subst
    (body := condition ((numₘ(packet) : Code).weakenBound SetSort.set) (.bvar .here))
    (tree_evaluate intrinsic_zfc_certificate_core output)
    (by
      simpa [Formula.instantiateTop, Formula.substitute, Substitution.instantiateTop,
        Term.substituteMapped, VariableSubstitution.instantiateTop] using positive_at_tree packet output h)
  simpa [Formula.instantiateTop, Formula.substitute, Substitution.instantiateTop,
    Term.substituteMapped, VariableSubstitution.instantiateTop] using h

theorem positive_number (packet output : Nat) (h : (run packet).map treeValue = some output) :
    Derives intrinsic_zfc_theory [] (condition (numₘ(packet)) (numₘ(output) : Code)) := by
  obtain ⟨result, hResult, rfl⟩ := Option.map_eq_some_iff.mp h
  exact positive packet result hResult

theorem negative_at_tree (packet : Nat) (output : Tree) (h : run packet ≠ some output) :
    Derives intrinsic_zfc_theory [] (¬ₘ condition (numₘ(packet)) (IntrinsicQuotation.tree output)) := by
  have hNeg := negative packet (treeValue output) (by
    intro hMap
    obtain_dep ⟨result, hResult, hCode⟩ := Option.map_eq_some_iff.mp hMap
    exact h (treeValue_injective hCode ▸ hResult))
  have h := FirstOrder.Derives.eq_subst
    (body := ¬ₘ condition ((numₘ(packet) : Code).weakenBound SetSort.set) (.bvar .here))
    (FirstOrder.Derives.eq_symm (tree_evaluate intrinsic_zfc_certificate_core output))
    (by
      simpa [Formula.instantiateTop, Formula.substitute, Formula.substituteMapped, Substitution.instantiateTop,
        Term.substituteMapped, VariableSubstitution.instantiateTop] using hNeg)
  simpa [Formula.instantiateTop, Formula.substitute, Formula.substituteMapped, Substitution.instantiateTop,
    Term.substituteMapped, VariableSubstitution.instantiateTop] using h

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.BaseAxiomPacket
end _merged_2_BaseAxiomPacketGraph
