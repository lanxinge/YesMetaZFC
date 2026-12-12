import YesMetaZFC.Tactic.TableMem
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaPacketDerives
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaKernelSpec

/-! # 端到端对象图与原 ZFC 公理证书解码器的一致性

这里只筛选既有解码器中的两个模式构造子；固定公理和支撑公理仍由各自的检查层负责。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaPacket
open Nonlogical.BasicSetTheory QuineEncoding NatPacket IntrinsicQuotation
open _root_.YesMetaZFC.SetTheory
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def schemaConclusion : ZFCAxiomCertificate → Option Tree
  | .separation schema => some (SyntaxEncode.formula (project_sentence (Axioms.Schema.separation schema)))
  | .collection schema => some (SyntaxEncode.formula (project_sentence (Axioms.Schema.collection schema)))
  | _ => none

/-- 独立规格使用原公理解码器、原模式构造与当前内核 AST 编码。 -/
noncomputable def actual (packet : Nat) : Option Tree := do
  let input ← NatPacket.decode packet
  let certificate ← zfc_base_axiom_decode input
  schemaConclusion certificate

theorem run_eq_actual (packet : Nat) : run packet = actual packet := by
  cases hPacket : NatPacket.decode packet with
  | none => simp [run, runBranch, actual, hPacket]
  | some input =>
    -- 先由外壳恢复输入。两种外壳均不匹配时，原解码器也不可能返回模式。
    cases h8 : SchemaEnvelope.decode 8 input with
    | some p =>
      obtain ⟨n, b⟩ := p
      obtain rfl := (SchemaEnvelope.decode_eq_some_iff _ _ _ _).mp h8
      simp only [run, runBranch, actual, hPacket, bind, Option.bind_some]
      change (SchemaKernelJoin.run .separation n b).orElse (fun _ => none) =
        ((ProjectDecode.unarySchema n b).bind (fun s => some (.separation s))).bind schemaConclusion
      rw [SchemaKernelJoin.separation_decode]
      cases ProjectDecode.unarySchema n b <;> rfl
    | none =>
      cases h9 : SchemaEnvelope.decode 9 input with
      | some p =>
        obtain ⟨n, b⟩ := p
        obtain rfl := (SchemaEnvelope.decode_eq_some_iff _ _ _ _).mp h9
        simp only [run, runBranch, actual, hPacket, bind, Option.bind_some]
        change SchemaKernelJoin.run .collection n b =
          ((ProjectDecode.binarySchema n b).bind (fun s => some (.collection s))).bind schemaConclusion
        rw [SchemaKernelJoin.collection_decode]
        cases ProjectDecode.binarySchema n b <;> rfl
      | none =>
        simp only [run, runBranch, actual, hPacket, bind, Option.bind_some, h8, h9, Option.bind_none]
        cases hc : zfc_base_axiom_decode input with
        | none => rfl
        | some c =>
          cases c <;> try rfl
          · have h := SchemaEnvelope.check_of_separation_decode _ hc
            simp [SchemaEnvelope.check, h8] at h
          · have h := SchemaEnvelope.check_of_collection_decode _ hc
            simp [SchemaEnvelope.check, h9] at h

/-- 真正实际解码器的成功，直接给出固定二元对象图的普通推导。 -/
theorem actual_positive (packet : Nat) (output : Tree) (h : actual packet = some output) :
    Derives intrinsic_zfc_theory [] (condition (numₘ(packet)) (IntrinsicQuotation.tree output)) :=
  positive_at_tree packet output (by rw [run_eq_actual]; exact h)

theorem actual_positive_number (packet output : Nat) (h : (actual packet).map treeValue = some output) :
    Derives intrinsic_zfc_theory [] (condition (numₘ(packet)) (numₘ(output) : Code)) := by
  obtain ⟨result, hResult, rfl⟩ := Option.map_eq_some_iff.mp h
  exact positive packet result (by rw [run_eq_actual]; exact hResult)

theorem actual_negative (packet output : Nat) (h : (actual packet).map treeValue ≠ some output) :
    Derives intrinsic_zfc_theory [] (¬ₘ condition (numₘ(packet)) (numₘ(output) : Code)) :=
  negative packet output (by rw [run_eq_actual]; exact h)

theorem separation_positive {n : Nat} (schema : Definitional.Project.UnarySchema n) :
    Derives intrinsic_zfc_theory [] (condition
      (numₘ(NatPacket.encode (zfc_base_axiom_encode (.separation schema))))
      (IntrinsicQuotation.quote (project_sentence (Axioms.Schema.separation schema)))) := by
  apply positive_at_tree
  apply run_of_branch (8, .separation) (by table_mem)
  apply (branch_spec 8 .separation _ _).mpr
  exact ⟨n, ProjectEncode.formula schema.code.erase, NatPacket.decode_encode _, SchemaKernelJoin.run_separation schema⟩

theorem collection_positive {n : Nat} (schema : Definitional.Project.BinarySchema n) :
    Derives intrinsic_zfc_theory [] (condition
      (numₘ(NatPacket.encode (zfc_base_axiom_encode (.collection schema))))
      (IntrinsicQuotation.quote (project_sentence (Axioms.Schema.collection schema)))) := by
  apply positive_at_tree
  apply run_of_branch (9, .collection) (by table_mem)
  apply (branch_spec 9 .collection _ _).mpr
  exact ⟨n, ProjectEncode.formula schema.code.erase, NatPacket.decode_encode _, SchemaKernelJoin.run_collection schema⟩

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaPacket
