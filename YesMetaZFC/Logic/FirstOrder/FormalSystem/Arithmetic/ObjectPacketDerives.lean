import YesMetaZFC.Tactic.TableMem
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectPacketReject

/-! # 版本一传输包与对象树码之间的统一正负推导 -/
namespace YesMetaZFC.Automation.ObjectPacket
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding NatPacket IntrinsicQuotation
open ObjectHorn
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def template : FormulaTemplate.Binary where
  body := condition (.fvar .here) (.fvar (.there .here))

theoremₛ template_apply {bound free} (packet treeCode : SetTerm bound free) :
    template packet treeCode = condition packet treeCode := by
  simp [template, FormulaTemplate.apply_two, FormulaTemplate.instantiate,
    condition, ObjectHorn.condition, IntrinsicQuotation.node, structural_list_code_term, structural_raw_node_code_term,
    structural_code_tag, Term.substituteMapped, Arguments.substituteMapped,
    VariableSubstitution.cons]

theoremₛ template_delta0 : Formula.IsDelta0 set_levy_bound template.body := condition_delta0 _ _

theoremₛ packet_accept (input : Tree) : Acceptance rules (nodeValue 5 [NatPacket.encode input, treeValue input]) := by
  let root := nodeValue 5 [NatPacket.encode input, treeValue input]
  have hPacket : NatPacket.encode input ≤ root := field_le 5 (by simp)
  have hInput : treeValue input ≤ root := field_le 5 (by simp)
  have hBody : tree input 1 ≤ root := by rw [encode_eq] at hPacket; omega
  refine Acceptance.of_rule packetRule (by table_mem)
    (fun i : Fin 3 => [treeValue input, NatPacket.encode input, tree input 1][i])
    (list_bounds [treeValue input, NatPacket.encode input, tree input 1] root (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hInput, hPacket, hBody⟩)) nofun
    (List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr (tree_accept input 1)⟩)
  change Acceptance rules (nodeValue 1 [1, tree input 1, NatPacket.encode input])
  rw [encode_eq]
  exact affine_accept true 1 _ (by decide)

/-- 先核对版本字节，再将全部可能的树交给同一个前缀反演。 -/
theorem reject_code (packet code : Nat)
    (bad : ∀ x : Tree, treeValue x = code → NatPacket.encode x ≠ packet) :
    Rejection rules (nodeValue 5 [packet, code]) := by
  apply Rejection.of_tagged heads_tagged
  intro r hr v _ he _
  rw [rulesFor_five, List.mem_singleton] at hr
  subst r
  dsimp only [packetRule] at v he ⊢
  simp only [node, Expr.node_eval, Expr.eval, List.map_cons, List.map_nil, nodeValue_eq_iff,
    List.cons.injEq, and_true, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  by_cases h : 1 + 256 * v 2 = v 1
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, (reject_prefix (v 0)).1 1 (v 2) ?_⟩
    intro x hx ht
    exact bad x hx (by rw [encode_eq, ht, h])
  · exact ⟨_, List.mem_cons_self, affine_reject true 1 (v 2) (v 1) (fun ha => h ha.2)⟩

theoremₛ packet_reject (packet : Nat) (input) (hBad : NatPacket.encode input ≠ packet) :
    Rejection rules (nodeValue 5 [packet, treeValue input]) := by
  apply reject_code
  intro x hx
  rwa [treeValue_injective hx]

theoremₛ positive {T} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    (packet input) (h : NatPacket.decode packet = some input) :
    Derives T [] (condition (numₘ(packet)) (numₘ(treeValue input) : Code)) := by
  exact ObjectHorn.node_positive C S hPower hInfinity 5 [packet, treeValue input]
    (NatPacket.encode_of_decode h ▸ packet_accept input)

/-- 失败包和成功包的错误候选树使用同一个否定出口，无规范性前提。 -/
theoremₛ negative {T} (C) (A : ArithmeticSupport T)
    (packet input) (h : NatPacket.decode packet ≠ some input) :
    Derives T [] (¬ₘ condition (numₘ(packet)) (numₘ(treeValue input) : Code)) :=
  ObjectHorn.node_negative C A 5 [packet, treeValue input]
    (packet_reject packet input
      (fun hCode => h ((NatPacket.decode_eq_some_iff packet input).mpr hCode)))

theoremₛ positive_at_tree {T} (C S hPower hInfinity packet input) (h : NatPacket.decode packet = some input) :
    Derives T [] (condition (numₘ(packet)) (IntrinsicQuotation.tree input)) :=
  ObjectHorn.transport rules (node_congr 5 (.cons (.eq_refl _)
    (.cons (.eq_symm (tree_evaluate C input)) .nil)))
    (positive C S hPower hInfinity packet input h)

theoremₛ negative_at_tree {T} (C A packet input) (h : NatPacket.decode packet ≠ some input) :
    Derives T [] (¬ₘ condition (numₘ(packet)) (IntrinsicQuotation.tree input)) :=
  ObjectHorn.transport_negative rules (node_congr 5 (.cons (.eq_refl _)
    (.cons (.eq_symm (tree_evaluate C input)) .nil))) (negative C A packet input h)

end YesMetaZFC.Automation.ObjectPacket
