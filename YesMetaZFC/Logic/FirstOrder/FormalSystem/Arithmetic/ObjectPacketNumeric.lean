import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectPacketDerives

/-! # 传输图排除任意自然数候选码

树码和列表码均由前缀反演覆盖。对非规范候选，只需排除相应的原像。
-/
namespace YesMetaZFC.Automation.ObjectPacket
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding NatPacket IntrinsicQuotation ProofCode
open ObjectHorn
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

theoremₛ malformed_tree_reject (code tail output : Nat)
    (hBad : ¬ ∃ input : Tree, treeValue input = code) :
    Rejection rules (nodeValue 3 [code, tail, output]) := by
  exact (reject_prefix code).1 tail output (fun x hx => False.elim (hBad ⟨x, hx⟩))

theoremₛ malformed_forest_reject (code count tail output : Nat)
    (hBad : ¬ ∃ input : List Tree, forestCode input = code) :
    Rejection rules (nodeValue 4 [code, count, tail, output]) := by
  exact (reject_prefix code).2 count tail output (fun xs hx => False.elim (hBad ⟨xs, hx⟩))

theoremₛ packet_number_reject (packet code : Nat)
    (hBad : (NatPacket.decode packet).map treeValue ≠ some code) :
    Rejection rules (nodeValue 5 [packet, code]) := by
  apply reject_code
  intro input hCode hPacket
  exact hBad (Option.map_eq_some_iff.mpr
    ⟨input, (NatPacket.decode_eq_some_iff packet input).mpr hPacket, hCode⟩)

theoremₛ negative_number {T} (C : CertificateCore T) (A : ArithmeticSupport T)
    (packet code) (h : (NatPacket.decode packet).map treeValue ≠ some code) :
    Derives T [] (¬ₘ condition (numₘ(packet)) (numₘ(code) : Code)) :=
  ObjectHorn.node_negative C A 5 [packet, code]
    (packet_number_reject packet code h)

end YesMetaZFC.Automation.ObjectPacket
