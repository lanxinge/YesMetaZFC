import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.IntrinsicAxiomCertificate
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SupportAxioms

/-! # ZFC 固定公理与两类无界 schema 的数据解码 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open Nonlogical.BasicSetTheory NatPacket
open _root_.YesMetaZFC.SetTheory.Definitional
set_option autoImplicit false

namespace ProjectDecode
/-- schema 项只允许作用域内的束缚变量；自由变量不满足 schema 的闭性要求。 -/
noncomputable def term (depth : Nat) : Tree → Option (Project.Term depth)
  | .node 0 [indexTree] => do
      let index ← scalar indexTree
      if h : index < depth then some (.bound ⟨index, h⟩) else none
  | _ => none

noncomputable def formula (depth : Nat) (tree : Tree) : Option (Project.Formula 1 depth) :=
  match tree with
  | .node 0 xs => do
    let [] := xs | none
    return .falsum
  | .node 1 xs => do
    let [] := xs | none
    return .truth
  | .node 2 xs => do
    let [left, right] := xs | none
    return .mem (← term depth left) (← term depth right)
  | .node 3 xs => do
    let [left, right] := xs | none
    return Project.Formula.extensionalEq (← term depth left) (← term depth right)
  | .node 4 xs => do
    let [body] := xs | none
    return .neg (← formula depth body)
  | .node 5 xs => do
    let [left, right] := xs | none
    return .conj (← formula depth left) (← formula depth right)
  | .node 6 xs => do
    let [left, right] := xs | none
    return .disj (← formula depth left) (← formula depth right)
  | .node 7 xs => do
    let [left, right] := xs | none
    return .imp (← formula depth left) (← formula depth right)
  | .node 8 xs => do
    let [left, right] := xs | none
    return .iff (← formula depth left) (← formula depth right)
  | .node 9 xs => do
    let [body] := xs | none
    return .forallE (← formula (depth + 1) body)
  | .node 10 xs => do
    let [body] := xs | none
    return .existsE (← formula (depth + 1) body)
  | .node 11 xs => do
    let [left, right] := xs | none
    return Project.Formula.subset (← term depth left) (← term depth right)
  | _ => none
termination_by structural tree

noncomputable def unarySchema (parameterCount : Nat) (tree : Tree) : Option (Project.UnarySchema parameterCount) := do
  let body ← formula (parameterCount + 1) tree
  if h : body.FreeClosed then some ⟨closedₛ[h] body⟩ else none

noncomputable def binarySchema (parameterCount : Nat) (tree : Tree) : Option (Project.BinarySchema parameterCount) := do
  let body ← formula (parameterCount + 2) tree
  if h : body.FreeClosed then some ⟨closedₛ[h] body⟩ else none
end ProjectDecode

/-- 标签 0–7 是固定公理，8 与 9 携带参数数目及 schema 体。 -/
noncomputable def zfc_base_axiom_decode : Tree → Option ZFCAxiomCertificate
  | .node 0 [] => some .extensionality
  | .node 1 [] => some .emptySet
  | .node 2 [] => some .pairing
  | .node 3 [] => some .union
  | .node 4 [] => some .powerSet
  | .node 5 [] => some .infinity
  | .node 6 [] => some .foundation
  | .node 7 [] => some .choice
  | .node 8 [countTree, body] => do
      let count ← scalar countTree
      return .separation (← ProjectDecode.unarySchema count body)
  | .node 9 [countTree, body] => do
      let count ← scalar countTree
      return .collection (← ProjectDecode.binarySchema count body)
  | _ => none

/-- 完整支撑公理理论的可计算解码入口。 -/
noncomputable def intrinsic_zfc_axiom_decode : AxiomDecoder intrinsic_zfc_axiom_presentation :=
  AxiomDecoder.union zfc_base_axiom_decode SupportAxioms.intrinsic_proof.raw.decode
end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
