import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SupportAxioms

/-! # 参数证书在原理论并中的实际结论

各族只指定所在的理论节点。解码读左支，项列和自由上下文由统一的参数族定理处理。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT
open Nonlogical.BasicSetTheory NatPacket SupportParameters SupportAssembly
set_option autoImplicit false

namespace SupportConclusion

/-- 类型由原节点决定，证书和理论不会选到不同分支。 -/
noncomputable def branch : Kind → (T : SetTheory) × Ax T
  | .domain => ⟨_, SupportAxioms.relation_domain⟩
  | .range => ⟨_, SupportAxioms.relation_range⟩
  | .cartesianProduct => ⟨_, SupportAxioms.cartesian_product⟩
  | .converse => ⟨_, SupportAxioms.relation_converse⟩
  | .composition => ⟨_, SupportAxioms.relation_composition⟩
  | .identity => ⟨_, SupportAxioms.identity⟩
  | .mappingCollection => ⟨_, SupportAxioms.mapping_collection⟩
  | .indexOrder => ⟨_, SupportAxioms.index_order_separation⟩
  | .powerSetBijection => ⟨_, SupportAxioms.power_set_bijection_separation⟩
  | .symmetricDifference => ⟨_, SupportAxioms.symmetric_difference_separation⟩
  | .inductiveCore => ⟨_, SupportAxioms.inductive_core_separation⟩

noncomputable abbrev theory (k : Kind) := (branch k).1

noncomputable def actual (k : Kind) (t : Tree) :=
  (branch k).2.raw.read (.node 0 [t])

theorem actual_eq_decode (k : Kind) (t : Tree) :
    actual k t = (SyntaxParameters.decode k.arity t).map (sentence k) := by
  refine Eq.trans ?_ (parameter_read k t)
  cases k <;> exact Ax_code.read_left _ _ _

theorem actual_encode (k : Kind) (a : SyntaxParameters.Parameters k.arity) :
    actual k (SyntaxParameters.encode a) = some (sentence k a) := by
  rw [actual_eq_decode, SyntaxParameters.decode_encode]
  rfl

theorem actual_sound (k : Kind) (t : Tree) (φ : SetSentence) (h : actual k t = some φ) : theory k φ := by
  obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (branch k).2.raw.presentation.sound c

theorem sentence_sound (kind : Kind) (parameters : SyntaxParameters.Parameters kind.arity) :
    theory kind (sentence kind parameters) := by balance [actual_sound, actual_encode]

/-- 装配所得闭句在原族理论中有普通 Hilbert 推导。 -/
theorem sentence_derives (kind : Kind) (parameters : SyntaxParameters.Parameters kind.arity) :
    Derives (theory kind) [] (sentence kind parameters) :=
  FirstOrder.Derives.theory_axiom (sentence_sound kind parameters)

end SupportConclusion

namespace SupportParameters

noncomputable def actual (k : Kind) (t : Tree) : Bool :=
  ((SupportConclusion.branch k).2.raw.decode (.node 0 [t])).isSome

theorem actual_eq_decode (k : Kind) (t : Tree) :
    actual k t = (SyntaxParameters.decode k.arity t).isSome := by
  have h := congrArg Option.isSome (SupportConclusion.actual_eq_decode k t)
  simpa only [actual, SupportConclusion.actual, Ax_code.read, Option.isSome_map] using h

end SupportParameters
end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT
