import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.SchemaKernelSpec

/-! # 三类模式到当前内核 quotation 的紧凑项接口 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaKernelJoin
open Nonlogical.BasicSetTheory QuineEncoding NatPacket IntrinsicQuotation
open _root_.YesMetaZFC.SetTheory
open scoped Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

theoremₛ positive_at_tree (kind : SchemaTemplate.Kind) (n : Nat) (input output : Tree)
    (h : run kind n input = some output) :
    ⊢ₘ[intrinsic_zfc_theory] (condition kind (numₘ(n)) (tree input) (tree output)) := by
  have hInput := FirstOrder.Derives.eq_subst
    (body := condition kind ((numₘ(n) : Code).weakenBound SetSort.set) bₘ[.here]
      ((numₘ(treeValue output) : Code).weakenBound SetSort.set))
    (FirstOrder.Derives.eq_symm (tree_evaluate intrinsic_zfc_certificate_core input))
    (by
      simpa [Formula.instantiateTop, Formula.substitute, Substitution.instantiateTop,
        Term.substituteMapped, VariableSubstitution.instantiateTop] using (fillₛ positive .. h))
  have hInput : ⊢ₘ[intrinsic_zfc_theory]
      (condition kind (numₘ(n)) (tree input) (numₘ(treeValue output) : Code)) := by
    simpa [Formula.instantiateTop, Formula.substitute, Substitution.instantiateTop,
      Term.substituteMapped, VariableSubstitution.instantiateTop] using hInput
  have hOutput := FirstOrder.Derives.eq_subst
    (body := condition kind ((numₘ(n) : Code).weakenBound SetSort.set)
      ((tree input).weakenBound SetSort.set) bₘ[.here])
    (FirstOrder.Derives.eq_symm (tree_evaluate intrinsic_zfc_certificate_core output))
    (by
      simpa [Formula.instantiateTop, Formula.substitute, Substitution.instantiateTop,
        Term.substituteMapped, VariableSubstitution.instantiateTop] using hInput)
  simpa [Formula.instantiateTop, Formula.substitute, Substitution.instantiateTop,
    Term.substituteMapped, VariableSubstitution.instantiateTop] using hOutput

theoremₛ separation_positive {n} (schema : Definitional.Project.UnarySchema n) :
    ⊢ₘ[intrinsic_zfc_theory] (condition .separation (numₘ(n))
      (tree (ProjectEncode.formula schema.code.erase)) (IntrinsicQuotation.quote (project_sentence (Axioms.Schema.separation schema)))) := by
  balance [positive_at_tree, run_separation]

theoremₛ collection_positive {n} (schema : Definitional.Project.BinarySchema n) :
    ⊢ₘ[intrinsic_zfc_theory] (condition .collection (numₘ(n))
      (tree (ProjectEncode.formula schema.code.erase)) (IntrinsicQuotation.quote (project_sentence (Axioms.Schema.collection schema)))) := by
  balance [positive_at_tree, run_collection]

/-- 替换的独立模式接口，不改变 ZFC 原公理证书的构造子。 -/
theoremₛ replacement_positive .. (schema) :
    ⊢ₘ[intrinsic_zfc_theory] (condition .replacement (numₘ(n))
      (tree (ProjectEncode.formula schema.code.erase)) (IntrinsicQuotation.quote (project_sentence (Axioms.Schema.replacement schema)))) := by
  balance [positive_at_tree, run_replacement]

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.SchemaKernelJoin
