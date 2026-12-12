import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SyntaxParameters
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.IntrinsicKernel

/-! # 参数化分离族所需的自由项槽数 -/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.SupportParameters
set_option autoImplicit false

inductive Kind where
  | domain | range | cartesianProduct | converse | composition | identity
  | mappingCollection | indexOrder | powerSetBijection | symmetricDifference | inductiveCore
  deriving Repr, DecidableEq

noncomputable def kinds : List Kind := [.domain, .range, .cartesianProduct, .converse, .composition, .identity,
  .mappingCollection, .indexOrder, .powerSetBijection, .symmetricDifference, .inductiveCore]

noncomputable def Kind.arity : Kind → Nat
  | .domain | .range | .converse | .identity | .powerSetBijection | .inductiveCore => 1
  | .cartesianProduct | .composition | .mappingCollection | .symmetricDifference => 2
  | .indexOrder => 4

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.SupportParameters
