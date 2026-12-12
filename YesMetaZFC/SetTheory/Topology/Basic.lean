import YesMetaZFC.SetTheory.Descriptive.Topology.Topology

/-! # 模型内部拓扑的闭集与连续函数 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Tp_closed_d / tp_closed_m (X τ F) in M :=
  ⟪F ⊆ X ∧ ∃ U ∈ τ, ∀ x, x ∈ U ↔ x ∈ X ∧ ¬ x ∈ F⟫

set_predicate Tp_acc_d / tp_acc_m (ω τ C x) in M using I :=
  ⟪∀ U ∈ τ, x ∈ U → ∀ k ∈ ω, ∃ i ∈ ω, k ∈ i ∧
    ∃ y ∈ U, Formula.satisfies_orderedPairMem_iff(i, y, C)⟫

set_predicate Tp_cont_d / tp_cont_m (X Y τ σ f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f, X, Y) ∧ ∀ V ∈ σ, ∃ U ∈ τ,
    ∀ x, x ∈ U ↔ ∃ y ∈ V, Formula.satisfies_orderedPairMem_iff(x, y, f)⟫

end YesMetaZFC.SetTheory.Topology
