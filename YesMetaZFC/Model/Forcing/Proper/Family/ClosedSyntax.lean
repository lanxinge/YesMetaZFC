import YesMetaZFC.Model.Forcing.Proper.Family.IndexedSyntax
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 共同泛型闭包的内部证书

证书保存实际的公式码域、有限参数域及两张运算图。它只要求 N 对这些已构造
的有限元运算闭合；不把 N[G] 的初等性或提升结论作为前提。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (I : kpair_convention_l.Interpretation M)

variable (hE : Extensional M) (k : Bool) in
set_predicate Ng_graph_d / ng_graph_m (ω δ F G b X w u K) in M using k, I, hE :=
  ⟪∀ p t, entry_sat_l(p, t, K) → ng_joint_sat_l(ω, δ, F, G, b, X, w, u, p, t)⟫


set_predicate Ng_ops_d / ng_ops_m (ω δ F G b X w u C S T D P Q) in M using I :=
  ⟪Formula.satisfies_isEmpty_iff(u) ∧ scode_sat_l(ω, C) ∧ fseq_space_sat_l(ω, X, S) ∧
    Formula.satisfies_isCartesianProduct_iff(T, C, ω) ∧ Formula.satisfies_isCartesianProduct_iff(D, T, S) ∧
    Formula.satisfies_isFunctionFromTo_iff(P, D, X) ∧ Formula.satisfies_isFunctionFromTo_iff(Q, D, X) ∧
    ng_graph_sat_l[false] (ω, δ, F, G, b, X, w, u, P) ∧ ng_graph_sat_l[true] (ω, δ, F, G, b, X, w, u, Q)⟫


set_predicate Ng_closed_d / ng_closed_m (ω δ F G b X N w) in M using I :=
  ⟪∃ u C S T D P Q, ng_ops_sat_l(ω, δ, F, G, b, X, w, u, C, S, T, D, P, Q) ∧ u ∈ N ∧
    fc_closed_sat_l(ω, T, P, N) ∧ fc_closed_sat_l(ω, T, Q, N)⟫


end YesMetaZFC.Model.Forcing.Internal
