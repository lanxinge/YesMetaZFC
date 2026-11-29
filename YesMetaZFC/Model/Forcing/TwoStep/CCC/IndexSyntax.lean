import YesMetaZFC.Model.Forcing.TwoStep.Presentation
import YesMetaZFC.Model.Forcing.Names.PairConstruction
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 二步反链的泛型索引名称

索引名称收集首坐标被接受的旧二步条件；伴随图把它们映到解释后的第二坐标。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u

variable {M : SetTheory.Structure.{u}} in
set_predicate Step_idx_entry_d / step_idx_entry_m (b D a p) in M :=
  ⟪∃ x s, x ∈ D ∧ kpair_sat_l(x, p, s) ∧ check_sat_l(b, x, a)⟫


variable {M : SetTheory.Structure.{u}} in
set_predicate Step_graph_entry_d / step_graph_entry_m (B b D a p) in M :=
  ⟪∃ x s c, x ∈ D ∧ kpair_sat_l(x, p, s) ∧ check_sat_l(b, x, c) ∧ nkpair_sat_l(B, c, s, a)⟫


variable {M : SetTheory.Structure.{u}} in
set_predicate Step_index_d[M] / step_index_m (B b D t g) in M :=
  ⟪(∀ a p, entry_sat_l(a, p, t) ↔ step_idx_entry_sat_l(b, D, a, p)) ∧ (∀ x s, entry_sat_l(x, s, g) ↔
    step_graph_entry_sat_l(B, b, D, x, s))⟫


end YesMetaZFC.Model.Forcing.Internal
