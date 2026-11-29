import YesMetaZFC.Model.Forcing.Names.PairConstruction
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 两步名称的递归转换规格

二步条目 (a,(p,s)) 变成以 p 加权的名称有序对 (H(a),s)。第一阶段解释后，
这些有序对正是第二阶段名称的条目；图的所有量词仍遍历原地模型对象。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

set_predicate Curry_step_d / curry_step_m (B C H x t) in M :=
  ⟪(∀ a c, entry_sat_l(a, c, x) → (∃ u, entry_sat_l(a, u, H))) ∧ (∀ v, v ∈ t ↔
    (∃ a c u p s k, entry_sat_l(a, c, x) ∧ c ∈ C ∧ kpair_sat_l(c, p, s) ∧ entry_sat_l(a, u, H) ∧
    nkpair_sat_l(B, u, s, k) ∧ kpair_sat_l(v, k, p)))⟫

set_predicate Curry_graph_d / curry_graph_m (B C H) in M :=
  ⟪(∀ v ∈ H, ∃ x t, kpair_sat_l(v, x, t)) ∧ (∀ x t, entry_sat_l(x, t, H) → curry_step_sat_l(B, C, H, x, t))⟫

set_predicate Curry_d / curry_m (B C x t) in M :=
  ⟪∃ H, curry_graph_sat_l(B, C, H) ∧ entry_sat_l(x, t, H)⟫




end YesMetaZFC.Model.Forcing.Internal
