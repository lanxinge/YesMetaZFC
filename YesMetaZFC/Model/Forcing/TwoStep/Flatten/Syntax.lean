import YesMetaZFC.Model.Forcing.Names.Depth
import YesMetaZFC.Model.Forcing.TwoStep.Basic
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 二步名称摊平的内部递归规格

τ 的三层条目后继 a 递归摊平；条件 (p,s) 在 p 迫使 (a,s)∈τ 时接入其值。
三层后继构成实际集合，所有力迫测试使用已有原公式，递归图仍为原模型内对象。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

set_predicate Flat_step_d / flat_step_m (B R z C H x t) in M :=
  ⟪(∀ a, entry_path_sat_l[3] (x, a) → (∃ u, entry_sat_l(a, u, H))) ∧ (∀ v, v ∈ t ↔
    (∃ a c p s u, entry_path_sat_l[3] (x, a) ∧ c ∈ C ∧ kpair_sat_l(c, p, s) ∧
    rel_force_sat_l(B, R, z, x, p, a, s) ∧ entry_sat_l(a, u, H) ∧ kpair_sat_l(v, u, c)))⟫

set_predicate Flat_graph_d / flat_graph_m (B R z C H) in M :=
  ⟪(∀ v ∈ H, ∃ x t, kpair_sat_l(v, x, t)) ∧ (∀ x t, entry_sat_l(x, t, H) → flat_step_sat_l(B, R, z, C, H, x, t))⟫

set_predicate Flat_d / flat_m (B R z C x t) in M :=
  ⟪∃ H, flat_graph_sat_l(B, R, z, C, H) ∧ entry_sat_l(x, t, H)⟫




end YesMetaZFC.Model.Forcing.Internal
