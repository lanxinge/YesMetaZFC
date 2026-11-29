import YesMetaZFC.Model.Forcing.Stage.Names
import YesMetaZFC.Model.Forcing.Stage.Reduction
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 阶段原子力迫传输的双模拟公式

正向关系在阶段像以下继承源等号力迫；反向关系使用目标等号力迫及其源约减。
两种关系都由实际原公式给出，随后通过有界分离构造内部双模拟。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

set_predicate Eq_push_d / eq_push_m (P R z S F q s t) in M :=
  ⟪∃ p y a b, entry_sat_l(p, y, F) ∧ entry_sat_l(q, y, S) ∧ name_sat_l(P, a) ∧ name_sat_l(P, b) ∧
    nmap_sat_l(F, a, s) ∧ nmap_sat_l(F, b, t) ∧ eq_force_sat_l(P, R, z, p, a, b)⟫


set_predicate Eq_pull_d / eq_pull_m (R Q S w F p s t) in M :=
  ⟪∃ q a b, nmap_sat_l(F, s, a) ∧ nmap_sat_l(F, t, b) ∧ eq_force_sat_l(Q, S, w, q, a, b) ∧
    red_sat_l(R, Q, S, w, F, q, p)⟫


end YesMetaZFC.Model.Forcing.Internal
