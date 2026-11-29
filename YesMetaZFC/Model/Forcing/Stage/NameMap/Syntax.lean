import YesMetaZFC.Model.Forcing.Check.Syntax
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部名称搬运的递归图规格

K 是标签关系：每个条目 (s,b) 变成所有 (H(s),c)，其中 (b,c)∈K。
允许标签被删除或展开为多个标签；阶段嵌入图是其中的实际函数实例。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

set_predicate Nmap_step_d / nmap_step_m (K H x t) in M :=
  ⟪(∀ s b, entry_sat_l(s, b, x) → (∃ a, entry_sat_l(s, a, H))) ∧ (∀ v, v ∈ t ↔
    (∃ s b a c, entry_sat_l(s, b, x) ∧ entry_sat_l(s, a, H) ∧ entry_sat_l(b, c, K) ∧ kpair_sat_l(v, a, c)))⟫

set_predicate Nmap_graph_d / nmap_graph_m (K H) in M :=
  ⟪(∀ v ∈ H, ∃ x t, kpair_sat_l(v, x, t)) ∧ (∀ x t, entry_sat_l(x, t, H) → nmap_step_sat_l(K, H, x, t))⟫

set_predicate Nmap_d / nmap_m (K x t) in M :=
  ⟪∃ H, nmap_graph_sat_l(K, H) ∧ entry_sat_l(x, t, H)⟫




end YesMetaZFC.Model.Forcing.Internal
