import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCopyClass
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawConstant
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 原关系复制的统一节点公式

节点的支撑沿所属图逐点复制，类代表沿父模型图复制，然后取目标原极限值。
公式中的每个分量和商均由实际 Er_class 读取。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

set_predicate Er_node_d / er_node_m (ω L N T ξ F z X R k L' N' T' ξ' F' z' Y S k' π σ q u E) in M using I :=
  ⟪∃ a B a' B' v, jf_pair(u, a, B) ∧
    Er_class_d(ω, L, N, T, ξ, F, z, X, R, k,
      L', N', T', ξ', F', z', Y, S, k', π, σ, a, a', B, B') ∧
    jf_pair(v, a', B') ∧ esp_entry(v, E, q)⟫

/- 支撑坐标经实际分量投影和极限投影得到的值。 -/
set_predicate Er_seed_d / er_seed_m (ω L N T ξ F z X R k q a E) in M using I :=
  ⟪∃ o n m b d u D i t y V G p C W B v,
    Er_frame_d(ω, L, N, T, ξ, F, z, X, R, k,
      a, o, n, m, b, d, u, D, i, t, y, V, G, p, C, W) ∧
    esp_entry(t, B, p) ∧ jf_pair(v, a, B) ∧ esp_entry(v, E, q)⟫

/-- 同一对原关系极限上的复制；常值方块也适用于原先给定的实际活动边。 -/
noncomputable def Er_limit_d (hZF : M.Models ZF)
    (ω L N T ξ F z X R k L' N' T' ξ' F' z' Y S k' π σ q q' h h' o C U o' C' U' : M.Domain) : Prop :=
  let I := kp_pair_l (ZF.modelsKP hZF)
  ∃ τ i i', Smap_d I ω o o' C C' τ ∧ Smap_d I ω h o X C i ∧ Smap_d I ω h' o' Y C' i' ∧
    Er_constants_d X q i ∧ Er_constants_d Y q' i' ∧
    (∀ B E, Rd_entry_d B E τ ↔ M.mem B C ∧ ∃ u, Rd_entry_d u B q ∧
      Er_node_d I ω L N T ξ F z X R k L' N' T' ξ' F' z' Y S k' π σ q' u E) ∧
    (∀ x x' B E, Rd_entry_d x x' π → Rd_entry_d x B i → (Rd_entry_d B E τ ↔ Rd_entry_d x' E i')) ∧
    (∀ s s', Fn0_d X C s → Fn0_d Y C' s' → Er_constants_d X q s → Er_constants_d Y q' s' →
      ∀ x x' B E, Rd_entry_d x x' π → Rd_entry_d x B s → (Rd_entry_d B E τ ↔ Rd_entry_d x' E s')) ∧
    (∀ s, Fn0_d C C' s → (∀ u B E, Rd_entry_d u B q →
      Er_node_d I ω L N T ξ F z X R k L' N' T' ξ' F' z' Y S k' π σ q' u E → Rd_entry_d B E s) → s = τ) ∧
    (Wf_rel_d C' U' → Wf_rel_d C U) ∧
    (∀ a a' n B E, Fn0_d n L a → Fn0_d n L' a' → Smap_assign_d I n σ a a' →
      Er_seed_d I ω L N T ξ F z X R k q a B → Er_seed_d I ω L' N' T' ξ' F' z' Y S k' q' a' E →
        Rd_entry_d B E τ) ∧
    (M.IsSetBijectionFromTo I σ N N' → M.IsSetBijectionFromTo I π X Y →
      M.IsSetBijectionFromTo I τ C C')

end YesMetaZFC.SetTheory.LargeCardinal
