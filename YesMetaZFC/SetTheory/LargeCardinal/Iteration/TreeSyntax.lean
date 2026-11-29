import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax

/-! # 原关系迭代树共同核心的一阶编码

同一个活动边公式保存所属扩展器、原测度、完整支撑系统及实际前驱。
树序、节点、嵌入、操作和极限均按原图读取；源闭包不属于共同核心。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate It_tree_core_native_d / it_tree_core_m (ω c α T Q G E) in M using I, hZF, hZF.1 satisfies it_tree_core_read_l :=
  ⟪esp_omega(ω) ∧ it_diagram_sat_l(ω, α, T, Q, G) ∧
    (∀ z, Formula.satisfies_isEmpty_iff(z) → esp_entry(z, c, Q)) ∧
    esp_function(E) ∧
    (∀ i, (∃ p, esp_entry(i, p, E)) ↔ ∃ j, j ∈ α ∧ KP.succ0_sat_l(j, i)) ∧
    (∀ i j, j ∈ α → KP.succ0_sat_l(j, i) → ∃ k a b c' f p,
    it_pred_sat_l(T, k, j) ∧ esp_entry(i, a, Q) ∧ esp_entry(k, b, Q) ∧
    esp_entry(j, c', Q) ∧ It_map_d(G, k, j, f) ∧ esp_entry(i, p, E) ∧
    ((Formula.satisfies_isEmpty_iff(p) ∧ esp_eq(k, i) ∧ esp_eq(c', a) ∧ (∀ x y, esp_entry(x, y, f) → esp_eq(x, y))) ∨
    It_active_d(ω, a, b, c', f, p))) ∧
    (∀ δ, δ ∈ α → Formula.satisfies_isLimitOrdinal_iff(δ) → ∀ a X R, esp_entry(δ, a, Q) →
    eb_pair(a, X, R) → ∀ y ∈ X, ∃ i, i ∈ δ ∧ esp_entry(i, δ, T) ∧
    (∃ f, It_map_d(G, i, δ, f) ∧ (∃ x, esp_entry(x, y, f))))⟫

theorem it_tree_core_sat_l {d} (η : Env M d) (ω c α T Q G E : Term d) :
    Formula.satisfies η (it_tree_core_m ω c α T Q G E) ↔
      It_tree_core_d hZF (ω.eval η) (c.eval η) (α.eval η) (T.eval η) (Q.eval η) (G.eval η) (E.eval η) := by
  rw [it_tree_core_read_l hZF]
  exact ⟨fun ⟨hw, g, r, f, d, s, l⟩ => ⟨hw, g, r, f, d, s, l⟩,
    fun tree => ⟨tree.omega, tree.diagram, tree.root, tree.move_function, tree.move_domain, tree.steps, tree.limits⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 带真实源证书的原迭代树及其后继保持编码

树的共同核心只在 IterationTreeCoreSyntax 定义和解码一次。
完整树在同一核心上附加实际源证书；延伸公式仍精确保存所有旧图。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

set_predicate It_tree_sources_native_d / it_tree_sources_m (ω Q) in M using hZF, hZF.1 satisfies it_tree_sources_read_l :=
  ⟪∀ i a, esp_entry(i, a, Q) → it_source_sat_l(ω, a)⟫

theorem it_tree_sources_sat_l {d} (η : Env M d) (ω Q : Term d) :
    Formula.satisfies η (it_tree_sources_m ω Q) ↔
      ∀ i c, Rd_entry_d i c (Q.eval η) → It_source_d hZF (ω.eval η) c := by
  rw [it_tree_sources_read_l hZF]
  rfl

set_predicate It_tree_native_d / it_tree_m (ω c α T Q G E) in M using hZF satisfies it_tree_read_l :=
  ⟪it_tree_core_sat_l(ω, c, α, T, Q, G, E) ∧ it_tree_sources_sat_l(ω, Q)⟫

theorem it_tree_sat_l {d} (η : Env M d) (ω c α T Q G E : Term d) :
    Formula.satisfies η (it_tree_m ω c α T Q G E) ↔
      It_tree_d hZF (ω.eval η) (c.eval η) (α.eval η) (T.eval η) (Q.eval η) (G.eval η) (E.eval η) := by
  rw [it_tree_read_l hZF]
  exact ⟨fun ⟨core,sources⟩ => ⟨core,sources⟩,fun tree => ⟨tree.toIt_tree_core_d,tree.sources⟩⟩

set_predicate It_extension_native_d / it_extension_m (α ξ k T Q G E β U Q' G' E') in M satisfies it_extension_read_l :=
  ⟪KP.succ0_sat_l(β, α) ∧
    (∀ i l, esp_entry(i, l, U) ↔ esp_entry(i, l, T) ∨
    esp_eq(l, α) ∧ (esp_eq(i, α) ∨ esp_entry(i, k, T))) ∧
    (∀ i a, esp_entry(i, a, Q) → esp_entry(i, a, Q')) ∧
    (∀ i l f, l ∈ α → (It_map_d(G', i, l, f) ↔ It_map_d(G, i, l, f))) ∧
    (∀ i a, esp_entry(i, a, E) → esp_entry(i, a, E')) ∧
    (∀ i a, ¬ esp_eq(i, ξ) → (esp_entry(i, a, E') ↔ esp_entry(i, a, E)))⟫

theorem it_extension_sat_l (hE : Extensional M) {d} (η : Env M d) (α ξ k T Q G E β U Q' G' E' : Term d) :
    Formula.satisfies η (it_extension_m α ξ k T Q G E β U Q' G' E') ↔
      It_extension_d (α.eval η) (ξ.eval η) (k.eval η) (T.eval η) (Q.eval η) (G.eval η) (E.eval η)
        (β.eval η) (U.eval η) (Q'.eval η) (G'.eval η) (E'.eval η) := by
  simp (disch := assumption) only [it_extension_read_l, It_extension_native_d, It_extension_d]

end YesMetaZFC.SetTheory.LargeCardinal
