import YesMetaZFC.SetTheory.InnerModel.ProofCode.Syntax
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 构造推导的有界局部规则 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Pc_jh_d / pc_jh_m (W a x) in M :=
  ⟪S1_binary.matrix_anchor_l[(rc_value_s jh_op_s)] (rowₛ[], a, x, W, a)⟫

theorem pc_jh_delta_l {n} (W a x : Term n) : (pc_jh_m W a x).IsDelta0 :=
  (rc_value_s jh_op_s).matrix.delta0.bind_l _

theorem pc_jh_value_l (a x : M.Domain) : (∃ W, Pc_jh_d W a x) ↔ Jh_value_d a x :=
  ((rc_value_s jh_op_s).sat_l (jh_env_l a) a x).symm

variable (hKP : M.Models KP) in
set_predicate Pc_base_d / pc_base_m (T c x) in M using hKP, hKP.1 :=
  ⟪∃ a ∈ T, pc_leaf_sat_l(T, c, a) ∧ KP.ord0_sat_l(a) ∧ (∃ W ∈ T, pc_jh_sat_l(W, a, x))⟫

theorem pc_base_delta_l {n} (T c x : Term n) : (pc_base_m T c x).IsDelta0 :=
  .existsMem _ (.conj (pc_leaf_delta_l ..) (.conj (KP.ord0_delta_l _) (.existsMem _ (pc_jh_delta_l ..))))

variable (hKP : M.Models KP) (k : Rd_sym) in
set_predicate Pc_apply_d / pc_apply_m (T F h c x) in M using hKP, hKP.1 :=
  ⟪∃ a ∈ T, ∃ b ∈ T, ∃ d ∈ T, ∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T,
    pc_node_sat_l[k] (T, c, a, b, d) ∧ pc_read_sat_l(F, h, a, u) ∧
    pc_read_sat_l(F, h, b, v) ∧ pc_read_sat_l(F, h, d, w) ∧ rd_graph_sat_l[k] (u, v, w, x)⟫

theorem pc_apply_delta_l {n} (T F h c x : Term n) (k : Rd_sym) : (pc_apply_m k T F h c x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (pc_node_delta_l ..) (.conj (pc_read_delta_l ..) (.conj (pc_read_delta_l ..)
      (.conj (pc_read_delta_l ..) (rd_graph_delta_l ..))))))))))

/-- 六个局部槽依次装入三个子码和三个子值，外层参数为码、高度、历史、集合界。 -/
def pc_apply_s (k : Rd_sym) : Delta0UnarySchema 4 where
  body := pc_apply_m k (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  freeClosed := pc_apply_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl
  delta0 := pc_apply_delta_l ..

def Pc_step_d (T F h c x : M.Domain) : Prop := Pc_base_d T c x ∨ ∃ k, Pc_apply_d k T F h c x

set_predicate Pc_step_menu_d / pc_step_m (T F h c x) in M satisfies pc_step_read_l :=
  ⟪Pc_base_d(T, c, x) ∨ (⋁ˡ k ∈ rd_menu_l, pc_apply_sat_l[k] (T, F, h, c, x))⟫

theorem pc_step_delta_l {n} (T F h c x : Term n) : (pc_step_m T F h c x).IsDelta0 :=
  .disj (pc_base_delta_l ..) (rd_any_delta_l _ _ (fun k => pc_apply_delta_l T F h c x k))

theorem pc_step_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (T F h c x : Term n) :
    Formula.satisfies ρ (pc_step_m T F h c x) ↔ Pc_step_d (T.eval ρ) (F.eval ρ) (h.eval ρ) (c.eval ρ) (x.eval ρ) := by
  rw [pc_step_read_l hKP, Pc_step_menu_d, Pc_step_d]
  exact or_congr Iff.rfl ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, rd_menu_mem_l k, h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
