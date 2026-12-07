import YesMetaZFC.SetTheory.InnerModel.Jensen.Hierarchy
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 全部内部 J 层的并类及其实际 Σ₁ 定义 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def L_d (x : M.Domain) : Prop := ∃ a Y, J_d a Y ∧ M.mem x Y

variable (hKP : M.Models KP) in
set_predicate L0_fields_d / l0_m (T x) in M using hKP, hKP.1 satisfies l0_read_l :=
  ⟪∃ a ∈ T, ∃ Y ∈ T, KP.ord0_sat_l(a) ∧ x ∈ Y ∧ rc_matrix_anchor_sat_l[jh_op_s] (rowₛ[], a, Y, T, a)⟫

theorem l0_delta_l {n} (T x : Term n) : (l0_m T x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (KP.ord0_delta_l _)
    (.conj (.mem _ _) ((rc_value_s jh_op_s).matrix.delta0.bind_l _))))

noncomputable def L0_d (T x : M.Domain) : Prop := ∃ a Y, M.mem a T ∧ M.mem Y T ∧ M.IsOrdinal a ∧ M.mem x Y ∧
  ∃ A F, Rc_cert_d jh_op_s (jh_env_l a) A F T ∧ M.mem a A ∧ Rd_entry_d a Y F

theorem l0_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (T x : Term n) :
    Formula.satisfies ρ (l0_m T x) ↔ L0_d (T.eval ρ) (x.eval ρ) := by
  rw [l0_read_l hKP, L0_fields_d, L0_d]
  simp only [jh_env_l]
  exact ⟨fun ⟨a, ha, Y, hY, ho, hx, h⟩ => ⟨a, Y, ha, hY, ho, hx, h⟩,
    fun ⟨a, Y, ha, hY, ho, hx, h⟩ => ⟨a, ha, Y, hY, ho, hx, h⟩⟩

theorem l_witness_l (hE : Extensional M) (x : M.Domain) : L_d x ↔ ∃ T, L0_d T x := by
  constructor
  · rintro ⟨a, Y, ha, hx⟩
    obtain_dep ⟨T, A, F, hf, hA, hF⟩ := (rc_value_sat_l hE jh_op_s (jh_env_l a) a Y).mp ha.2
    exact_pack ⟨T, a, Y, hf.trans A hf.domain a hA, (hf.function.bound_l hF).2, ha.1, hx, A, F, hf, hA, hF⟩
  · rintro ⟨T, a, Y, _, _, ho, hx, A, F, hf, hA, hF⟩
    exact ⟨a, Y, ⟨ho, (rc_value_sat_l hE ..).mpr ⟨T, A, F, hf, hA, hF⟩⟩, hx⟩

noncomputable def l_s : S1_binary 0 where
  matrix := { code := closedₛ l0_m .newest (.bound 2), delta0 := deltaₛ l0_delta_l .. }
set_predicate L_cert_d / l_m (x) in M satisfies l_read_l :=
  ⟪∃ T, l0_sat_l(T, x)⟫

theorem l_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (x : Term n) :
    Formula.satisfies ρ (l_m x) ↔ L_d (x.eval ρ) := by
  rw [l_read_l hKP, L_cert_d]
  exact (l_witness_l hKP.1 _).symm

private theorem l_s_matrix_l (hKP : M.Models KP) (ρ : Env M 0) (x y T : M.Domain) :
    l_s.matrix.toUnarySchema.denote ((ρ.push x).push y) T ↔ L0_d T x := by
  simp only [schema_read, l_s, l0_sat_l hKP]
  rfl

theorem l_s_sat_l (hKP : M.Models KP) (ρ : Env M 0) (x y : M.Domain) :
    l_s.schema.denote ρ x y ↔ L_d x := by
  rw [S1_binary.sat_l]
  exact (exists_congr (l_s_matrix_l hKP ρ x y)).trans (l_witness_l hKP.1 x).symm

theorem l_transitive_l (hM : M.Models KPi) {x y : M.Domain} (hx : L_d x) (hy : M.mem y x) : L_d y := by
  obtain_dep ⟨a, Y, ha, hx⟩ := hx
  exact ⟨a, Y, ha, jh_value_transitive_l hM ha.2 x hx y hy⟩

theorem l_layer_l (hM : M.Models KPi) {a Y : M.Domain} (ha : J_d a Y) : L_d Y := by
  obtain_dep ⟨s, ho, hs⟩ := KP.ordinal_successor_l (KPi.models_iff_l.mp hM).1 ha.1
  obtain_dep ⟨Z, hz⟩ := jh_value_exists_l hM s
  exact ⟨s, Z, ⟨ho, hz⟩, jh_value_mem_l hM hs.predecessor_mem ha.2 hz⟩

theorem l_bound_witness_l (hM : M.Models KPi) (B : M.Domain) :
    ∃ a Y, J_d a Y ∧ ∀ T, M.mem T B → ∀ x, L0_d T x → M.mem x Y := by
  obtain_dep ⟨a, ha, hB⟩ := KPi.ordinal_bound_l hM B
  obtain_dep ⟨Y, hy⟩ := jh_value_exists_l hM a
  refine ⟨a, Y, ⟨ha, hy⟩, fun T hT x hx => ?_⟩
  obtain_dep ⟨b, X, hb, _, ho, hx, A, F, hf, hA, hF⟩ := hx
  have hX : Jh_value_d b X := (rc_value_sat_l (KPi.models_iff_l.mp hM).1.1 ..).mpr ⟨T, A, F, hf, hA, hF⟩
  exact jh_value_transitive_l hM hy X (jh_value_mem_l hM (hB T hT b hb ho) hX hy) x hx

theorem l_bound_l (hM : M.Models KPi) {X : M.Domain} (hx : ∀ x, M.mem x X → L_d x) :
    ∃ a Y, J_d a Y ∧ M.MemberSubset X Y := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨B, hB⟩ := KP.s1_collection_l hKP l_s (jh_env_l X) X
    (fun x h => ⟨x, (l_s_sat_l hKP _ x x).mpr (hx x h)⟩)
  obtain_dep ⟨a, Y, ha, hb⟩ := l_bound_witness_l hM B
  refine ⟨a, Y, ha, fun x hx => ?_⟩
  obtain_dep ⟨_, _, T, hT, hw⟩ := hB x hx
  exact hb T hT x ((l_s_matrix_l hKP (jh_env_l X) x _ T).mp hw)

end YesMetaZFC.SetTheory.InnerModel
