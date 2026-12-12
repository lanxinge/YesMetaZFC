import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.SetTheory.InnerModel.Order.FiberImage
import YesMetaZFC.SetTheory.InnerModel.Order.LocalSuccessor

/-! # 带谓词微后继的规范良序

先按既有顺序执行普通微后继，再依最早原像追加谓词交集。重叠值在旧序中
原位保留。已有层只需取谓词在输入传递集上的迹，即可构造同一份良序图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def ra_cut_s : Delta0BinarySchema 1 where
  code := closedₛ ra_cut_m (.bound 2) (.bound 1) .newest
  delta0 := deltaₛ ra_cut_delta_l ..

theorem ra_cut_schema_l (ρ : Env M 1) (x y : M.Domain) :
    ra_cut_s.toBinarySchema.denote ρ x y ↔ Ra_cut_d (ρ.bound 0) x y := by
  simp only [schema_eval, ra_cut_s]
  rw [ra_cut_sat_l]
  rfl

def Ra_order_step_d (A U R W T : M.Domain) : Prop :=
  ∃ D P V S Y Q, Rw_adjoin_d U R D P ∧ Rw_step_d D P V S ∧
    (∀ y, M.mem y Y ↔ Ra_value_d A D y) ∧ Rw_rel_d (Rw_fiber_cmp_d (Ra_cut_d A) D P) Y Q ∧
    M.IsUnionOfTwo W V Y ∧ Rw_rel_d (Rw_append_d V S Q) W T

theorem ra_order_step_exists_l (K : M.Models KP) (A U R : M.Domain) : ∃ W T, Ra_order_step_d A U R W T := by
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  obtain_dep ⟨D, P, ha⟩ := rw_adjoin_exists_l K U R
  obtain_dep ⟨V, S, hv⟩ := rw_step_exists_l K D P
  obtain_dep ⟨Y, hy⟩ := KP.d0_image_l K ra_cut_s ρ D
    (fun x _ => (ra_cut_exists_l K A x).imp (fun y => (ra_cut_schema_l ρ x y).mpr))
    (fun x _ _ _ hx hy => ra_cut_unique_l K.1 ((ra_cut_schema_l ρ x _).mp hx) ((ra_cut_schema_l ρ x _).mp hy))
  obtain_dep ⟨Q, hq⟩ := rw_rel_exists_l K (rw_fiber_cmp_s ra_cut_s) ((ρ.push P).push D) Y
  have hq := hq.congr_l fun x y => (rw_fiber_cmp_sat_l K ra_cut_s ρ D P x y).trans
    (rw_fiber_cmp_congr_l fun i _ => ra_cut_schema_l ρ i)
  obtain_dep ⟨W, T, hw, ht⟩ := rw_append_exists_l K V S Y Q
  exact ⟨W, T, D, P, V, S, Y, Q, ha, hv, fun y => (hy y).trans
    (exists_congr fun x => and_congr_right fun _ => ra_cut_schema_l ρ x y), hq, hw, ht⟩

theorem ra_order_step_unique_l (K : M.Models KP) {A U R W T W' T' : M.Domain}
    (h : Ra_order_step_d A U R W T) (h' : Ra_order_step_d A U R W' T') : W = W' ∧ T = T' := by
  obtain_dep ⟨D, P, V, S, Y, Q, ha, hv, hy, hq, hw, ht⟩ := h
  obtain_dep ⟨D', P', V', S', Y', Q', ha', hv', hy', hq', hw', ht'⟩ := h'
  obtain ⟨rfl, rfl⟩ := rw_adjoin_unique_l K.1 ha ha'
  obtain ⟨rfl, rfl⟩ := rw_step_unique_l K.1 hv hv'
  have e := K.1.eq_of_same_members Y Y' (fun x => (hy x).trans (hy' x).symm)
  subst Y'
  have e := hq.unique_l K.1 hq'
  subst Q'
  have e := K.1.eq_of_same_members W W' (fun x => (hw x).trans (hw' x).symm)
  subst W'
  exact ⟨rfl, ht.unique_l K.1 ht'⟩

theorem ra_order_step_correct_l (K : M.Models KP) {A U R W T : M.Domain}
    (wo : M.IsSetCodedWellOrder (kp_pair_l K) R U) (h : Ra_order_step_d A U R W T) :
    Ra_micro_d A U W ∧ M.IsSetCodedWellOrder (kp_pair_l K) T W ∧ Rw_bound_d W T ∧ Rw_end_d U R W T := by
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  obtain_dep ⟨D, P, V, S, Y, Q, ha, hv, hy, hq, hw, ht⟩ := h
  obtain_dep ⟨_, woV, endUV⟩ := rw_successor_correct_l K wo ⟨D, P, ha, hv⟩
  have woD := (rw_adjoin_correct_l K wo ha).1
  have woY := rw_fiber_order_l K ra_cut_s ρ woD
    (fun i _ _ _ hx hy => ra_cut_unique_l K.1 ((ra_cut_schema_l ρ i _).mp hx) ((ra_cut_schema_l ρ i _).mp hy))
    (fun y => (hy y).trans (exists_congr fun i => and_congr_right fun _ => (ra_cut_schema_l ρ i y).symm))
    (hq.congr_l fun x y => rw_fiber_cmp_congr_l fun i _ v => (ra_cut_schema_l ρ i v).symm)
  exact ⟨⟨D, V, rw_adjoin_carrier_l K.1 ha, rw_step_carrier_l K hv,
    (ra_extend_iff_l K).mpr fun y => (hw y).trans (or_congr Iff.rfl (hy y))⟩,
    rw_append_wellorder_l K woV woY hw ht, ht.bounded_l,
    rw_end_trans_l endUV (rw_append_end_l K hw ht)⟩

end YesMetaZFC.SetTheory.InnerModel
