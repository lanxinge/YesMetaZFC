import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderRecursion
import YesMetaZFC.SetTheory.InnerModel.Order.OperatorWitness

/-! # 有序递归算子的局部装配

先在已有传递界内读出全部后继状态，再取两坐标的并。外部谓词只通过
传递界上的迹出现，因此可以实际执行有界分离。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem ra_order_op_trace_l (k : M.Models KP) (ρ η : Env M 1) {C F p B : M.Domain}
    (tc : M.TransitiveSet C) (hB : M.mem B C)
    (same : ∀ x, M.mem x C → (M.mem x (ρ.bound 0) ↔ M.mem x (η.bound 0))) :
    ra_order_op_s.matrix.toUnarySchema.denote ((ρ.push F).push p) B ↔
      ra_order_op_s.matrix.toUnarySchema.denote ((η.push F).push p) B := by
  let ξ : Env M 0 := ⟨Fin.elim0, ρ.free⟩
  simp only [ra_order_op_s, S1_binary.comp_matrix_l]
  refine exists_congr fun X => and_congr_right fun _ => exists_congr fun z => and_congr_right fun _ =>
    exists_congr fun w => and_congr_right fun hw => and_congr
      ((ra_order_lift_matrix_l (rd_unary_s .range) ρ ξ F X z).trans
         (ra_order_lift_matrix_l (rd_unary_s .range) η ξ F X z).symm) ?_
  refine exists_congr fun Y => and_congr_right fun _ => exists_congr fun N => and_congr_right fun hn =>
    exists_congr fun D => and_congr_right fun _ => and_congr ?_
      ((ra_order_lift_matrix_l rw_join_s ρ ξ Y p D).trans (ra_order_lift_matrix_l rw_join_s η ξ Y p D).symm)
  rw [S1_binary.image_matrix_l, S1_binary.image_matrix_l]
  have hNC := tc w (tc B hB w hw) N hn
  refine and_congr ?_ ?_
  · exact forall_congr' fun x => imp_congr_right fun _ => exists_congr fun y => and_congr_right fun _ =>
      exists_congr fun H => and_congr_right fun hH => ra_order_state_trace_l k ρ η tc (tc N hNC H hH) same
  · exact forall_congr' fun y => imp_congr_right fun _ => exists_congr fun x => and_congr_right fun _ =>
      exists_congr fun H => and_congr_right fun hH => ra_order_state_trace_l k ρ η tc (tc N hNC H hH) same

theorem ra_order_history_trace_l (k : M.Models KP) (ρ η : Env M 1) {a p B : M.Domain}
    (same : ∀ x, M.mem x B → (M.mem x (ρ.bound 0) ↔ M.mem x (η.bound 0))) :
    (rc_value_s ra_order_op_s).matrix.toUnarySchema.denote ((ρ.push a).push p) B ↔
      (rc_value_s ra_order_op_s).matrix.toUnarySchema.denote ((η.push a).push p) B := by
  rw [rc_matrix_sat_l k.1, rc_matrix_sat_l k.1]
  have transfer (ρ η : Env M 1)
      (same : ∀ x, M.mem x B → (M.mem x (ρ.bound 0) ↔ M.mem x (η.bound 0))) {D F : M.Domain}
      (c : Rc_cert_d ra_order_op_s ρ D F B) : Rc_cert_d ra_order_op_s η D F B := by
    refine ⟨c.trans, c.domain, c.graph, c.hereditary, c.function, fun i hi => ?_⟩
    obtain_dep ⟨G, hG, gr, op⟩ := c.step i hi
    exact ⟨G, hG, gr, fun q hq h => (op q hq h).imp fun w hw =>
      ⟨hw.1, (ra_order_op_trace_l k ρ η c.trans hw.1 same).mp hw.2⟩⟩
  exact exists_congr fun D => exists_congr fun F =>
    and_congr_left' ⟨transfer ρ η same, transfer η ρ (fun x hx => (same x hx).symm)⟩

/-- 从前缀算子的原证书读出全部微后继见证；这些见证已界在给定的传递集合内。 -/
theorem ra_order_op_images_l (k : M.Models KP) (ρ : Env M 1) {C F p B : M.Domain}
    (tc : M.TransitiveSet C) (hB : M.mem B C)
    (h : ra_order_op_s.matrix.toUnarySchema.denote ((ρ.push F).push p) B) :
    ∃ X, Rd_fun_d .range F F F X ∧ ∀ x, M.mem x X → ∃ q w, M.mem q C ∧ M.mem w C ∧
      ra_order_state_s.matrix.toUnarySchema.denote ((ρ.push x).push q) w := by
  let ξ : Env M 0 := ⟨Fin.elim0, ρ.free⟩
  obtain_dep ⟨X, _, N, _, D, hD, hx, h⟩ := (S1_binary.comp_matrix_l _ _ ρ F p B).mp h
  obtain_dep ⟨Y, hY, H, hH, _, _, h, _⟩ := (S1_binary.comp_matrix_l _ _ ρ X p D).mp h
  have range := (rd_unary_sat_l k .range ξ F X).mp ((rd_unary_s .range).sat_l ξ F X |>.mpr
    ⟨N, (ra_order_lift_matrix_l (rd_unary_s .range) ρ ξ F X N).mp hx⟩)
  exact ⟨X, range, fun x hx => by
    obtain_dep ⟨q, hq, w, hw, h⟩ := ((ra_order_state_s.image_matrix_l ρ X Y H).mp h).1 x hx
    have hDC := tc B hB D hD
    exact ⟨q, w, tc Y (tc D hDC Y hY) q hq, tc H (tc D hDC H hH) w hw, h⟩⟩

private theorem ra_order_join_in_l (k : M.Models KP) {C B Y p : M.Domain}
    (cl : Rd_closed_d C) (tc : M.TransitiveSet C) (hB : M.mem B C) (tb : M.TransitiveSet B)
    (hY : M.mem Y C) (sub : M.MemberSubset Y B) (ρ : Env M 1) (join : Rw_join_d Y p)
    (pairs : ∀ q, M.mem q Y → ∃ V S, KPair_d M q V S) : Si_cert_d C (ra_order_lift_s rw_join_s) ρ Y p := by
  let ξ : Env M 0 := ⟨Fin.elim0, ρ.free⟩
  obtain_dep ⟨U, R, hU, hR, hp⟩ := join
  have projection i q (hq : M.mem q Y) v (hv : Rp_proj_d i q v) : M.mem v B := by
    obtain_dep ⟨V, S, tag⟩ := pairs q hq
    have bounds := po_pair_bound_l tb (sub q hq) tag
    rw [(rp_proj_pair_l k.1 tag i).mp hv]
    cases i <;> first | exact bounds.1 | exact bounds.2
  have coordinate i W (hW : Rp_union_d i Y W) : Si_cert_d C (rp_union_s i) ξ Y W := by
    obtain_dep ⟨D, hD, _, hd⟩ := rp_image_bounded_l k cl tc hB tb hY sub i ξ (projection i)
    obtain_dep ⟨P, hP, tp, _, hDP⟩ := rd_bounded_enclosed_l k cl hB tb hD (fun v hv => by
      obtain_dep ⟨q, hq, hv⟩ := (hd v).mp hv
      exact projection i q hq v hv)
    have im : Si_cert_d C (S1_binary.of_delta0 (rp_proj_s i)).image ξ Y D := by
      apply si_image_l k cl hB tb ⟨P, hP, tp, hDP⟩ _ ξ
      · intro q hq
        obtain_dep ⟨v, hv⟩ := rp_proj_total_l k i q
        exact ⟨v, (hd v).mpr ⟨q, hq, hv⟩, q, sub q hq,
          (S1_binary.of_delta0_matrix_l ..).mpr ((rp_proj_schema_l k.1 ..).mpr hv)⟩
      · intro v hv
        obtain_dep ⟨q, hq, hv⟩ := (hd v).mp hv
        exact ⟨q, hq, q, sub q hq, (S1_binary.of_delta0_matrix_l ..).mpr ((rp_proj_schema_l k.1 ..).mpr hv)⟩
    have un := rp_image_union_l hd hW
    have hWC := cl .union D D D hD hD hD W un
    obtain_dep ⟨T, hT, tt, _, hWT⟩ := rd_bounded_enclosed_l k cl hB tb hWC (fun v hv => by
      obtain_dep ⟨w, hw, hv⟩ := (un v).mp hv
      obtain_dep ⟨q, hq, tag⟩ := (hd w).mp hw
      exact tb w (projection i q hq w tag) v hv)
    exact si_comp_l k cl im ⟨T, hT, tt, hWT, (S1_binary.of_delta0_matrix_l ..).mpr
      ((S1_binary.of_delta0_sat_l ..).mp ((rd_unary_sat_l k .union ξ D W).mpr un))⟩
  obtain_dep ⟨D, hD, td, hpD, hw⟩ := si_pair_l k cl (coordinate false U hU) (coordinate true R hR) hp
  exact ⟨D, hD, td, hpD, (ra_order_lift_matrix_l rw_join_s ρ ξ Y p D).mpr hw⟩

/-- 用已有传递界内的全部微后继见证装配算子证书。 -/
theorem ra_order_op_in_l (k : M.Models KP) (ρ : Env M 1) {C B F p : M.Domain}
    (cl : Ra_closed_d (ρ.bound 0) C) (tc : M.TransitiveSet C) (hB : M.mem B C) (tb : M.TransitiveSet B)
    (hF : M.mem F C) (hop : ra_order_op_s.schema.denote ρ F p)
    (steps : ∀ x, (∃ i, Rd_entry_d i x F) → ∃ q w, M.mem q B ∧ M.mem w B ∧
      ra_order_state_s.matrix.toUnarySchema.denote ((ρ.push x).push q) w)
    (sub : ∀ x, (∃ i, Rd_entry_d i x F) → M.mem x B) : Si_cert_d C ra_order_op_s ρ F p := by
  let ξ : Env M 0 := ⟨Fin.elim0, ρ.free⟩
  obtain_dep ⟨X, Y, hx, hy, hj⟩ := (ra_order_op_sat_l k ρ F p).mp hop
  have hX : M.mem X C := by balance [cl.1]
  have sx : M.MemberSubset X B := fun x h => sub x ((hx x).mp h)
  obtain_dep ⟨P, hp⟩ := ra_cut_exists_l k (ρ.bound 0) B
  have hP := cl.2 B hB P hp
  let η := ra_order_env_l P
  have same t (ht : M.mem t B) : M.mem t (ρ.bound 0) ↔ M.mem t (η.bound 0) :=
    (((ra_cut_iff_l.mp hp) t).trans (and_iff_right ht)).symm
  obtain_dep ⟨Y', hY, read⟩ := rd_bounded_filter_l k cl.1 tc hB tb ra_order_state_s.bounded_image_s ((η.push X).push B)
    (Fin.cases ⟨hB, fun _ h => h⟩ (Fin.cases ⟨hX, sx⟩ (fun _ => ⟨hP, fun t ht => (hp.1 t ht).1⟩)))
  have spec q : M.mem q Y' ↔ M.mem q B ∧ ∃ x, M.mem x X ∧ ∃ w, M.mem w B ∧
      ra_order_state_s.matrix.toUnarySchema.denote ((ρ.push x).push q) w := by
    refine (read q).trans (and_congr_right fun _ => (ra_order_state_s.bounded_image_sat_l η B X q).trans ?_)
    exact exists_congr fun x => and_congr_right fun _ => exists_congr fun w => and_congr_right fun hw =>
      (ra_order_state_trace_l k ρ η tb hw same).symm
  have e : Y' = Y := by
    apply k.1.eq_of_same_members
    intro q
    refine (spec q).trans ((hy q).trans ?_).symm
    constructor
    · rintro ⟨x, hxX, h⟩
      obtain_dep ⟨r, w, hr, hw, hm⟩ := steps x ((hx x).mp hxX)
      have eq := ra_order_state_unique_l k h
        ((ra_order_state_sat_l k ρ x r).mp ((ra_order_state_s.sat_l ρ x r).mpr ⟨w, hm⟩))
      exact ⟨eq.symm ▸ hr, x, hxX, w, hw, eq.symm ▸ hm⟩
    · rintro ⟨_, x, hxX, w, _, hm⟩
      exact ⟨x, hxX, (ra_order_state_sat_l k ρ x q).mp ((ra_order_state_s.sat_l ρ x q).mpr ⟨w, hm⟩)⟩
  subst Y'
  obtain_dep ⟨J, hJ, tj, _, hXJ⟩ := rd_bounded_enclosed_l k cl.1 hB tb hX sx
  have range : Si_cert_d C (ra_order_lift_s (rd_unary_s .range)) ρ F X :=
    ⟨J, hJ, tj, hXJ, (ra_order_lift_matrix_l (rd_unary_s .range) ρ ξ F X J).mpr
      ((S1_binary.of_delta0_matrix_l ..).mpr ((S1_binary.of_delta0_sat_l ..).mp ((rd_unary_sat_l k .range ξ F X).mpr hx)))⟩
  obtain_dep ⟨L, hL, tl, _, hYL⟩ := rd_bounded_enclosed_l k cl.1 hB tb hY (fun q hq => ((spec q).mp hq).1)
  have image : Si_cert_d C ra_order_state_s.image ρ X Y := by
    apply si_image_l k cl.1 hB tb ⟨L, hL, tl, hYL⟩ _ ρ
    · intro x h
      obtain_dep ⟨q, w, hq, hw, hm⟩ := steps x ((hx x).mp h)
      exact ⟨q, (spec q).mpr ⟨hq, x, h, w, hw, hm⟩, w, hw, hm⟩
    · exact fun q h => ((spec q).mp h).2
  have joined := ra_order_join_in_l k cl.1 tc hB tb hY (fun q h => ((spec q).mp h).1) ρ hj (by
    intro q hq
    obtain_dep ⟨x, _, h⟩ := (hy q).mp hq
    obtain_dep ⟨_, _, W, T, _, _, _, tag⟩ := h
    exact ⟨W, T, tag⟩)
  balance [si_comp_l, cl.1]

end YesMetaZFC.SetTheory.InnerModel
