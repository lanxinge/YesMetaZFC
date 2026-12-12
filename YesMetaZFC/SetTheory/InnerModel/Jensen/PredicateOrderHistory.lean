import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderOperatorLocal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderCoherence
import YesMetaZFC.SetTheory.InnerModel.Recursion.LocalExtend
import YesMetaZFC.SetTheory.InnerModel.Recursion.LocalRestrict

/-! # 有序微层的初段历史

后继在真正的限制图上追加一个新状态。已给出的短历史保留其原限制图和
算子证书，前缀的识别只用递归唯一性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem ra_order_prefix_op_l (K : M.Models KPi) (ρ : Env M 1) {a p F B : M.Domain}
    (hp : Ra_order_rec_d (ρ.bound 0) a p) (hf : Fn0_d a B F)
    (he : ∀ i q, Rd_entry_d i q F ↔ M.mem i a ∧ Ra_order_rec_d (ρ.bound 0) i q) :
    ra_order_op_s.schema.denote ρ F p := by
  let k := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨G, hg, hop, hG⟩ := rc_value_equation_l K ra_order_op_s ρ (ra_order_op_unique_l k ρ)
    ((ra_order_rec_read_l k ρ a p).mpr hp)
  have e : F = G := Structure.IsSetRelation.eq_of_pairMember_iff k.1 (fn0_function_l k hf).1.1 hg
    (fun i q => (he i q).trans ((hG i q).trans (and_congr_right fun _ => ra_order_rec_read_l k ρ i q)).symm)
  exact e.symm ▸ hop

theorem ra_order_witness_prefix_l (K : M.Models KPi) (ρ : Env M 1) {a p T : M.Domain}
    (h : (rc_value_s ra_order_op_s).matrix.toUnarySchema.denote ((ρ.push a).push p) T) :
    ∃ G, M.mem G T ∧ ∃ w, M.mem w T ∧ Fn0_d a T G ∧
      (∀ b q, Rd_entry_d b q G ↔ M.mem b a ∧ Ra_order_rec_d (ρ.bound 0) b q) ∧
      ra_order_op_s.matrix.toUnarySchema.denote ((ρ.push G).push p) w := by
  let k := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨A, F, hf, ha, hap⟩ := (rc_matrix_sat_l k.1 ra_order_op_s ρ a p T).mp h
  obtain_dep ⟨G, hG, hg, hs⟩ := hf.step a ha
  obtain_dep ⟨w, hw, hm⟩ := hs p (hf.function.bound_l hap).2 hap
  have res := res0_restriction_l k hf.function hg
  have read b q : Rd_entry_d b q G ↔ M.mem b a ∧ Ra_order_rec_d (ρ.bound 0) b q := by
    refine (res.2 b q).trans (and_congr_right fun hb => ?_)
    constructor
    · exact fun h => (ra_order_rec_read_l k ρ b q).mp (hf.value_l h)
    · intro h
      obtain_dep ⟨v, _, hv⟩ := hf.function.2.1 b (hf.hereditary a ha b hb)
      have e := ra_order_rec_unique_l K ((ra_order_rec_read_l k ρ b v).mp (hf.value_l hv)) h
      exact e ▸ hv
  refine ⟨G, hG, w, hw, ⟨hg.2.1, ?_, ?_⟩, read, hm⟩
  · intro b hb
    obtain_dep ⟨v, hv, h⟩ := hf.function.2.1 b (hf.hereditary a ha b hb)
    exact ⟨v, hv, (res.2 b v).mpr ⟨hb, h⟩⟩
  · exact fun b _ v _ w _ hv hw => ra_order_rec_unique_l K ((read b v).mp hv).2 ((read b w).mp hw).2

theorem ra_order_empty_in_l (K : M.Models KPi) (ρ : Env M 1) {C a p : M.Domain}
    (cl : Ra_closed_d (ρ.bound 0) C) (tc : M.TransitiveSet C) (ha : M.mem a C)
    (empty : ∀ x, ¬ M.mem x a) (hp : Ra_order_rec_d (ρ.bound 0) a p) :
    Si_cert_d C (rc_value_s ra_order_op_s) ρ a p := by
  let k := (KPi.models_iff_l.mp K).1
  have ta : M.TransitiveSet a := fun x hx => (empty x hx).elim
  have fn : Fn0_d a a a := ⟨fun x hx => (empty x hx).elim, fun x hx => (empty x hx).elim,
    fun x hx => (empty x hx).elim⟩
  have entry b q : Rd_entry_d b q a ↔ M.mem b a ∧ Ra_order_rec_d (ρ.bound 0) b q :=
    iff_of_false (fun ⟨x, _, hx⟩ => empty x hx) (fun h => empty b h.1)
  have op := ra_order_op_in_l k ρ cl tc ha ta ha (ra_order_prefix_op_l K ρ hp fn entry)
    (fun _ ⟨_, ⟨x, _, hx⟩⟩ => (empty x hx).elim) (fun _ ⟨_, ⟨x, _, hx⟩⟩ => (empty x hx).elim)
  obtain_dep ⟨T, hT, tt, haT⟩ := rd_transitive_enclosed_l k cl.1 ha ta
  have cert : Rc_cert_d ra_order_op_s ρ a a T :=
    ⟨tt, haT, haT, ta, ⟨fun x hx => (empty x hx).elim, fun x hx => (empty x hx).elim,
      fun x hx => (empty x hx).elim⟩, fun x hx => (empty x hx).elim⟩
  balance [rc_local_extend_l, cl.1]

theorem ra_order_successor_in_l (K : M.Models KPi) (ρ : Env M 1) {C a b p q : M.Domain}
    (cl : Ra_closed_d (ρ.bound 0) C) (tc : M.TransitiveSet C) (oa : M.IsOrdinal a) (hs : M.SuccessorOf a b)
    (old : Si_cert_d C (rc_value_s ra_order_op_s) ρ b p) (new : Ra_order_rec_d (ρ.bound 0) a q) :
    Si_cert_d C (rc_value_s ra_order_op_s) ρ a q := by
  let k := (KPi.models_iff_l.mp K).1
  have ph := (ra_order_rec_read_l k ρ b p).mp ((rc_value_sat_l k.1 ..).mp old.sound_l)
  obtain_dep ⟨U, R, hp⟩ := ra_order_rec_pair_l K ph
  obtain_dep ⟨V, S, hq⟩ := ra_order_rec_pair_l K new
  obtain_dep ⟨T, hT, tt, hpT, hm⟩ := old
  obtain_dep ⟨A, F, c, hb, hbp⟩ := (rc_matrix_sat_l k.1 ra_order_op_s ρ b p T).mp hm
  obtain_dep ⟨G₀, _, w₀, hw₀, _, read₀, op₀⟩ := ra_order_witness_prefix_l K ρ hm
  obtain_dep ⟨X, hx, hsteps⟩ := ra_order_op_images_l k ρ tt hw₀ op₀
  have ob := oa.mem hs.predecessor_mem
  have step := (ra_order_state_pair_l k hp hq).mpr
    (ra_order_successor_l K ob hs ⟨p, ph, hp⟩ ⟨q, new, hq⟩)
  obtain_dep ⟨hUT, hRT⟩ := po_pair_bound_l tt hpT hp
  have hu := (ra_order_coherence_l K ob ⟨p, ph, hp⟩).1
  obtain_dep ⟨N, hN, tn, hqN, state⟩ := ra_order_state_in_l k ρ cl tc (tc T hT U hUT) hu hp ⟨T, hT, tt, hRT⟩ step
  obtain_dep ⟨B, hB, tb, tB, put⟩ := rd_finite_enclosed_l k cl.1 hT tt [N] (by
    intro x hx
    exact (List.mem_singleton.mp hx) ▸ rd_transitive_enclosed_l k cl.1 hN tn)
  have hbC := tc T hT b (tt A c.domain b hb)
  have haC := rd_succ_closed_l k cl.1 hbC hs
  have sub : M.MemberSubset a A := fun i hi => ((hs i).mp hi).elim
    (c.hereditary b hb i) (fun e => (k.1.eq_of_same_members i b e).symm ▸ hb)
  obtain_dep ⟨G, L, hL, cert, gr⟩ := rc_local_restrict_l k cl.1 tc c hT oa.transitive sub
    (rd_transitive_enclosed_l k cl.1 haC oa.transitive)
  have read i v : Rd_entry_d i v G ↔ M.mem i a ∧ Ra_order_rec_d (ρ.bound 0) i v := by
    refine (gr.2 i v).trans (and_congr_right fun hi => ?_)
    constructor
    · exact fun h => (ra_order_rec_read_l k ρ i v).mp (c.value_l h)
    · intro h
      obtain_dep ⟨u, _, hu⟩ := c.function.2.1 i (sub i hi)
      exact ra_order_rec_unique_l K ((ra_order_rec_read_l k ρ i u).mp (c.value_l hu)) h ▸ hu
  have fn : Fn0_d a B G := (cert.function.retarget_l fun i v hv =>
    tB v (c.function.bound_l ((gr.2 i v).mp hv).2).2)
  have op := ra_order_op_in_l k ρ cl tc hB tb (tc L hL G cert.graph)
    (ra_order_prefix_op_l K ρ new fn read) (by
      intro r hr
      obtain_dep ⟨i, hir⟩ := hr
      obtain_dep ⟨hi, hir⟩ := (gr.2 i r).mp hir
      rcases (hs i).mp hi with hi | e
      · obtain_dep ⟨s, w, hs, hw, h⟩ := hsteps r ((hx r).mpr ⟨i, (read₀ i r).mpr
          ⟨hi, (ra_order_rec_read_l k ρ i r).mp (c.value_l hir)⟩⟩)
        exact ⟨s, w, tB s hs, tB w hw, h⟩
      · have e := k.1.eq_of_same_members i b e
        subst i
        have e := c.function.2.2 b hb r (c.function.bound_l hir).2 p (c.function.bound_l hbp).2 hir hbp
        subst r
        exact ⟨q, N, tb N (put N (by simp)) q hqN, put N (by simp), state⟩)
    (fun x ⟨i, hx⟩ => (fn.bound_l hx).2)
  balance [rc_local_extend_l, cl.1]

end YesMetaZFC.SetTheory.InnerModel
