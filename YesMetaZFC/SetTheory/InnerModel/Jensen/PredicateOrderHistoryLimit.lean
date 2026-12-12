import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderHistory
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHistoryLocal

/-! # 相对有序微层的极限历史

较早状态的证书已在极限载体中。用谓词迹作有界查询，分离出实际索引集
和完整前缀，再装配极限算子的证书。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Ra_order_wit_d / ra_order_wit_m (A a p T) in M :=
  ⟪S1_binary.matrix_anchor_l[(rc_value_s ra_order_op_s)] (constₛ(1,A), a, p, T, A)⟫

theorem ra_order_wit_delta_l {n} (A a p T : Term n) : (ra_order_wit_m A a p T).IsDelta0 :=
  (rc_value_s ra_order_op_s).matrix.delta0.bind_l _

theorem ra_order_wit_read_l (ρ : Env M 1) (a p T : M.Domain) :
    Ra_order_wit_d (ρ.bound 0) a p T ↔
      (rc_value_s ra_order_op_s).matrix.toUnarySchema.denote ((ρ.push a).push p) T := by
  exact Iff.of_eq (congrArg (Definitional.ClosedFormula.denote (M := M) (rc_value_s ra_order_op_s).matrix.code)
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))))

variable (k : M.Models KP) in
private set_predicate Ra_order_seen_d / ra_order_seen_m (A B a p) in M using k, k.1 :=
  ⟪KP.ord0_sat_l(a) ∧ a ∈ B ∧ p ∈ B ∧ ∃ T ∈ B, Ra_order_wit_d(A, a, p, T)⟫

private theorem ra_order_seen_delta_l {n} (A B a p : Term n) : (ra_order_seen_m A B a p).IsDelta0 :=
  .conj (KP.ord0_delta_l _) (.conj (.mem ..) (.conj (.mem ..) (.existsMem _ (ra_order_wit_delta_l ..))))

private theorem ra_order_seen_congr_l (k : M.Models KP) (ρ η : Env M 1) {B a p : M.Domain}
    (tb : M.TransitiveSet B) (same : ∀ x, M.mem x B → (M.mem x (ρ.bound 0) ↔ M.mem x (η.bound 0))) :
    Ra_order_seen_d (ρ.bound 0) B a p ↔ Ra_order_seen_d (η.bound 0) B a p := by
  unfold Ra_order_seen_d
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun T => and_congr_right fun hT => ?_
  exact (ra_order_wit_read_l ρ a p T).trans
    ((ra_order_history_trace_l k ρ η (fun x hx => same x (tb T hT x hx))).trans (ra_order_wit_read_l η a p T).symm)

private theorem ra_order_seen_of_in_l (k : M.Models KP) (ρ : Env M 1) {B a p : M.Domain}
    (tb : M.TransitiveSet B) (oa : M.IsOrdinal a) (h : Si_cert_d B (rc_value_s ra_order_op_s) ρ a p) :
    Ra_order_seen_d (ρ.bound 0) B a p := by
  obtain_dep ⟨T, hT, tt, hpT, hm⟩ := h
  obtain_dep ⟨D, _, c, ha, _⟩ := (rc_matrix_sat_l k.1 ra_order_op_s ρ a p T).mp hm
  exact ⟨oa, tb T hT a (tt D c.domain a ha), tb T hT p hpT, T, hT, (ra_order_wit_read_l ρ a p T).mpr hm⟩

private theorem ra_order_seen_state_l (k : M.Models KP) (ρ : Env M 1) {B a p : M.Domain}
    (h : Ra_order_seen_d (ρ.bound 0) B a p) : Ra_order_rec_d (ρ.bound 0) a p := by
  obtain_dep ⟨T, _, hm⟩ := h.2.2.2
  obtain_dep ⟨D, F, c, ha, hp⟩ := (rc_matrix_sat_l k.1 ra_order_op_s ρ a p T).mp
    ((ra_order_wit_read_l ρ a p T).mp hm)
  exact (ra_order_rec_read_l k ρ a p).mp ⟨T, D, F, c, ha, hp⟩

private theorem ra_order_seen_lt_l (K : M.Models KPi) (ρ : Env M 1) {a B R b p : M.Domain}
    (oa : M.IsOrdinal a) (h : Ra_order_value_d (ρ.bound 0) a B R)
    (seen : Ra_order_seen_d (ρ.bound 0) B b p) : M.mem b a := by
  let k := (KPi.models_iff_l.mp K).1
  have state := ra_order_seen_state_l k ρ seen
  obtain_dep ⟨U, S, tag⟩ := ra_order_rec_pair_l K state
  have tb := (ra_order_coherence_l K oa h).1
  have hu := (po_pair_bound_l tb seen.2.2.1 tag).1
  have v : Ra_order_value_d (ρ.bound 0) b U S := ⟨p, state, tag⟩
  rcases KP.ordinal_trichotomy_l k seen.1 oa with e | e | e
  · subst b
    exact (KP.mem_irrefl_d k B ((ra_order_value_unique_l K v h).1 ▸ hu)).elim
  · exact e
  · exact (KP.mem_irrefl_d k B (tb U hu B (ra_order_mem_l K seen.1 e h v))).elim

private noncomputable def ra_order_indices_s : Delta0UnarySchema 2 where
  code := closedₛ Formula.existsMem (.bound 1)
    (ra_order_seen_m (.bound 3) (.bound 2) (.bound 1) .newest)
  delta0 := deltaₛ .existsMem _ (ra_order_seen_delta_l ..)

private noncomputable def ra_order_rows_s : Delta0UnarySchema 2 where
  code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
    (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
      (ra_order_seen_m (.bound 4) (.bound 3) (.bound 1) .newest)))
  delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (ra_order_seen_delta_l ..)))

theorem ra_order_limit_in_l (K : M.Models KPi) (ρ : Env M 1) {C a B R p : M.Domain}
    (cl : Ra_closed_d (ρ.bound 0) C) (tc : M.TransitiveSet C) (hB : M.mem B C)
    (oa : M.IsLimitOrdinal a) (hp : Ra_order_rec_d (ρ.bound 0) a p) (tag : KPair_d M p B R)
    (prev : ∀ b, M.mem b a → ∃ q, Si_cert_d B (rc_value_s ra_order_op_s) ρ b q) :
    Si_cert_d C (rc_value_s ra_order_op_s) ρ a p := by
  let k := (KPi.models_iff_l.mp K).1
  have lev : Ra_order_value_d (ρ.bound 0) a B R := ⟨p, hp, tag⟩
  have tb := (ra_order_coherence_l K oa.1 lev).1
  have cb := ra_order_limit_closed_l K oa lev
  have find b (hb : M.mem b a) : ∃ q, Ra_order_seen_d (ρ.bound 0) B b q :=
    (prev b hb).imp fun _ h => ra_order_seen_of_in_l k ρ tb (oa.1.mem hb) h
  have see b (hb : M.mem b a) q (hq : Ra_order_rec_d (ρ.bound 0) b q) :
      Ra_order_seen_d (ρ.bound 0) B b q := by
    obtain_dep ⟨r, hr⟩ := find b hb
    exact ra_order_rec_unique_l K (ra_order_seen_state_l k ρ hr) hq ▸ hr
  obtain_dep ⟨P, hP⟩ := ra_cut_exists_l k (ρ.bound 0) B
  have hPC := cl.2 B hB P hP
  let η := ra_order_env_l P
  have same t (ht : M.mem t B) : M.mem t (ρ.bound 0) ↔ M.mem t P :=
    (((ra_cut_iff_l.mp hP) t).trans (and_iff_right ht)).symm
  have trace b q : Ra_order_seen_d P B b q ↔ Ra_order_seen_d (ρ.bound 0) B b q :=
    (ra_order_seen_congr_l k ρ η tb same).symm
  have params : ∀ i, M.mem ((η.push B).bound i) C ∧ M.MemberSubset ((η.push B).bound i) B :=
    Fin.cases ⟨hB, fun _ h => h⟩ (fun _ => ⟨hPC, fun x hx => (hP.1 x hx).1⟩)
  have iSat b : ra_order_indices_s.toUnarySchema.denote (η.push B) b ↔
      ∃ q, M.mem q B ∧ Ra_order_seen_d P B b q := by
    simp only [schema_read, ra_order_indices_s, Formula.satisfies_existsMem_iff, ra_order_seen_sat_l k]
    rfl
  obtain_dep ⟨I, hI, hi⟩ := rd_bounded_filter_l k cl.1 tc hB tb ra_order_indices_s (η.push B) params
  have e : I = a := by
    apply k.1.eq_of_same_members
    intro b
    rw [hi b, iSat b]
    exact ⟨fun ⟨_, q, _, h⟩ => ra_order_seen_lt_l K ρ oa.1 lev ((trace b q).mp h), fun hb =>
      (find b hb).elim fun q h => ⟨h.2.1, q, h.2.2.1, (trace b q).mpr h⟩⟩
  have haC := e ▸ hI
  have rowSat z : ra_order_rows_s.toUnarySchema.denote (η.push B) z ↔ ∃ b, M.mem b B ∧ ∃ q, M.mem q B ∧
      KPair_d M z b q ∧ Ra_order_seen_d (ρ.bound 0) B b q := by
    simp only [schema_read, ra_order_rows_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l k.1, ra_order_seen_sat_l k]
    exact exists_congr fun b => and_congr_right fun _ => exists_congr fun q =>
      and_congr_right fun _ => and_congr_right fun _ => trace b q
  obtain_dep ⟨F, hF, hf⟩ := rd_bounded_filter_l k cl.1 tc hB tb ra_order_rows_s (η.push B) params
  have row z := (hf z).trans (and_congr_right fun _ => rowSat z)
  have entry b q : Rd_entry_d b q F ↔ M.mem b a ∧ Ra_order_rec_d (ρ.bound 0) b q := by
    constructor
    · rintro ⟨z, tag, hz⟩
      obtain_dep ⟨_, i, _, r, _, tag', hs⟩ := (row z).mp hz
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag' tag
      exact ⟨ra_order_seen_lt_l K ρ oa.1 lev hs, ra_order_seen_state_l k ρ hs⟩
    · rintro ⟨hb, hq⟩
      have h := see b hb q hq
      obtain_dep ⟨z, tag⟩ := (kp_pair_l k).total b q
      exact ⟨z, tag, (row z).mpr ⟨cb.1 .opair b q b h.2.1 h.2.2.1 h.2.1 z (rd_opair_value_l k.1 tag),
        b, h.2.1, q, h.2.2.1, tag, h⟩⟩
  have fn : Fn0_d a B F := by
    refine ⟨?_, ?_, fun i _ q _ r _ hq hr => ra_order_rec_unique_l K ((entry i q).mp hq).2 ((entry i r).mp hr).2⟩
    · intro z hz
      obtain_dep ⟨_, i, _, q, hq, tag, h⟩ := (row z).mp hz
      exact ⟨i, ra_order_seen_lt_l K ρ oa.1 lev h, q, hq, tag⟩
    · intro i hi
      obtain_dep ⟨q, h⟩ := find i hi
      exact ⟨q, h.2.2.1, (entry i q).mpr ⟨hi, ra_order_seen_state_l k ρ h⟩⟩
  have op := ra_order_op_in_l k ρ cl tc hB tb hF (ra_order_prefix_op_l K ρ hp fn entry) (by
    intro x hx
    obtain_dep ⟨b, he⟩ := hx
    obtain_dep ⟨hb, hx⟩ := (entry b x).mp he
    obtain_dep ⟨U, S, tag⟩ := ra_order_rec_pair_l K hx
    have xu := see b hb x hx
    obtain_dep ⟨T, hT, hm⟩ := xu.2.2.2
    obtain_dep ⟨D, G, c, _, hxG⟩ := (rc_matrix_sat_l k.1 ra_order_op_s ρ b x T).mp ((ra_order_wit_read_l ρ b x T).mp hm)
    have rBound := po_pair_bound_l c.trans (c.function.bound_l hxG).2 tag
    have hu := (ra_order_coherence_l K (oa.1.mem hb) ⟨x, hx, tag⟩).1
    obtain_dep ⟨q, hq⟩ := ra_order_state_total_l k (ρ.bound 0) x
    obtain_dep ⟨N, hN, _, hqN, mat⟩ := ra_order_state_in_l k ρ cb tb (po_pair_bound_l tb xu.2.2.1 tag).1
      hu tag ⟨T, hT, c.trans, rBound.2⟩ hq
    exact ⟨q, N, tb N hN q hqN, hN, mat⟩) (fun x ⟨i, hx⟩ => (fn.bound_l hx).2)
  obtain_dep ⟨L, hL, tl, _, hFL⟩ := rd_bounded_enclosed_l k cl.1 hB tb hF (fun z hz => ((row z).mp hz).1)
  obtain_dep ⟨T, hT, c⟩ := rc_local_cover_l k cl.1 hB tb oa.1.transitive fn
    (rd_transitive_enclosed_l k cl.1 haC oa.1.transitive) ⟨L, hL, tl, hFL⟩ ra_order_op_s ρ (by
      intro b hb q hq
      obtain_dep ⟨r, h⟩ := prev b hb
      have state := ra_order_seen_state_l k ρ (ra_order_seen_of_in_l k ρ tb (oa.1.mem hb) h)
      obtain_dep ⟨N, hN, _, _, mat⟩ := h
      have e := ra_order_rec_unique_l K state ((entry b q).mp hq).2
      subst r
      obtain_dep ⟨G, hG, w, hw, fnG, ge, gw⟩ := ra_order_witness_prefix_l K ρ mat
      refine ⟨G, tb N hN G hG, w, tb N hN w hw, ⟨(fn0_function_l k fnG).1.1, fun i v => ?_⟩, gw⟩
      exact (ge i v).trans (and_congr_right fun hi =>
        ⟨fun h => (entry i v).mpr ⟨oa.1.transitive b hb i hi, h⟩, fun h => ((entry i v).mp h).2⟩))
  balance [rc_local_extend_l, cl.1]

variable (k : M.Models KP) in
private set_predicate Ra_order_local_d / ra_order_local_m (A a) in M using k, k.1 :=
  ⟪KP.ord0_sat_l(a) → ∀ C U R p, ra_order_rec_sat_l(A, a, p) → kpair0_sat_l(p, U, R) →
     U ∈ C → Formula.satisfies_isTransitive_iff(C) → ra_closed_sem_l(A, C) →
     ∃ T ∈ C, Formula.satisfies_isTransitive_iff(T) ∧ p ∈ T ∧ Ra_order_wit_d(A, a, p, T)⟫

/-- 只要传递闭包含有该微层，规范良序连同完整递归历史都在闭包内。 -/
theorem ra_order_history_in_l (K : M.Models KPi) {A C a U R p : M.Domain}
    (cl : Ra_closed_d A C) (tc : M.TransitiveSet C) (hU : M.mem U C) (oa : M.IsOrdinal a)
    (hp : Ra_order_rec_d A a p) (tag : KPair_d M p U R) :
    Si_cert_d C (rc_value_s ra_order_op_s) (ra_order_env_l A) a p := by
  let k := (KPi.models_iff_l.mp K).1
  let ρ := ra_order_env_l A
  let φ : UnarySchema 1 := { code := closedₛ ra_order_local_m (.bound 1) .newest }
  have sat b : φ.denote ρ b ↔ M.IsOrdinal b → ∀ C U R p, Ra_order_rec_d A b p → KPair_d M p U R →
      M.mem U C → M.TransitiveSet C → Ra_closed_d A C → Si_cert_d C (rc_value_s ra_order_op_s) ρ b p := by
    simp only [schema_read, φ, ra_order_local_sat_l k, Si_cert_d, ← ra_order_wit_read_l ρ]
    rfl
  apply (sat a).mp ((KPi.models_iff_l.mp K).2 φ ρ ?_ a) oa C U R p hp tag hU tc cl
  intro b ih
  apply (sat b).mpr
  intro ob C U R p hp tag hU tc cl
  have lev : Ra_order_value_d A b U R := ⟨p, hp, tag⟩
  rcases ob.classify k.1 with e | ⟨c, oc, hs⟩ | lim
  · have e' := k.1.eq_of_same_members U b (fun t => iff_of_false ((ra_order_zero_l K e lev).1 t) (e t))
    exact ra_order_empty_in_l K ρ cl tc (e' ▸ hU) e hp
  · obtain_dep ⟨q, hq⟩ := ra_order_rec_exists_l K A c
    obtain_dep ⟨V, S, qtag⟩ := ra_order_rec_pair_l K hq
    have hV := tc U hU V (ra_order_mem_l K ob hs.predecessor_mem ⟨q, hq, qtag⟩ lev)
    have old := (sat c).mp (ih c hs.predecessor_mem) oc C V S q hq qtag hV tc cl
    balance [ra_order_successor_in_l]
  · refine ra_order_limit_in_l K ρ cl tc hU lim hp tag fun c hc => ?_
    obtain_dep ⟨q, hq⟩ := ra_order_rec_exists_l K A c
    obtain_dep ⟨V, S, qtag⟩ := ra_order_rec_pair_l K hq
    have hV := ra_order_mem_l K ob hc ⟨q, hq, qtag⟩ lev
    exact ⟨q, (sat c).mp (ih c hc) (ob.mem hc) U V S q hq qtag hV
      (ra_order_coherence_l K ob lev).1 (ra_order_limit_closed_l K lim lev)⟩

end YesMetaZFC.SetTheory.InnerModel
