import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderRecursion
import YesMetaZFC.SetTheory.InnerModel.Order.Coherence

/-! # 相对有序微层的连贯性

在实际模型内同时归纳传递性、良序性和端延拓。极限层取同一条端延拓链的并。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
private set_predicate ra_order_coherent_d / ra_order_coherent_m (A a) in M using K, K.1, (kp_pair_l K) :=
  ⟪KP.ord0_sat_l(a) → ∀ U R, ra_order_value_sat_l(A, a, U, R) →
    Formula.satisfies_isTransitive_iff(U) ∧ Formula.satisfies_isSetCodedWellOrder_iff(R, U) ∧
    ∀ b ∈ a, ∀ V S W T, ra_order_value_sat_l(A, b, V, S) →
      ra_order_step_sat_l(A, V, S, W, T) → rw_end_sat_l(W, T, U, R)⟫

theorem ra_order_coherence_l (K : M.Models KPi) {A a U R : M.Domain}
    (oa : M.IsOrdinal a) (h : Ra_order_value_d A a U R) :
    M.TransitiveSet U ∧ M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp K).1) R U ∧
      ∀ b, M.mem b a → ∀ V S W T, Ra_order_value_d A b V S → Ra_order_step_d A V S W T →
        Rw_end_d W T U R := by
  let k := (KPi.models_iff_l.mp K).1
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  let φ : UnarySchema 1 := { code := closedₛ ra_order_coherent_m (.bound 1) .newest }
  have sat b : φ.denote ρ b ↔ M.IsOrdinal b → ∀ V S, Ra_order_value_d A b V S →
      M.TransitiveSet V ∧ M.IsSetCodedWellOrder (kp_pair_l k) S V ∧
      ∀ c, M.mem c b → ∀ B Q W T, Ra_order_value_d A c B Q → Ra_order_step_d A B Q W T →
        Rw_end_d W T V S := by
    simp only [schema_eval, φ, ra_order_coherent_sat_l k]
    rfl
  apply (sat a).mp ((KPi.models_iff_l.mp K).2 φ ρ ?_ a) oa U R h
  intro b ih
  apply (sat b).mpr
  intro ob V S hv
  obtain_dep ⟨Y, hu, hr, read⟩ := ra_order_value_equation_l K hv
  have prev c hc B Q (h : Ra_order_value_d A c B Q) := (sat c).mp (ih c hc) (ob.mem hc) B Q h
  have good W T (h : Rd_entry_d W T Y) : M.TransitiveSet W ∧ M.IsSetCodedWellOrder (kp_pair_l k) T W ∧
      Rw_bound_d W T := by
    obtain_dep ⟨c, hc, B, Q, h, step⟩ := (read W T).mp h
    have p := prev c hc B Q h
    have next := ra_order_step_correct_l k p.2.1 step
    exact ⟨ra_micro_trans_l k p.1 next.1, next.2.1, next.2.2.1⟩
  have bound W T (h : Rd_entry_d W T Y) x y (hxy : Rd_entry_d x y T) := (good W T h).2.2.entry_l hxy
  have chain W T W' T' (h : Rd_entry_d W T Y) (g : Rd_entry_d W' T' Y) :
      Rw_end_d W T W' T' ∨ Rw_end_d W' T' W T := by
    obtain_dep ⟨c, hc, B, Q, hb, hs⟩ := (read W T).mp h
    obtain_dep ⟨d, hd, B', Q', hb', hs'⟩ := (read W' T').mp g
    rcases ob.compare_eq_l k.1 hc hd with e | hcd | hdc
    · subst d
      obtain ⟨rfl, rfl⟩ := ra_order_value_unique_l K hb hb'
      obtain ⟨rfl, rfl⟩ := ra_order_step_unique_l k hs hs'
      exact Or.inl (rw_end_refl_l (bound W T h))
    · have p := prev d hd B' Q' hb'
      exact Or.inl (rw_end_trans_l (p.2.2 c hcd B Q W T hb hs)
        (ra_order_step_correct_l k p.2.1 hs').2.2.2)
    · have p := prev c hc B Q hb
      exact Or.inr (rw_end_trans_l (p.2.2 d hdc B' Q' W' T' hb' hs')
        (ra_order_step_correct_l k p.2.1 hs).2.2.2)
  refine ⟨?_, (rw_join_wellorder_l k hu hr (fun W T h => (good W T h).2.1) bound chain).1,
    fun c hc B Q W T hb step => rw_join_end_l hu hr bound chain ((read W T).mpr ⟨c, hc, B, Q, hb, step⟩)⟩
  intro x hx y hy
  obtain_dep ⟨W, T, h, hx⟩ := (rp_union_entry_l hu x).mp hx
  exact (rp_union_entry_l hu y).mpr ⟨W, T, h, (good W T h).1 x hx y hy⟩

theorem ra_order_end_l (K : M.Models KPi) {A a b U R V S : M.Domain}
    (ob : M.IsOrdinal b) (hab : M.mem a b)
    (h : Ra_order_value_d A a U R) (g : Ra_order_value_d A b V S) : Rw_end_d U R V S := by
  let k := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨W, T, hW⟩ := ra_order_step_exists_l k A U R
  exact rw_end_trans_l (ra_order_step_correct_l k (ra_order_coherence_l K (ob.mem hab) h).2.1 hW).2.2.2
    ((ra_order_coherence_l K ob g).2.2 a hab U R W T h hW)

theorem ra_order_zero_l (K : M.Models KPi) {A a U R : M.Domain}
    (e : ∀ b, ¬ M.mem b a) (h : Ra_order_value_d A a U R) :
    (∀ x, ¬ M.mem x U) ∧ (∀ p, ¬ M.mem p R) := by
  obtain_dep ⟨Y, hu, hr, read⟩ := ra_order_value_equation_l K h
  have empty V S (h : Rd_entry_d V S Y) : False := ((read V S).mp h).elim fun b hb => e b hb.1
  exact ⟨fun x hx => ((rp_union_entry_l hu x).mp hx).elim fun V h => h.elim fun S h => empty V S h.1,
    fun p hp => ((rp_union_entry_l hr p).mp hp).elim fun V h => h.elim fun S h => empty V S h.1⟩

theorem ra_order_successor_l (K : M.Models KPi) {A a b U R V S : M.Domain}
    (oa : M.IsOrdinal a) (hs : M.SuccessorOf b a)
    (h : Ra_order_value_d A a U R) (g : Ra_order_value_d A b V S) : Ra_order_step_d A U R V S := by
  let k := (KPi.models_iff_l.mp K).1
  have p := ra_order_coherence_l K oa h
  obtain_dep ⟨W, T, step⟩ := ra_order_step_exists_l k A U R
  have next := ra_order_step_correct_l k p.2.1 step
  obtain_dep ⟨Y, hu, hr, read⟩ := ra_order_value_equation_l K g
  have bound B Q (h : Rd_entry_d B Q Y) : Rw_bound_d B Q := by
    obtain_dep ⟨c, hc, X, H, hX, step⟩ := (read B Q).mp h
    have oc := ((hs c).mp hc).elim oa.mem (fun e => (k.1.eq_of_same_members c a e).symm ▸ oa)
    exact (ra_order_step_correct_l k (ra_order_coherence_l K oc hX).2.1 step).2.2.1
  have top B Q (h' : Rd_entry_d B Q Y) : Rw_end_d B Q W T := by
    obtain_dep ⟨c, hc, X, H, hX, hB⟩ := (read B Q).mp h'
    rcases (hs c).mp hc with hc | e
    · exact rw_end_trans_l (p.2.2 c hc X H B Q hX hB) next.2.2.2
    · have e := k.1.eq_of_same_members c a e
      subst c
      obtain ⟨rfl, rfl⟩ := ra_order_value_unique_l K hX h
      obtain ⟨rfl, rfl⟩ := ra_order_step_unique_l k hB step
      exact rw_end_refl_l (fun _ _ => next.2.2.1.entry_l)
  obtain ⟨rfl, rfl⟩ := rw_join_top_l k.1 hu hr bound ((read W T).mpr ⟨a, hs.predecessor_mem, U, R, h, step⟩) top
  exact step

theorem ra_order_limit_l (K : M.Models KPi) {A a U R : M.Domain}
    (oa : M.IsLimitOrdinal a) (h : Ra_order_value_d A a U R) (x : M.Domain) :
    M.mem x U ↔ ∃ b, M.mem b a ∧ ∃ V S, Ra_order_value_d A b V S ∧ M.mem x V := by
  constructor
  · intro hx
    obtain_dep ⟨Y, hu, _, read⟩ := ra_order_value_equation_l K h
    obtain_dep ⟨W, T, hWT, hxW⟩ := (rp_union_entry_l hu x).mp hx
    obtain_dep ⟨b, hb, V, S, hV, step⟩ := (read W T).mp hWT
    obtain_dep ⟨c, hc, hbc⟩ := oa.2.2 b hb
    obtain_dep ⟨X, Q, hX⟩ := ra_order_value_exists_l K A c
    exact ⟨c, hc, X, Q, hX, ((ra_order_coherence_l K (oa.1.mem hc) hX).2.2 b hbc V S W T hV step).1 x hxW⟩
  · rintro ⟨b, hb, V, S, hV, hx⟩
    exact (ra_order_end_l K oa.1 hb hV h).1 x hx

theorem ra_order_mem_l (K : M.Models KPi) {A a b U R V S : M.Domain}
    (ob : M.IsOrdinal b) (hab : M.mem a b)
    (h : Ra_order_value_d A a U R) (g : Ra_order_value_d A b V S) : M.mem U V := by
  let k := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨W, T, step⟩ := ra_order_step_exists_l k A U R
  have hm := (ra_order_step_correct_l k (ra_order_coherence_l K (ob.mem hab) h).2.1 step).1
  obtain_dep ⟨D, hd, hv⟩ := (ra_micro_iff_l k).mp hm
  exact ((ra_order_coherence_l K ob g).2.2 a hab U R W T h step).1 U
    ((hv U).mpr (Or.inl hd.predecessor_mem))

/-- 极限微层自身对全部有限基运算及谓词取迹封闭。 -/
theorem ra_order_limit_closed_l (K : M.Models KPi) {A a U R : M.Domain}
    (oa : M.IsLimitOrdinal a) (h : Ra_order_value_d A a U R) : Ra_closed_d A U := by
  let k := (KPi.models_iff_l.mp K).1
  have extend {b V S} (hb : M.mem b a) (hV : Ra_order_value_d A b V S) :
      ∃ W T, Ra_order_step_d A V S W T ∧ M.MemberSubset W U :=
    (ra_order_step_exists_l k A V S).elim fun W ⟨T, step⟩ =>
      ⟨W, T, step, ((ra_order_coherence_l K oa.1 h).2.2 b hb V S W T hV step).1⟩
  constructor
  · intro f x y z hx hy hz v hval
    obtain_dep ⟨b, hb, V, S, hV, hx⟩ := (ra_order_limit_l K oa h x).mp hx
    have cover (L : List M.Domain) (inside : ∀ x ∈ L, M.mem x U) :
        ∃ d, M.mem d a ∧ ∃ W T, Ra_order_value_d A d W T ∧ ∀ x ∈ L, M.mem x W := by
      induction L with
      | nil => exact ⟨b, hb, V, S, hV, fun _ h => (List.not_mem_nil h).elim⟩
      | cons x L ih =>
        obtain_dep ⟨d, hd, W, T, hW, hL⟩ := ih (fun y hy => inside y (List.mem_cons_of_mem _ hy))
        obtain_dep ⟨e, he, W', T', hW', hx⟩ := (ra_order_limit_l K oa h x).mp (inside x (List.mem_cons_self ..))
        rcases oa.1.compare_eq_l k.1 hd he with same | hde | hed
        · subst e
          have e := (ra_order_value_unique_l K hW' hW).1
          exact ⟨d, hd, W, T, hW, fun y hy => (List.mem_cons.mp hy).elim
            (fun eq => eq ▸ (e ▸ hx)) (hL y)⟩
        · have inc := (ra_order_end_l K (oa.1.mem he) hde hW hW').1
          exact ⟨e, he, W', T', hW', fun y hy => (List.mem_cons.mp hy).elim
            (fun eq => eq ▸ hx) (fun hy => inc y (hL y hy))⟩
        · have inc := (ra_order_end_l K (oa.1.mem hd) hed hW' hW).1
          exact ⟨d, hd, W, T, hW, fun y hy => (List.mem_cons.mp hy).elim
            (fun eq => eq ▸ inc x hx) (hL y)⟩
    obtain_dep ⟨d, hd, W, T, hW, hL⟩ := cover [x, y, z] (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      exact ht.elim (fun e => e.symm ▸ (ra_order_end_l K oa.1 hb hV h).1 x hx)
        (fun ht => ht.elim (fun e => e.symm ▸ hy) (fun e => e.symm ▸ hz)))
    obtain_dep ⟨N, Q, step, inc⟩ := extend hd hW
    have wo := (ra_order_coherence_l K (oa.1.mem hd) hW).2.1
    obtain_dep ⟨D, hD, hn⟩ := (ra_micro_iff_l k).mp (ra_order_step_correct_l k wo step).1
    have input t ht := (hD t).mpr (Or.inl (hL t ht))
    exact inc v ((hn v).mpr (Or.inr (Or.inl
      ⟨f, x, y, z, input x (by simp), input y (by simp), input z (by simp), hval⟩)))
  · intro x hx v hcut
    obtain_dep ⟨b, hb, V, S, hV, hxV⟩ := (ra_order_limit_l K oa h x).mp hx
    obtain_dep ⟨W, T, step, inc⟩ := extend hb hV
    have wo := (ra_order_coherence_l K (oa.1.mem hb) hV).2.1
    obtain_dep ⟨D, hD, hw⟩ := (ra_micro_iff_l k).mp (ra_order_step_correct_l k wo step).1
    exact inc v ((hw v).mpr (Or.inr (Or.inr ⟨x, (hD x).mpr (Or.inl hxV), hcut⟩)))

end YesMetaZFC.SetTheory.InnerModel
