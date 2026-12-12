import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryStart
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryElementarity

/-! # 单测度历史的规范延长

追加超幂时使用前驱到新点的实际超幂图，追加极限时使用直极限的全部投影。
两种情形都保留原历史及其严格前缀。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 同时添入阶段、入腿和测度，保留原历史作为严格前缀。 -/
theorem dj_history_append_l (Z : M.Models ZF)
    {D X V α L Q G K U β l q g a b Y W d S P e : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X V α L Q G K U) (hβ : M.SuccessorOf β α)
    (p : Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) β l q g a)
    (stage : Dj_stage_d b Y W) (model : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) Y W d W S)
    (qs : ∀ i c, Rd_entry_d i c q ↔ Rd_entry_d i c Q ∨ i = α ∧ c = d)
    (ks : ∀ i x, Rd_entry_d i x a ↔ Rd_entry_d i x K ∨ i = α ∧ x = b)
    (gs : ∀ i j f, It_map_d g i j f ↔ It_finish_d α G P e i j f)
    (step : (∃ i x A B c R f, M.SuccessorOf α i ∧ Dj_at_d Q K U i x A B c R ∧
        Dj_succ_d x A B b Y W f ∧ Rd_entry_d i f P) ∨
      (M.IsLimitOrdinal α ∧ Dj_limit_succ_d α L Q G K b Y W P)) :
    ∃ u, Dj_history_d (ZF.modelsKP Z) D X V β l q g a u := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have no := KP.mem_irrefl_d k α
  have oa := h.diagram.order.ordinal
  obtain_dep ⟨u, uf, us⟩ := Structure.IsSequenceOfLength.exists_append (value := W) k I
    ⟨oa, h.measure_function, h.measure_domain⟩ p.relation.order.ordinal hβ
  have old {F F' z i x : M.Domain} (hi : M.mem i α)
      (s : ∀ i x, Rd_entry_d i x F' ↔ Rd_entry_d i x F ∨ i = α ∧ x = z) :
      Rd_entry_d i x F' ↔ Rd_entry_d i x F :=
    (s i x).trans ⟨fun t => t.elim id (fun t => (no (t.1 ▸ hi)).elim), Or.inl⟩
  have bound {i x Y W c R} (s : Dj_at_d q a u i x Y W c R) : M.mem i α ∨ i = α :=
    ((hβ i).mp ((p.index_domain i).mpr ⟨x, s.1⟩)).imp_right (Z.1.eq_of_same_members i α)
  have read {i x A B c R} (hi : M.mem i α) (s : Dj_at_d q a u i x A B c R) : Dj_at_d Q K U i x A B c R :=
    ⟨(old hi ks).mp s.1, (old hi us).mp s.2.1, (old hi qs).mp s.2.2.1, s.2.2.2⟩
  have tip {x A B c R} (s : Dj_at_d q a u α x A B c R) : x = b ∧ A = Y ∧ B = W ∧ c = d ∧ R = S := by
    have ex := p.index_function.2 α x b s.1 ((ks α b).mpr (.inr ⟨rfl, rfl⟩))
    have eb := uf.2.1.2 α B W s.2.1 ((us α W).mpr (.inr ⟨rfl, rfl⟩))
    have ec := p.relation.model_function.2 α c d s.2.2.1 ((qs α d).mpr (.inr ⟨rfl, rfl⟩))
    subst c
    obtain ⟨ey, er⟩ := smdl_unique_l I ((smdl0_iff_l k).mp s.2.2.2) model.2.1
    exact ⟨ex, ey, eb, rfl, er⟩
  have pref : Dj_prefix_d α l q g a u L Q G K U := by
    have ord i j : Rd_entry_d i j L ↔ M.mem i α ∧ M.mem j α ∧ Rd_entry_d i j l :=
      (dj_linear_order_read_l k h.diagram.order (fun i j hi hj => h.linear i hi j hj)).trans
        (and_congr_right fun hi => and_congr_right fun hj => ((dj_diagram_order_l k p).trans
          ((and_iff_right ((hβ i).mpr (.inl hi))).trans (and_iff_right ((hβ j).mpr (.inl hj))))).symm)
    have table {F F' z : M.Domain} (f : M.IsSetFunction I F) (dom : M.IsDomainOf I α F)
        (s : ∀ i x, Rd_entry_d i x F' ↔ Rd_entry_d i x F ∨ i = α ∧ x = z) : Dj_restr_d F' α F :=
      ⟨f.1, fun i x => ⟨fun ix => ⟨(dom i).mpr ⟨x, ix⟩, (s i x).mpr (.inl ix)⟩,
        fun ⟨hi, ix⟩ => (old hi s).mp ix⟩⟩
    refine ⟨h.diagram.order.relation, ord, table h.diagram.model_function h.diagram.model_domain qs,
      ⟨h.diagram.map_function.1, ?_⟩, table h.index_function h.index_domain ks, table h.measure_function h.measure_domain us⟩
    intro t f
    refine ⟨fun tf => ?_, fun ⟨ht, tf⟩ => ?_⟩
    · have ht := (h.diagram.map_domain t).mpr ⟨f, tf⟩
      obtain_dep ⟨i, j, tag⟩ := h.diagram.order.relation t ht
      obtain_dep ⟨s, pair, sf⟩ := (gs i j f).mpr (.inl ⟨t, tag, tf⟩)
      exact ⟨ht, kpair_unique_l M k.1 pair tag ▸ sf⟩
    · obtain_dep ⟨i, j, tag⟩ := h.diagram.order.relation t ht
      rcases (gs i j f).mp ⟨t, tag, tf⟩ with ⟨s, pair, sf⟩ | ⟨eq, _⟩
      · exact kpair_unique_l M k.1 pair tag ▸ sf
      · exact (no (eq ▸ (h.diagram.order.bound i j ⟨t, tag, ht⟩).2)).elim
  have legs i f : Rd_entry_d i f P → It_map_d g i α f := fun ip =>
    (gs i α f).mpr (.inr ⟨rfl, .inr ip⟩)
  have before i j f : It_map_d G i j f → It_map_d g i j f := fun ij => (gs i j f).mpr (.inl ij)
  refine ⟨u, p.relation, (fun i hi j hj => p.linear i j hi hj), p.index_function, p.index_domain, uf.2.1, uf.2.2,
    ?_, p.critical, ?_, ?_, ?_⟩
  · intro i x A B c R s
    rcases bound s with hi | rfl
    · exact h.stages i x A B c R (read hi s)
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := tip s
      exact ⟨stage, B, model⟩
  · intro i x A B c R zero s
    rcases bound s with hi | rfl
    · exact h.root i x A B c R zero (read hi s)
    · rcases step with ⟨j, _, _, _, _, _, _, hs, _⟩ | ⟨lim, _⟩
      · exact (zero j hs.predecessor_mem).elim
      · obtain_dep ⟨j, hj⟩ := lim.2.1
        exact (zero j hj).elim
  · intro i j x A B c R y A' B' c' R' ij si sj
    rcases bound sj with hj | rfl
    · obtain_dep ⟨f, jf, next⟩ := h.successor i j x A B c R y A' B' c' R' ij
        (read (oa.transitive j hj i ij.predecessor_mem) si) (read hj sj)
      exact ⟨f, before i j f jf, next⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := tip sj
      rcases step with ⟨j, w, C, E, t, T, f, sj, atj, next, jf⟩ | ⟨lim, _⟩
      · have eq : i = j := by
          rcases (ij j).mp sj.predecessor_mem with ji | eq
          · rcases (sj i).mp ij.predecessor_mem with ij' | eq
            · exact (KP.mem_irrefl_d k i ((oa.mem ij.predecessor_mem).transitive j ji i ij')).elim
            · exact Z.1.eq_of_same_members i j eq
          · exact (Z.1.eq_of_same_members j i eq).symm
        subst j
        have si' := read ij.predecessor_mem si
        have ex := h.index_function.2 i x w si'.1 atj.1
        have eB := h.measure_function.2 i B E si'.2.1 atj.2.1
        have ec := h.diagram.model_function.2 i c t si'.2.2.1 atj.2.2.1
        subst c
        have eA := (smdl_unique_l I ((smdl0_iff_l k).mp si'.2.2.2) ((smdl0_iff_l k).mp atj.2.2.2)).1
        subst w C E
        exact ⟨f, legs i f jf, next⟩
      · exact (it_successor_not_limit_l Z.1 (oa.mem ij.predecessor_mem) ij lim).elim
  · intro j x A B c R lim s
    rcases bound s with hj | rfl
    · obtain_dep ⟨T, C, F, J, H, C₀, pr, next, ls⟩ := h.limit j x A B c R lim (read hj s)
      obtain_dep ⟨T', C', F', J', H', pr'⟩ := dj_prefix_exists_l Z j l q g a u
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := pr.unique_l k (pref.factor_l k pr' (oa.transitive j hj))
      exact ⟨T, C, F, J, H, C₀, pr', next, fun i f => (ls i f).trans (and_congr_right fun hi =>
        (pref.map_l k p.relation.map_domain).trans ((and_iff_right (oa.transitive j hj i hi)).trans (and_iff_right hj)))⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := tip s
      rcases step with ⟨i, _, _, _, _, _, _, hs, _⟩ | ⟨_, next⟩
      · exact (it_successor_not_limit_l Z.1 (oa.mem hs.predecessor_mem) hs lim).elim
      · refine ⟨L, Q, G, K, U, P, pref, next, fun i f => ⟨fun ip => ?_, fun ⟨hi, hf⟩ => ?_⟩⟩
        · obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, proj, _, _⟩ := next
          exact ⟨(proj.2.2.1 i).mpr ⟨f, ip⟩, legs i f ip⟩
        · rcases (gs i j f).mp hf with old | ⟨_, ⟨eq, _⟩ | ip⟩
          · exact (no (h.diagram.order.bound i j (h.diagram.map_bound_l old)).2).elim
          · exact (no (eq ▸ hi)).elim
          · exact ip

/-- 将成功的规范超幂及其全部入腿写入实际历史。 -/
theorem dj_history_successor_l (Z : M.Models ZF)
    {D X V α L Q G K U ξ a A B c R b Y W e : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X V α L Q G K U)
    (hs : M.SuccessorOf α ξ) (s : Dj_at_d Q K U ξ a A B c R) (next : Dj_succ_d a A B b Y W e) :
    ∃ β l q g k u, M.SuccessorOf β α ∧ Dj_history_d (ZF.modelsKP Z) D X V β l q g k u ∧
      Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) β l q g k := by
  obtain_dep ⟨src, J, model⟩ := h.stages ξ a A B c R s
  obtain_dep ⟨β, l, q, g, k, P, d, S, j, hβ, chart, st, dst, last, qs, ks, gs⟩ :=
    dj_diagram_successor_l Z (h.elementary_l Z) hs s.1 s.2.2.1 model src next
  obtain_dep ⟨u, out⟩ := dj_history_append_l Z h hβ chart st dst qs ks gs
    (.inl ⟨ξ, a, A, B, c, R, e, hs, s, next, last⟩)
  exact ⟨β, l, q, g, k, u, hβ, out, chart⟩

/-- 将成功的规范直极限及其全部投影写入实际历史。 -/
theorem dj_history_limit_l (Z : M.Models ZF)
    {D X V α L Q G K U b Y W P : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X V α L Q G K U)
    (lim : M.IsLimitOrdinal α) (next : Dj_limit_succ_d α L Q G K b Y W P) :
    ∃ β l q g k u, M.SuccessorOf β α ∧ Dj_history_d (ZF.modelsKP Z) D X V β l q g k u ∧
      Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) β l q g k := by
  obtain_dep ⟨β, l, q, g, k, d, S, e, hβ, chart, st, dst, qs, ks, gs⟩ :=
    dj_diagram_limit_l Z (h.elementary_l Z) lim next
  obtain_dep ⟨u, out⟩ := dj_history_append_l Z h hβ chart st dst qs ks gs (.inr ⟨lim, next⟩)
  exact ⟨β, l, q, g, k, u, hβ, out, chart⟩

end YesMetaZFC.SetTheory.InnerModel
