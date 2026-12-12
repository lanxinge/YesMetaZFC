import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHistory

/-! # 宏层前缀在闭包内的集合化

后继只追加一行。极限处的旧历史已在极限层内，由谓词迹和有界历史检查
从该层分离出完整前缀。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem ra_index_mem_l (K : M.Models KPi) {A a Y C : M.Domain}
    (oa : M.IsOrdinal a) (hy : Ja_value_d A a Y) (hYC : M.mem Y C)
    (hc : M.TransitiveSet C) (closed : Rd_closed_d C) : M.mem a C := by
  let h := (KPi.models_iff_l.mp K).1
  have ty := ja_value_trans_l K hy
  let φ : Delta0UnarySchema 0 := { code := closedₛ KP.ord0_m .newest, delta0 := deltaₛ KP.ord0_delta_l _ }
  obtain_dep ⟨D, hDC, hD⟩ := rd_bounded_filter_l h closed hc hYC ty φ (jh_env_l a) (fun i => i.elim0)
  have spec t : M.mem t D ↔ M.mem t Y ∧ M.IsOrdinal t :=
    (hD t).trans (and_congr_right fun _ => readₛ KP.ord0_sat_l h _ _)
  have od := KP.ordinal_of_transitive_l h (A := D) (fun t ht z hz =>
    (spec z).mpr ⟨ty t ((spec t).mp ht).1 z hz, ((spec t).mp ht).2.mem hz⟩) (fun t ht => ((spec t).mp ht).2)
  have sub : M.MemberSubset a D := fun t ht => (spec t).mpr ⟨ja_value_ordinals_l K oa hy t ht, oa.mem ht⟩
  rcases KP.ordinal_trichotomy_l h oa od with e | haD | hDa
  · exact e.symm ▸ hDC
  · balance [hc]
  · exact (KP.mem_irrefl_d h D (sub D hDa)).elim

section
variable (h : M.Models KP)

private set_predicate Ra_seen_d / ra_seen_m (B a Y p) in M using h, h.1 :=
  ⟪∃ i ∈ a, ∃ U ∈ Y, kpair0_sat_l(p, i, U) ∧ ∃ G ∈ Y, Ra_history_d(B, i, U, G)⟫

set_predicate Ra_closed_fields_d / ra_closed_m (A C) in M using h :=
  ⟪rd_closed_sat_l(C) ∧ ∀ x ∈ C, ∃ y ∈ C, Ra_cut_d(A, x, y)⟫

private set_predicate Ra_local_ind_d / ra_local_ind_m (A a) in M using h, h.1 :=
  ⟪KP.ord0_sat_l(a) → ∀ Y C, Ja_value_d(A, a, Y) → Y ∈ C → Formula.satisfies_isTransitive_iff(C) →
    Ra_closed_fields_d(A, C) → ∃ F ∈ C, Ra_history_d(A, a, Y, F)⟫

end

theorem ra_closed_sem_l (h : M.Models KP) {n} (ρ : Env M n) (A C : Term n) :
    Formula.satisfies ρ (ra_closed_m A C) ↔ Ra_closed_d (A.eval ρ) (C.eval ρ) := by
  rw [ra_closed_sat_l h]
  constructor
  · rintro ⟨hr, hc⟩
    exact ⟨hr, fun x hx y hy => by
      obtain_dep ⟨z, hz, hc⟩ := hc x hx
      exact ra_cut_unique_l h.1 hc hy ▸ hz⟩
  · intro hc
    refine ⟨hc.1, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := ra_cut_exists_l h (A.eval ρ) x
    exact ⟨y, hc.2 x hx y hy, hy⟩

private theorem ra_local_sat_l (h : M.Models KP) {n} (ρ : Env M n) (A a : Term n) :
    Formula.satisfies ρ (ra_local_ind_m A a) ↔
      (M.IsOrdinal (a.eval ρ) → ∀ Y C, Ja_value_d (A.eval ρ) (a.eval ρ) Y → M.mem Y C →
        M.TransitiveSet C → Ra_closed_d (A.eval ρ) C → ∃ F, M.mem F C ∧ Ra_history_d (A.eval ρ) (a.eval ρ) Y F) := by
  simp only [ra_local_ind_m, Formula.satisfies_imp_iff, KP.ord0_sat_l h, Formula.satisfies_forall_iff,
    ja_value_sat_l, Formula.satisfies_mem_iff, Formula.satisfies_isTransitive_iff, ra_closed_sem_l h,
    Formula.satisfies_existsMem_iff, ra_history_sat_l h, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

private theorem ra_local_limit_l (Z : M.Models ZF) {A a Y C : M.Domain}
    (oa : M.IsOrdinal a) (hy : Ja_value_d A a Y) (hYC : M.mem Y C) (hc : M.TransitiveSet C)
    (closed : Ra_closed_d A C)
    (prev : ∀ i, M.mem i a → ∀ U, Ja_value_d A i U → ∃ G, M.mem G Y ∧ Ra_history_d A i U G) :
    ∃ F, M.mem F C ∧ Ra_history_d A a Y F := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have ty := ja_value_trans_l K hy
  have aY := ja_value_ordinals_l K oa hy
  have aC := ra_index_mem_l K oa hy hYC hc closed.1
  obtain ⟨B, hb⟩ := ra_cut_exists_l h A Y
  have bC := closed.2 Y hYC B hb
  have same t (ht : M.mem t Y) : M.mem t A ↔ M.mem t B :=
    (((ra_cut_iff_l.mp hb) t).trans (and_iff_right ht)).symm
  let ρ : Env M 3 := ⟨Fin.cases B (Fin.cases a (fun _ => Y)), fun _ => Y⟩
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ ra_seen_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (ra_history_delta_l ..)))) }
  have sat p : φ.toUnarySchema.denote ρ p ↔ Ra_seen_d B a Y p := by
    simp only [schema_eval, φ, ra_seen_sat_l h]; rfl
  obtain_dep ⟨F, hFC, hF⟩ := rd_bounded_filter_l h closed.1 hc hYC ty φ ρ
    (Fin.cases ⟨bC, fun x hx => (hb.1 x hx).1⟩ (Fin.cases ⟨aC, aY⟩ (fun _ => ⟨hYC, fun _ ht => ht⟩)))
  have read p : M.mem p F ↔ M.mem p Y ∧ Ra_seen_d B a Y p :=
    (hF p).trans (and_congr_right fun _ => sat p)
  have entry i U : Rd_entry_d i U F ↔ M.mem i a ∧ Ja_value_d A i U := by
    constructor
    · rintro ⟨p, hp, hpf⟩
      obtain_dep ⟨_, j, hj, V, hVY, hv, G, _, hg⟩ := (read p).mp hpf
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hv
      exact ⟨hj, ja_value_congr_l K (oa.mem hj) (ra_history_sound_l Z hg).1
        (fun t ht => (same t (ty U hVY t ht)).symm)⟩
    · rintro ⟨hi, hu⟩
      have hUY := ja_value_mem_l K hi hu hy
      obtain_dep ⟨G, hG, hGh⟩ := prev i hi U hu
      obtain ⟨p, hp⟩ := (kp_pair_l h).total i U
      have hpY := (ja_value_closed_l K oa hy).1 .opair i U i (aY i hi) hUY (aY i hi) p (rd_opair_value_l h.1 hp)
      exact ⟨p, hp, (read p).mpr ⟨hpY, i, hi, U, hUY, hp, G, hG,
        ra_history_congr_l Z hGh (fun t ht => same t (ty U hUY t ht))⟩⟩
  have fn : Fn0_d a Y F := by
    refine ⟨fun p hp => ?_, fun i hi => ?_, fun i _ U _ V _ hu hv => ?_⟩
    · obtain_dep ⟨_, i, hi, U, hUY, hp', _⟩ := (read p).mp hp
      exact ⟨i, hi, U, hUY, hp'⟩
    · obtain ⟨U, hu⟩ := ja_value_exists_l K A i
      exact ⟨U, ja_value_mem_l K hi hu hy, (entry i U).mpr ⟨hi, hu⟩⟩
    · exact ja_value_unique_l K ((entry i U).mp hu).2 ((entry i V).mp hv).2
  exact ⟨F, hFC, ra_history_intro_l Z oa fn (fun i U hi => ((entry i U).mp hi).2) hy⟩

private theorem ra_local_successor_l (Z : M.Models ZF) {A a b Y U C G : M.Domain}
    (oa : M.IsOrdinal a) (hs : M.SuccessorOf a b) (hy : Ja_value_d A a Y) (hu : Ja_value_d A b U)
    (hYC : M.mem Y C) (hc : M.TransitiveSet C) (closed : Rd_closed_d C)
    (hGC : M.mem G C) (hg : Ra_history_d A b U G) : ∃ F, M.mem F C ∧ Ra_history_d A a Y F := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have hUY := ja_value_mem_l K hs.predecessor_mem hu hy
  have bY := ja_value_ordinals_l K oa hy b hs.predecessor_mem
  obtain ⟨p, hp⟩ := (kp_pair_l h).total b U
  have bC := hc Y hYC b bY
  have hUC := hc Y hYC U hUY
  have hpC := closed .opair b U b bC hUC bC p (rd_opair_value_l h.1 hp)
  obtain_dep ⟨F, hFC, hF⟩ := rd_insert_closed_l h closed hGC hpC
  have prev := (ra_history_sound_l Z hg).2
  have entry i W : Rd_entry_d i W F ↔ M.mem i a ∧ Ja_value_d A i W := by
    rw [rd_entry_insert_l hF hp]
    constructor
    · rintro (h | ⟨rfl, rfl⟩)
      · exact ⟨(hs i).mpr (Or.inl (hg.2.1.bound_l h).1), prev i W h⟩
      · exact ⟨hs.predecessor_mem, hu⟩
    · rintro ⟨hi, hw⟩
      rcases (hs i).mp hi with h | e
      · obtain_dep ⟨V, _, hv⟩ := hg.2.1.2.1 i h
        exact Or.inl (ja_value_unique_l K (prev i V hv) hw ▸ hv)
      · have e' := h.1.eq_of_same_members i b e; subst i
        exact Or.inr ⟨rfl, ja_value_unique_l K hw hu⟩
  have fn : Fn0_d a Y F := by
    refine ⟨fun q hq => ?_, fun i hi => ?_, fun i _ U _ V _ hu hv => ?_⟩
    · rcases (hF q).mp hq with hG | rfl
      · obtain_dep ⟨i, hi, V, _, hp⟩ := hg.2.1.1 q hG
        have e := (entry i V).mp ⟨q, hp, hq⟩
        exact ⟨i, e.1, V, ja_value_mem_l K e.1 e.2 hy, hp⟩
      · exact ⟨b, hs.predecessor_mem, U, hUY, hp⟩
    · obtain ⟨U, hu⟩ := ja_value_exists_l K A i
      exact ⟨U, ja_value_mem_l K hi hu hy, (entry i U).mpr ⟨hi, hu⟩⟩
    · exact ja_value_unique_l K ((entry i U).mp hu).2 ((entry i V).mp hv).2
  exact ⟨F, hFC, ra_history_intro_l Z oa fn (fun i U hi => ((entry i U).mp hi).2) hy⟩

/-- 只要载体包含该层，完整宏观前缀已经属于这个载体。 -/
theorem ra_history_local_l (Z : M.Models ZF) {A a Y C : M.Domain} (oa : M.IsOrdinal a)
    (hy : Ja_value_d A a Y) (hYC : M.mem Y C) (hc : M.TransitiveSet C) (closed : Ra_closed_d A C) :
    ∃ F, M.mem F C ∧ Ra_history_d A a Y F := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  let φ : UnarySchema 1 := { code := closedₛ ra_local_ind_m (.bound 1) .newest }
  have sat i : φ.denote ρ i ↔ (M.IsOrdinal i → ∀ Y C, Ja_value_d A i Y → M.mem Y C →
      M.TransitiveSet C → Ra_closed_d A C → ∃ F, M.mem F C ∧ Ra_history_d A i Y F) := by
    simp only [schema_read, φ, ra_local_sat_l h]
    rfl
  apply (sat a).mp ((KPi.models_iff_l.mp K).2 φ ρ ?_ a) oa Y C hy hYC hc closed
  intro a ih
  apply (sat a).mpr
  intro oa Y C hy hYC hc closed
  rcases oa.classify h.1 with he | ⟨b, ob, hs⟩ | hl
  · have empty := ja_zero_l K he hy
    have fn : Fn0_d a Y Y := ⟨fun p hp => (empty p hp).elim, fun i hi => (he i hi).elim,
      fun i hi => (he i hi).elim⟩
    exact ⟨Y, hYC, ra_history_intro_l Z oa fn (fun i _ hi => (he i (fn.bound_l hi).1).elim) hy⟩
  · obtain ⟨U, hu⟩ := ja_value_exists_l K A b
    have hUC := hc Y hYC U (ja_value_mem_l K hs.predecessor_mem hu hy)
    obtain_dep ⟨G, hGC, hg⟩ := (sat b).mp (ih b hs.predecessor_mem) ob U C hu hUC hc closed
    balance [ra_local_successor_l, closed.1]
  · exact ra_local_limit_l Z oa hy hYC hc closed (fun i hi U hu =>
      (sat i).mp (ih i hi) (oa.mem hi) U Y hu (ja_value_mem_l K hi hu hy)
        (ja_value_trans_l K hy) (ja_value_closed_l K oa hy))

end YesMetaZFC.SetTheory.InnerModel
