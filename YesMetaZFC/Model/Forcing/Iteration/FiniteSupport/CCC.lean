import YesMetaZFC.Model.Forcing.Iteration.FiniteSupport.Tail
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_CCCSyntax
/-! # 有限尾支撑反链计数的内部归纳公式 -/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_bounded_ccc_d / row_bounded_ccc_m (δ F H P V ω k) in M using I :=
  ⟪∀ α B R A, α ∈ δ → entry_sat_l(α, B, F) → entry_sat_l(α, R, H) → antichain_sat_l(P, V, P, A) →
    (∀ p ∈ A, row_tail_bound_sat_l(α, p, k)) → Formula.satisfies_cardinalLessOrEqual_iff(A, ω)⟫


end YesMetaZFC.Model.Forcing.Internal
end _merged_0_CCCSyntax

section _merged_1_CCCBound
/-! # 有限尾支撑反链的可数性

对尾支撑大小界归纳，且同时量化所有早期前缀。先取可数个前缀预稠密代表；
其支撑并可数。其余反链元素必须与某代表共享一个尾坐标，否则尾部合并使之
相容。把该坐标移入更长前缀，尾大小界降一，再用可数覆盖收尾。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

theorem row_bounded_ccc_l (hZFC : M.Models ZFC) {γ F H e ω δ P V}
    (h : Row_system_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) γ F H e)
    (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ)
    (hS : Row_system_supp_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) false ω F)
    (hP : Entry_d M δ P F) (hV : Entry_d M δ V H)
    (hc : ∀ α B R, M.mem α δ → Entry_d M α B F → Entry_d M α R H →
      Ccc_d M (kpair_interpretation_l M hZFC.1
        (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R B) :
    ∀ n, M.mem n ω → Row_bounded_ccc_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ F H P V ω n := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  let ρ : Env M 6 := (((((⟨fun _ => δ, fun _ => δ⟩ : Env M 1).push F).push H).push P).push V).push ω
  let φ : UnarySchema 6 := {
    code := closedₛ row_bounded_ccc_m (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφ n : φ.denote ρ n ↔ Row_bounded_ccc_d I δ F H P V ω n := readₛ row_bounded_ccc_sat_l I hZF.1 _ _ _ _ _ _ _ _
  apply hω.induction (fun n => Row_bounded_ccc_d I δ F H P V ω n)
  · obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φ ρ ω
    exact ⟨D, fun n => (hD n).trans (and_congr_right fun _ => hφ n)⟩
  · intro n hn α B R A hα hB hR ha hb
    have link := h.links α δ B R P V hB hR hP hV (hδ.1.transitive.memberSubset hα)
    have mem p (hp : M.mem p A) : M.mem p B := by
      have hr := (h.stages δ P V hP hV).rows p (ha.1 p hp).1
      obtain_dep ⟨D, hD, f, hf⟩ := hb p hp
      have dom i s (his : Entry_d M i s p) : M.mem i α := by
        classical
        by_cases hi : M.mem i α
        · exact hi
        · obtain_dep ⟨j, hj, _⟩ := hf.1.2.2 i ((hD i).mpr ⟨⟨s, his⟩, hi⟩)
          exact False.elim (hn j hj)
      obtain_dep ⟨q, hq, hqp⟩ := link.restrict p (ha.1 p hp).1
      have he := hqp.eq hZF.1 ⟨hr.graph, fun i s => ⟨fun his => ⟨dom i s his, his⟩, And.right⟩⟩
      exact he ▸ hq
    apply hc α B R hα hB hR A
    refine ⟨fun p hp => ⟨mem p hp, fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) B (he ▸ mem p hp)⟩,
      fun p q hp hq hpq => ha.2 p q hp hq ?_⟩
    obtain_dep ⟨r, hrp, hrq⟩ := hpq
    have hr := link.mem r hrp.1
    exact ⟨r, ⟨hr, fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) P (he ▸ hr),
      (link.order r p hrp.1 (mem p hp)).mpr hrp.2.2⟩, (link.order r q hrp.1 (mem q hq)).mpr hrq⟩
  · intro n _ ih s hs α B R A hα hB hR ha hb
    have link := h.links α δ B R P V hB hR hP hV (hδ.1.transitive.memberSubset hα)
    let η : Env M 1 := ⟨fun _ => α, fun _ => α⟩
    let ψ : BinarySchema 1 := { code := closedₛ Formula.isRestriction kpair_convention_l .newest (.bound 1) (.bound 2) }
    have hψ p a : ψ.denote η p a ↔ M.IsRestrictionOf I a p α := readₛ Formula.satisfies_isRestriction_iff I _ _ _ _
    obtain_dep ⟨K, hK, hk⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I ψ η (source := A) (target := B)
      (fun p hp => by
        obtain_dep ⟨a, _, hap⟩ := link.restrict p (ha.1 p hp).1
        exact ⟨a, (hψ p a).mpr hap⟩)
      (fun p _ a b ha hb => ((hψ p a).mp ha).eq hZF.1 ((hψ p b).mp hb))
      (fun p a hp hap => by
        obtain_dep ⟨b, hb, hbp⟩ := link.restrict p (ha.1 p hp).1
        exact (hbp.eq hZF.1 ((hψ p a).mp hap)) ▸ hb)
    obtain_dep ⟨J, hjA, hjω, hcover⟩ := ccc_family_l (h.stages α B R hB hR).order hZFC (hc α B R hα hB hR) hK
      (fun p a hpa he => KP.mem_irrefl_d (ZF.modelsKP hZF) B (he ▸ hK.output_mem_of_pairMember hpa))
    obtain_dep ⟨C, hC, hcω⟩ := row_countable_coords_l hZFC hω hjω (fun p hp => by
      obtain_dep ⟨D, hD, hd⟩ := hS δ P hP p (ha.1 p (hjA p hp)).1
      exact ⟨D, hD, ZF.finite_countable_l I hZF hω hd⟩)
    obtain_dep ⟨Y, hY⟩ := KP.difference_exists_d (ZF.modelsKP hZF) J A
    let χ : BinarySchema 1 := {
      code := closedₛ .conj (.existsE (entry_m (.bound 2) .newest (.bound 1)))
        (.neg (.mem (.bound 1) (.bound 2))) }
    have hχ i q : χ.denote η i q ↔ (∃ t, Entry_d M i t q) ∧ ¬ M.mem i α := by
      simp only [schema_eval, χ, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
        entry_sat_l M hZF.1, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
      rfl
    have hyω : M.CardinalLessOrEqual I Y ω := by
      apply ZFC.countable_cover_l I hZFC hω χ η hcω
      · intro i hi D hD
        classical
        by_cases hiα : M.mem i α
        · exact ZF.exists_inclusionInjection hZF I (fun q hq =>
            False.elim (((hχ i q).mp ((hD q).mp hq).2).2 hiα))
        · obtain_dep ⟨p, hp, t, hpt⟩ := (hC i).mp hi
          have hiδ := (h.stages δ P V hP hV).rows p (ha.1 p (hjA p hp)).1 |>.domain i t hpt
          obtain_dep ⟨β, hβ, hiβ⟩ := hδ.2.2 i hiδ
          have hαβ : M.MemberSubset α β := by
            rcases hδ.1.wellOrder.linear.compare α hα β hβ with he | he | he
            · exact fun j hj => (he j).mp hj
            · exact (hδ.1.mem hβ).transitive.memberSubset he
            · exact False.elim (hiα ((hδ.1.mem hα).transitive β he i hiβ))
          have hβγ := h.conditions.1.transitive δ ((h.conditions.2.2 δ).mpr ⟨P, hP⟩) β hβ
          obtain_dep ⟨E, hE⟩ := (h.conditions.2.2 β).mp hβγ
          obtain_dep ⟨W, hW⟩ := (h.relations.2.2 β).mp hβγ
          have sub q (hq : M.mem q D) := ((hY q).mp ((hD q).mp hq).1).1
          exact ih β E W D hβ hE hW ⟨fun q hq => ha.1 q (sub q hq),
            fun q r hq hr hqr => ha.2 q r (sub q hq) (sub r hr) hqr⟩
            (fun q hq => row_tail_delete_l hZF hs hαβ hiβ hiα
              ((hχ i q).mp ((hD q).mp hq).2).1 (hb q (sub q hq)))
      · intro q hq
        obtain_dep ⟨hqA, hqJ⟩ := (hY q).mp hq
        obtain_dep ⟨p, a, b, hpJ, hqa, hpb, hab⟩ := hcover q hqA
        classical
        apply Classical.byContradiction
        intro hn
        have hd : Row_disjoint_d α q p := by
          intro i t v hqt hpv
          by_cases hi : M.mem i α
          · exact hi
          · exact False.elim (hn ⟨i, (hC i).mpr ⟨p, hpJ, v, hpv⟩, (hχ i q).mpr ⟨⟨t, hqt⟩, hi⟩⟩)
        have he := ha.2 q p hqA (hjA p hpJ) (row_amalgam_l hZF h hω hS hB hR hP hV
          (ha.1 q hqA).1 (ha.1 p (hjA p hpJ)).1 (hδ.1.transitive.memberSubset hα) hd
          ⟨a, b, (hψ q a).mp ((hk q a).mp hqa).2, (hψ p b).mp ((hk p b).mp hpb).2, hab⟩)
        exact hqJ (he ▸ hpJ)
    apply ZF.countable_union_two_l I hZF hω hjω hyω
    intro p
    rw [hY p]
    classical
    exact ⟨fun hp => (Classical.em (M.mem p J)).elim Or.inl (fun hn => Or.inr ⟨hp, hn⟩),
      fun hp => hp.elim (hjA p) And.left⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_CCCBound

section _merged_2_CCC
/-! # 有限支撑极限的 CCC 保持

极限阶段之前的每个偏序满足 CCC，则极限也满足 CCC。证明对全部内部有限大小
界作可数覆盖，不假定索引的外部共尾性，也不强化到 Knaster 条件。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

/-- 实际有限支撑阶段系统在非零极限指标处保存 CCC。 -/
theorem row_stage_ccc_l (hZFC : M.Models ZFC) {γ F H e ω δ P V}
    (h : Row_system_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) γ F H e)
    (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ)
    (hS : Row_system_supp_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) false ω F)
    (hP : Entry_d M δ P F) (hV : Entry_d M δ V H)
    (hc : ∀ α B R, M.mem α δ → Entry_d M α B F → Entry_d M α R H →
      Ccc_d M (kpair_interpretation_l M hZFC.1
        (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R B) :
    Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω P V P := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain ⟨α, hα⟩ := hδ.2.1
  have hαγ := h.conditions.1.transitive δ ((h.conditions.2.2 δ).mpr ⟨P, hP⟩) α hα
  obtain_dep ⟨B, hB⟩ := (h.conditions.2.2 α).mp hαγ
  obtain_dep ⟨R, hR⟩ := (h.relations.2.2 α).mp hαγ
  intro A ha
  let ρ : Env M 1 := ⟨fun _ => α, fun _ => α⟩
  let φ : BinarySchema 1 := { code := closedₛ row_tail_bound_m (.bound 2) .newest (.bound 1) }
  have hφ n p : φ.denote ρ n p ↔ Row_tail_bound_d I α p n := readₛ row_tail_bound_sat_l I hZF.1 _ _ _ _
  obtain_dep ⟨f, hf⟩ := ZF.exists_identityBijection hZF I ω
  apply ZFC.countable_cover_l I hZFC hω φ ρ ⟨f, hf.1⟩
  · intro n hn D hD
    apply row_bounded_ccc_l hZFC h hω hδ hS hP hV hc n hn α B R D hα hB hR
      ⟨fun p hp => ha.1 p ((hD p).mp hp).1,
        fun p q hp hq hpq => ha.2 p q ((hD p).mp hp).1 ((hD q).mp hq).1 hpq⟩
    exact fun p hp => (hφ n p).mp ((hD p).mp hp).2
  · intro p hp
    obtain_dep ⟨D, hD, n, hn, f, hf⟩ := hS δ P hP p (ha.1 p hp).1
    obtain_dep ⟨T, hT⟩ := row_tail_exists_l hZF α p
    obtain_dep ⟨g, hg⟩ := ZF.exists_inclusionInjection hZF I
      (show M.MemberSubset T D from fun i hi => (hD i).mpr ((hT i).mp hi).1)
    exact ⟨n, hn, (hφ n p).mpr ⟨T, hT, ZF.exists_compositionInjection hZF I hg hf⟩⟩

/-- 统一有限支撑极限构造直接消费全部旧阶段的 CCC 证书。 -/
theorem row_limit_ccc_l (hZFC : M.Models ZFC) {δ F H e ω D V}
    (h : Row_system_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ F H e)
    (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ)
    (hS : Row_system_supp_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) false ω F)
    (hl : Row_limit_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) false ω δ F H δ D V)
    (hc : ∀ α B R, Entry_d M α B F → Entry_d M α R H →
      Ccc_d M (kpair_interpretation_l M hZFC.1
        (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R B) :
    Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω D V D := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨σ, P, W, hs, ht, he⟩ := row_limit_l hZF h hω false hS
  obtain_dep ⟨hσ, hP, hW⟩ := row_limit_unique_l I hZF.1 hs hl
  subst σ
  subst P
  subst W
  obtain ⟨μ, hμ⟩ := KP.exists_successor (ZF.modelsKP hZF) δ
  obtain_dep ⟨F', H', h', hF', hH', hS'⟩ := row_system_extend_l (ZF.modelsKP hZF) h hμ ht
    (fun α B R hB hR => (he α B R hB hR).1)
  apply row_stage_ccc_l hZFC h' hω hδ
    (hS' I false ω hS (fun p hp => ((hl.conditions p).mp hp).2.1))
    ((hF' δ D).mpr (Or.inr ⟨rfl, rfl⟩)) ((hH' δ V).mpr (Or.inr ⟨rfl, rfl⟩))
  intro α B R hα hB hR
  have old {X J K} (hj : ∀ i p, Entry_d M i p J ↔ Entry_d M i p K ∨ (i = δ ∧ p = X))
      {a} (ha : Entry_d M α a J) : Entry_d M α a K := by
    rcases (hj α a).mp ha with ha | ⟨he, _⟩
    · exact ha
    · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP hZF) δ (he ▸ hα))
  exact hc α B R (old hF' hB) (old hH' hR)

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_CCC
