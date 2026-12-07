import YesMetaZFC.Model.Forcing.Iteration.Closed.Interval
import YesMetaZFC.Model.Forcing.Iteration.Stage.System
import YesMetaZFC.Model.SetTheory.ClassChoice
import YesMetaZFC.SetTheory.Card.Cofinality.Composition
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.Forcing.Iteration.Fusion.Basic

section _merged_0_Thread
/-! # 极限下降链的实际下界前缀序列

状态是在指定共尾阶段压住原下降链全部投影的条件。较短闭区间逐次延长它，
类上带指标依赖选择生成模型内部函数图，每次精确保留原有前缀。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_cl_at_d / row_cl_at_m (F G f A i q) in M using I :=
  ⟪∃ α B R, entry_sat_l(i, α, A) ∧ entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, G) ∧ q ∈ B ∧
    row_chain_lower_sat_l(α, R, f, q)⟫


variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

theorem row_cl_thread_l {ω δ F G b β D V f A α B R p}
    (hω : M.IsOmega ω) (h : Row_system_d I δ F G b) (hD : Entry_d M β D F) (hV : Entry_d M β V G)
    (hf : Chain_d I D V D ω f) (hA : M.IsCofinalOrdinalSequence I A ω β)
    (hPast : ∀ ξ, M.mem ξ β → Row_cl_stage_d I ω F G ξ)
    (hB : Entry_d M α B F) (hR : Entry_d M α R G) (hp : M.mem p B)
    (hpf : Row_chain_lower_d I α R f p)
    (ha : ∀ i ξ, Entry_d M i ξ A → M.MemberSubset α ξ) :
    ∃ X Q q₀, M.IsSetFunctionFromTo I Q ω X ∧ Entry_d M b q₀ Q ∧ M.IsRestrictionOf I p q₀ α ∧
      (∀ i q, Entry_d M i q Q → Row_cl_at_d I F G f A i q) ∧
      ∀ i j q r ξ, M.SuccessorOf j i → Entry_d M i q Q → Entry_d M j r Q → Entry_d M i ξ A →
        M.IsRestrictionOf I q r ξ := by
  have hAF := hA.isSetFunctionFromTo
  have hβδ := (h.conditions.2.2 β).mpr ⟨D, hD⟩
  have idx {i ξ} (hi : Entry_d M i ξ A) : M.mem ξ δ :=
    h.conditions.1.transitive β hβδ ξ (hAF.output_mem_of_pairMember hi)
  obtain_dep ⟨o, ho, hoω⟩ := hω.1.1
  have hob := hZFC.1.eq_of_same_members o b (fun x => iff_of_false (ho x) (h.empty x))
  have hbω := hob ▸ hoω
  obtain_dep ⟨ξ₀, hξ₀β, hξ₀⟩ := hAF.2.2 b hbω
  obtain ⟨B₀, hB₀⟩ := (h.conditions.2.2 ξ₀).mp (idx hξ₀)
  obtain ⟨R₀, hR₀⟩ := (h.relations.2.2 ξ₀).mp (idx hξ₀)
  obtain_dep ⟨q₀, hq₀, hpq₀, hq₀f⟩ := row_cl_project_l hZF (ha b ξ₀ hξ₀)
    (h.links ξ₀ β B₀ R₀ D V hB₀ hR₀ hD hV (hA.1.1.transitive.memberSubset hξ₀β))
    (hPast ξ₀ hξ₀β α B R B₀ R₀ (ha b ξ₀ hξ₀) hB hR hB₀ hR₀) hf hp hpf
  let ρ : Env M 4 := (((⟨fun _ => F, fun _ => F⟩ : Env M 1).push G).push f).push A
  let θ : BinarySchema 4 := { code := closedₛ row_cl_at_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let φ : UnarySchema 6 := {
    code := closedₛ .existsE (.conj (entry_m (.bound 3) .newest (.bound 4))
      (Formula.isRestriction kpair_convention_l (.bound 2) (.bound 1) .newest)) }
  have hθ i q : θ.denote ρ i q ↔ Row_cl_at_d I F G f A i q := readₛ row_cl_at_sat_l I hZFC.1 _ _ _ _ _ _ _
  have hφ i q r : φ.denote ((ρ.push i).push q) r ↔ ∃ ξ, Entry_d M i ξ A ∧ M.IsRestrictionOf I q r ξ := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      entry_sat_l M hZFC.1, Formula.satisfies_isRestriction_iff I]
    rfl
  obtain_dep ⟨X, Q, hQ, hz, hv, hs⟩ := ZFC.class_indexed_choice_l I hZFC θ φ ρ hω h.empty
    ((hθ b q₀).mpr ⟨ξ₀, B₀, R₀, hξ₀, hB₀, hR₀, hq₀, hq₀f⟩) (by
      intro i j q hi hij hq
      obtain_dep ⟨ξ, B', R', hiξ, hB', hR', hqB, hqf⟩ := (hθ i q).mp hq
      obtain_dep ⟨j', hij', hj'⟩ := hω.1.2 i hi
      have hj : M.mem j ω := Structure.SuccessorOf.eq hZFC.1 hij' hij ▸ hj'
      obtain_dep ⟨ζ, hζβ, hjζ⟩ := hAF.2.2 j hj
      obtain_dep ⟨C, hC⟩ := (h.conditions.2.2 ζ).mp (idx hjζ)
      obtain_dep ⟨T, hT⟩ := (h.relations.2.2 ζ).mp (idx hjζ)
      have hξζ := (hA.1.1.mem hζβ).transitive.memberSubset (hA.isIncreasing.2 i hi j hj hij.predecessor_mem ξ ζ hiξ hjζ)
      obtain_dep ⟨r, hr, hqr, hrf⟩ := row_cl_project_l hZF hξζ
        (h.links ζ β C T D V hC hT hD hV (hA.1.1.transitive.memberSubset hζβ))
        (hPast ζ hζβ ξ B' R' C T hξζ hB' hR' hC hT) hf hqB hqf
      exact ⟨r, (hθ j r).mpr ⟨ζ, C, T, hjζ, hC, hT, hr, hrf⟩, (hφ i q r).mpr ⟨ξ, hiξ, hqr⟩⟩)
  refine_pack ⟨X, Q, q₀, hQ, hz, hpq₀, fun i q hi => (hθ i q).mp (hv i q hi), ?_⟩
  intro i j q r ξ hij hiq hjr hiξ
  obtain_dep ⟨ζ, hiζ, hqr⟩ := (hφ i q r).mp (hs i j q r hij hiq hjr)
  exact hAF.1.2 i ζ ξ hiζ hiξ ▸ hqr

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Thread

section _merged_1_Fusion
/-! # 下界前缀序列的精确融合与整链比较

相邻限制经原公式内部 ω 归纳传播；严格共尾指标允许按阶段重编号。
实际并条件逐前缀低于原链，故由原支撑极限序关系低于整条链。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

private theorem row_cl_coherent_l {ω δ F G b β f A X Q}
    (hω : M.IsOmega ω) (h : Row_system_d I δ F G b) (hA : M.IsCofinalOrdinalSequence I A ω β)
    (hQ : M.IsSetFunctionFromTo I Q ω X) (hv : ∀ i q, Entry_d M i q Q → Row_cl_at_d I F G f A i q)
    (hs : ∀ i j q r ξ, M.SuccessorOf j i → Entry_d M i q Q → Entry_d M j r Q → Entry_d M i ξ A →
      M.IsRestrictionOf I q r ξ) :
    ∀ i j α γ p q, Entry_d M i α A → Entry_d M j γ A → Entry_d M i p Q → Entry_d M j q Q →
      M.MemberSubset α γ → M.IsRestrictionOf I p q α := by
  have hAF := hA.isSetFunctionFromTo
  have rows {i α p} (hiα : Entry_d M i α A) (hip : Entry_d M i p Q) : Row_d M α p := by
    obtain_dep ⟨ξ, B, R, hiξ, hB, hR, hp, _⟩ := hv i p hip
    exact hAF.1.2 i ξ α hiξ hiα ▸ (h.stages ξ B R hB hR).rows p hp
  have self {α γ p} (hr : Row_d M α p) (ha : M.MemberSubset α γ) : M.IsRestrictionOf I p p γ :=
    ⟨hr.graph, fun i s => ⟨fun his => ⟨ha i (hr.domain i s his), his⟩, And.right⟩⟩
  have earlier i α p (hiα : Entry_d M i α A) (hip : Entry_d M i p Q) :
      ∀ j, M.mem j ω → ∀ γ q, Entry_d M j γ A → Entry_d M j q Q → M.mem i j → M.IsRestrictionOf I p q α := by
    let ρ : Env M 5 := ((((⟨fun _ => i, fun _ => i⟩ : Env M 1).push α).push p).push A).push Q
    let φ : UnarySchema 5 := {
      code := closedₛ .forallE (.forallE (.imp (entry_m (.bound 2) (.bound 1) (.bound 4))
        (.imp (entry_m (.bound 2) .newest (.bound 3)) (.imp (.mem (.bound 7) (.bound 2))
          (Formula.isRestriction kpair_convention_l (.bound 5) .newest (.bound 6)))))) }
    have hφ j : φ.denote ρ j ↔ ∀ γ q, Entry_d M j γ A → Entry_d M j q Q → M.mem i j → M.IsRestrictionOf I p q α := by
      simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
        entry_sat_l M hZF.1, Formula.satisfies_mem_iff, Formula.satisfies_isRestriction_iff I]
      rfl
    apply hω.induction (fun j => ∀ γ q, Entry_d M j γ A → Entry_d M j q Q → M.mem i j → M.IsRestrictionOf I p q α)
    · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF φ ρ ω
      exact ⟨C, fun j => (hC j).trans (and_congr_right fun _ => hφ j)⟩
    · exact fun o ho _ _ _ _ hi => (ho i hi).elim
    · intro j hj ih k hjk γ q hkγ hkq hik
      obtain_dep ⟨ξ, hξβ, hjξ⟩ := hAF.2.2 j hj
      obtain_dep ⟨r, _, hjr⟩ := hQ.2.2 j hj
      have hrq := hs j k r q ξ hjk hjr hkq hjξ
      rcases (hjk i).mp hik with hij | he
      · exact (ih ξ r hjξ hjr hij).comp_l hrq ((hA.1.1.mem hξβ).transitive.memberSubset
          (hA.isIncreasing.2 i (hAF.input_mem_of_pairMember hiα) j hj hij α ξ hiα hjξ))
      · have he := hZF.1.eq_of_same_members i j he
        subst j
        have heα := hAF.1.2 i ξ α hjξ hiα
        have hep := hQ.1.2 i r p hjr hip
        exact heα ▸ hep ▸ hrq
  intro i j α γ p q hiα hjγ hip hjq hαγ
  rcases (hω.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare i (hQ.input_mem_of_pairMember hip)
      j (hQ.input_mem_of_pairMember hjq) with he | hij | hji
  · have he := hZF.1.eq_of_same_members i j he
    subst j
    exact hQ.1.2 i p q hip hjq ▸ self (rows hiα hip) (fun _ h => h)
  · exact earlier i α p hiα hip j (hQ.input_mem_of_pairMember hjq) γ q hjγ hjq hij
  · have hqp := earlier j γ q hjγ hjq i (hQ.input_mem_of_pairMember hip) α p hiα hip hji
    have he := hqp.eq hZF.1 (self (rows hiα hip) hαγ)
    exact he.symm ▸ self (rows hiα hip) (fun _ h => h)

omit hZF in
/-- 共尾下界前缀的实际融合精确保留每项，并在原极限偏序中低于整条旧链。 -/
theorem row_cl_fuse_l (hZFC : M.Models ZFC) {ω δ F G b β F' G' D V f A X Q}
    (hω : M.IsOmega ω)
    (h : Row_system_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ F G b)
    (hD : Entry_d M β D F) (hV : Entry_d M β V G)
    (hF : M.IsRestrictionOf (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) F' F β)
    (hG : M.IsRestrictionOf (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) G' G β)
    (hS : Row_system_supp_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) true ω F)
    (hl : Row_limit_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) true ω β F' G' β D V)
    (hA : M.IsCofinalOrdinalSequence (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) A ω β)
    (hQ : M.IsSetFunctionFromTo (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Q ω X)
    (hfs : ∀ i r, Entry_d M i r f → M.mem r D)
    (hv : ∀ i q, Entry_d M i q Q → Row_cl_at_d
      (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) F G f A i q)
    (hs : ∀ i j q r ξ, M.SuccessorOf j i → Entry_d M i q Q → Entry_d M j r Q → Entry_d M i ξ A →
      M.IsRestrictionOf (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) q r ξ) :
    ∃ q, M.mem q D ∧
      (∀ i ξ p, Entry_d M i ξ A → Entry_d M i p Q → M.IsRestrictionOf
        (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) p q ξ) ∧
      ∀ i r, Entry_d M i r f → Entry_d M q r V := by
  have hZF := ZFC.models_zf_l hZFC
  let I₀ := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP hZF))
  have hAF := hA.isSetFunctionFromTo
  have hAI := hA.isSetInjectionFromTo hZF I₀
  have hβδ := (h.conditions.2.2 β).mpr ⟨D, hD⟩
  have coh := row_cl_coherent_l hZF hω h hA hQ hv hs
  obtain_dep ⟨J, hJ⟩ := ZF.exists_range_of_setFunction hZF I₀ hAF.1 hAF.2.1
  have hAJ : M.IsSetFunctionFromTo I₀ A ω J := ⟨hAF.1, hAF.2.1, fun i hi => by
    obtain_dep ⟨ξ, _, hiξ⟩ := hAF.2.2 i hi
    exact ⟨ξ, (hJ ξ).mpr ⟨i, hiξ⟩, hiξ⟩⟩
  have hCount : M.CardinalLessOrEqual I₀ J ω := ZFC.surjection_bound_l I₀ hZFC hAJ (fun ξ hξ => by
    obtain ⟨i, hiξ⟩ := (hJ ξ).mp hξ
    exact ⟨i, hAF.input_mem_of_pairMember hiξ, hiξ⟩)
  have hcof := hA.range_isCofinalSubset hZFC.1 hJ
  let ρ : Env M 2 := (⟨fun _ => A, fun _ => A⟩ : Env M 1).push Q
  let φ : BinarySchema 2 := {
    code := closedₛ .existsE (.conj (entry_m .newest (.bound 2) (.bound 4)) (entry_m .newest (.bound 1) (.bound 3))) }
  have hφ ξ p : φ.denote ρ ξ p ↔ ∃ i, Entry_d M i ξ A ∧ Entry_d M i p Q := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, entry_sat_l M hZFC.1]
    rfl
  obtain_dep ⟨W, hW, hw⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I₀ φ ρ (source := J) (target := X) (by
    intro ξ hξ
    obtain ⟨i, hiξ⟩ := (hJ ξ).mp hξ
    obtain_dep ⟨p, _, hip⟩ := hQ.2.2 i (hAF.input_mem_of_pairMember hiξ)
    exact ⟨p, (hφ ξ p).mpr ⟨i, hiξ, hip⟩⟩) (by
    intro ξ _ p q hp hq
    obtain_dep ⟨i, hiξ, hip⟩ := (hφ ξ p).mp hp
    obtain_dep ⟨j, hjξ, hjq⟩ := (hφ ξ q).mp hq
    have he := hAI.2 i j ξ hiξ hjξ
    subst j
    exact hQ.1.2 i p q hip hjq) (by
    intro ξ p _ hp
    obtain_dep ⟨_, _, hip⟩ := (hφ ξ p).mp hp
    exact hQ.output_mem_of_pairMember hip)
  have edge ξ p : Entry_d M ξ p W ↔ ∃ i, Entry_d M i ξ A ∧ Entry_d M i p Q := by
    refine (hw ξ p).trans ⟨fun hh => (hφ ξ p).mp hh.2, ?_⟩
    rintro ⟨i, hiξ, hip⟩
    exact ⟨(hJ ξ).mpr ⟨i, hiξ⟩, (hφ ξ p).mpr ⟨i, hiξ, hip⟩⟩
  have info {ξ p} (hp : Entry_d M ξ p W) : ∃ B R,
      Entry_d M ξ B F ∧ Entry_d M ξ R G ∧ M.mem p B ∧ Row_chain_lower_d I₀ ξ R f p := by
    obtain_dep ⟨i, hiξ, hip⟩ := (edge ξ p).mp hp
    obtain_dep ⟨ζ, B, R, hiζ, hB, hR, hp, hpf⟩ := hv i p hip
    have he := hAF.1.2 i ζ ξ hiζ hiξ
    subst ζ
    exact_pack ⟨B, R, hB, hR, hp, hpf⟩
  have wf : Row_fusion_d I₀ β F' J W := ⟨hW.1, hW.2.1, hcof.2.1, fun ξ hξ => (hcof.2.2 ξ).mp hξ,
    (fun ξ p hp => by
      obtain_dep ⟨B, _, hB, _, hpB, _⟩ := info hp
      exact ⟨B, (hF.2 ξ B).mpr ⟨hcof.2.1 ξ (hW.input_mem_of_pairMember hp), hB⟩, hpB⟩),
    fun ξ ζ p q hp hq hξζ => by
      obtain_dep ⟨i, hiξ, hip⟩ := (edge ξ p).mp hp
      obtain_dep ⟨j, hjζ, hjq⟩ := (edge ζ q).mp hq
      exact coh i j ξ ζ p q hiξ hjζ hip hjq hξζ⟩
  have part := row_system_restrict_l hZFC.1 (KP.exists_pair (ZF.modelsKP hZF)) h hA.1.1
    (h.conditions.1.transitive.memberSubset hβδ) hF hG
  obtain_dep ⟨q, hq, _, hpre, _⟩ := row_fusion_l hZFC part hω
    (fun ξ B hB => hS ξ B ((hF.2 ξ B).mp hB).2) hl wf hCount
  refine ⟨q, hq, fun i ξ p hiξ hip => (hpre ξ p ((edge ξ p).mpr ⟨i, hiξ, hip⟩)).1, fun j r hjr => ?_⟩
  refine (hl.relation q r).mpr ⟨hq, hfs j r hjr, fun ζ Rζ hRζ u v hu hv => ?_⟩
  obtain ⟨hζβ, hRζ⟩ := (hG.2 ζ Rζ).mp hRζ
  have hζδ := h.conditions.1.transitive β hβδ ζ hζβ
  obtain ⟨Bζ, hBζ⟩ := (h.conditions.2.2 ζ).mp hζδ
  obtain_dep ⟨ξ, hξJ, hζξ⟩ := (hcof.2.2 ζ).mp hζβ
  obtain_dep ⟨p, _, hξp⟩ := hW.2.2 ξ hξJ
  obtain_dep ⟨Bξ, Rξ, hBξ, hRξ, hpB, hpf⟩ := info hξp
  have hξβ := hcof.2.1 ξ hξJ
  have hζξ := (hA.1.1.mem hξβ).transitive.memberSubset hζξ
  have k := h.links ξ β Bξ Rξ D V hBξ hRξ hD hV (hA.1.1.transitive.memberSubset hξβ)
  obtain_dep ⟨a, ha, har⟩ := k.restrict r (hfs j r hjr)
  exact (h.links ζ ξ Bζ Rζ Bξ Rξ hBζ hRζ hBξ hRξ hζξ).mono p a u v hpB ha
    ((hpre ξ p hξp).1.trans hu hζξ) (har.trans hv hζξ) (hpf j r a hjr har)

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Fusion
