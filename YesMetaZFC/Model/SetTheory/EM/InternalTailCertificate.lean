import YesMetaZFC.Model.SetTheory.EM.InternalTailHomogeneity
import YesMetaZFC.Model.SetTheory.EM.BlueprintComparison
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部尾部齐性的单一一阶证书 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate existing Ep_tuple_d / ep_tuple_m (n H s) in M using I :=
  ⟪fn0_sat_l(n, H, s) ∧ Formula.satisfies_isIncreasingOrdinalSequence_iff(s, n)⟫

private set_predicate Ep_alphabet_formula_d / ep_alphabet_m (ω B A o p) in M satisfies ep_alphabet_read_l :=
  ⟪¬ Formula.satisfies_extensionalEq_iff_eq(o, p) ∧ (∀ a, a ∈ A ↔
    (∃ b ∈ B, kpair0_sat_l(a, o, b)) ∨ (∃ j ∈ ω, kpair0_sat_l(a, p, j)))⟫

private theorem ep_alphabet_sat_l (hE : Extensional M) {d} (σ : Env M d) (ω B A o p : Term d) :
    Formula.satisfies σ (ep_alphabet_m ω B A o p) ↔ Ep_alphabet_d (ω.eval σ) (B.eval σ)
      (A.eval σ) (o.eval σ) (p.eval σ) := by
  simp only [ep_alphabet_m,Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,
    Formula.satisfies_extensionalEq_iff_eq hE,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_disj_iff,Formula.satisfies_existsMem_iff,kpair0_sat_l hE,
    Definitional.Term.eval_weaken]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.distinct,h.read⟩⟩

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Ep_homogeneous_formula_d / ep_homogeneous_m (ω κ c X u o p T W H) in M
    using I satisfies ep_homogeneous_read_l :=
  ⟪(∀ h n k l w, h ∈ ω → n ∈ ω → l ∈ T → w ∈ W → Formula.satisfies_isOrdinalAddition_iff(k, h, n) →
    (∀ s t, ep_tuple_sat_l(k, H, s) → ep_tuple_sat_l(k, H, t) → (ep_reg_sat_l(ω, c, X, u, o, p, l, w, h, s) ↔
    ep_reg_sat_l(ω, c, X, u, o, p, l, w, h, t)))) ∧ (∀ h n k m l w, h ∈ ω → n ∈ ω → l ∈ T → w ∈ W →
    Formula.satisfies_isOrdinalAddition_iff(k, h, n) → Formula.satisfies_isOrdinalAddition_iff(m, k, n) →
    (∀ s t, ep_tuple_sat_l(m, H, s) → ep_tuple_sat_l(m, H, t) →
    (ep_eq_sat_l(ω, κ, c, X, u, o, p, l, w, h, n, k, s) ↔
    ep_eq_sat_l(ω, κ, c, X, u, o, p, l, w, h, n, k, t))))⟫


private theorem ep_homogeneous_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M) {d}
    (σ : Env M d) (ω κ c X u o p T W H : Term d) :
    Formula.satisfies σ (ep_homogeneous_m ω κ c X u o p T W H) ↔ Ep_homogeneous_d I
      (ω.eval σ) (κ.eval σ) (c.eval σ) (X.eval σ) (u.eval σ) (o.eval σ) (p.eval σ) (T.eval σ) (W.eval σ) (H.eval σ) := by
  simp only [ep_homogeneous_m,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_isOrdinalAddition_iff I hE,
    ep_tuple_sat_l I hE,ep_reg_sat_l I hE,ep_eq_sat_l I hE,Definitional.Term.eval_weaken]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.reg,h.eq⟩⟩

variable (I : kpair_convention_l.Interpretation M) in
/-- 允许把具体模板池与其同一测度产生的齐性一并沿初等嵌入运输。 -/
set_predicate Ep_ready_d / ep_ready_m (ω κ c X B u H) in M using I :=
  ⟪∃ C T A o p W, scode_sat_l(ω, C) ∧ Formula.satisfies_isCartesianProduct_iff(T, C, ω) ∧
    ep_alphabet_sat_l(ω, B, A, o, p) ∧ fseq_space_sat_l(ω, A, W) ∧
    ep_homogeneous_sat_l(ω, κ, c, X, u, o, p, T, W, H)⟫


/-- 原可测见证产生实际蓝图及内部尾部齐化。细化原测度一集时，保持原蓝图集合。 -/
theorem bp_measurable_ready_l (hM : M.Models ZFDC) {𝒞 : OrderedPairConvention}
    (K : 𝒞.Interpretation M) {ω κ μ c X B u : M.Domain} (hw : M.IsOmega ω)
    (meas : Measurable_d K κ) (hμκ : M.mem μ κ)
    (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))) ω μ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))) B μ) :
    let z := ZFDC.models_zf_l hM
    let I := kp_pair_l (ZF.modelsKP z)
    ∃ U H e C Q S P T J A F d,
      Nm_measure_d κ U ∧ M.mem H U ∧ M.IsSetBijectionFromTo I e κ H ∧ M.IsIncreasingOrdinalSequence I e κ ∧
      Mc_indiscernible_d I ω c X B u H ∧ Mc_family_d (ZF.modelsKP z) ω κ c X B u C Q S P T J A F ∧
      Bp_set_d I ω c X B u H J d ∧ Ep_ready_d I ω κ c X B u H := by
  let z := ZFDC.models_zf_l hM
  let I := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨U,H₀,_,C,Q,S,P,T,J,A,F,d,hU,nc,cp,nm,hH₀,_,_,ind₀,family,bp₀⟩ :=
    bp_measurable_exists_l hM K hw meas hμκ inf c X B u small
  have measure : Nm_measure_d κ U := ⟨hU,nc,cp,nm⟩
  obtain_dep ⟨V,o,p,W,H,alphabet,words,hH,sub,hom⟩ := ep_homogeneous_l z hw meas.1.1
    measure hH₀ hμκ inf small family.codes family.labels
  have ind : Mc_indiscernible_d I ω c X B u H := by
    intro a l F r i j s f g ha hi hj hs hf hg fi gi
    exact ind₀ a l F r i j s f g ha hi hj hs (hf.mono_target_l sub) (hg.mono_target_l sub) fi gi
  obtain_dep ⟨d',bp'⟩ := bp_exists_l I z ω c X B u H J
  obtain_dep ⟨ω',_,hw',above,_,_,_⟩ := meas.2
  have same := z.1.eq_of_same_members ω' ω (fun a => ⟨hw'.2 ω hw.1 a,hw.2 ω' hw'.1 a⟩)
  have ωκ := meas.1.1.transitive ω (same ▸ above)
  have eq := bp_same_measure_eq_l z hw meas.1.1 ωκ hU nc cp hH₀ hH family bp₀ bp' ind₀ ind
  obtain_dep ⟨e,eb,ei⟩ := nm_large_enumeration_l I z meas.1.1 hU nc cp hH
  exact_pack ⟨U,H,e,C,Q,S,P,T,J,A,F,d,measure,hH,eb,ei,ind,family,eq.symm ▸ bp',
    C,T,V,o,p,W,family.codes,family.labels,alphabet,words,hom⟩

end YesMetaZFC.SetTheory.Internal
