import YesMetaZFC.SetTheory.Pmax.Prep.LevyChainCond
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # `Coll(ω₁, < η)` 的基数算术 `(NS1)` 与尾部平稳性保持

从 `LevyChainCond` 的 `< η`-链条件导出：
1. `lcoll_small_sub_v_eta_l`：任意大小 `< η` 的 `V_η` 子集落入 `V_η`；
2. `lcoll_eta_bounded_map_l`：对任意 `μ ∈ η`，扩张中函数 `e(μ) → e(η)` 在 `e(η)` 内有界；
3. `lcoll_cardinals_l`（即 `(NS1)`）：扩张保持 `ω, ω₁ = e(κ)`，使 `e(η)` 为正则后继基数 `ω₂` 并满足 `2^{e(κ)} = e(η)`；
4. `lcoll_tail_stationary_l`：对任意 `α ⊆ η`，分解 `E_η ≃ E_α[H_tail]` 中的尾部强迫保持 `E_α` 的 `ω₁`-平稳集。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.InnerModel
universe u

private theorem lc_kpair_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (q a b : M.Domain) :
    I.Codes q a b ↔ KPair_d M q a b := by
  let σ : Env M 3 := ((⟨fun _ => q, fun _ => q⟩ : Env M 1).push a).push b
  exact (I.satisfies_code_iff σ (.bound 2) (.bound 1) .newest).symm.trans
    (kpair_sat_l M hE σ (.bound 2) (.bound 1) .newest)

private theorem lc_pm_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (F a b : M.Domain) :
    M.PairMember I a b F ↔ Entry_d M a b F :=
  ⟨fun ⟨q, hC, hq⟩ => ⟨q, (lc_kpair_iff_l hE I q a b).mp hC, hq⟩,
   fun ⟨q, hK, hq⟩ => ⟨q, (lc_kpair_iff_l hE I q a b).mpr hK, hq⟩⟩

private theorem lc_v_kpair_mem_l {M : Structure.{u}} (hZF : M.Models ZF)
    {η V_η a b w α₁ V₁ α₂ V₂ : M.Domain}
    (hLim : M.IsLimitOrdinal η) (hVη : V_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) η V_η)
    (hα₁ : M.mem α₁ η) (hV₁ : V_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α₁ V₁)
    (ha : M.mem a V₁)
    (hα₂ : M.mem α₂ η) (hV₂ : V_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α₂ V₂)
    (hb : M.mem b V₂) (hw : KPair_d M w a b) : M.mem w V_η := by
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have compareM : ∃ α₀, M.mem α₀ η ∧ (M.mem α₁ α₀ ∨ α₁ = α₀) ∧ (M.mem α₂ α₀ ∨ α₂ = α₀) := by
    rcases hLim.1.wellOrder.linear.compare α₁ hα₁ α₂ hα₂ with hEq | h12 | h21
    · exact ⟨α₂, hα₂, Or.inr (hZF.1.eq_of_same_members α₁ α₂ hEq), Or.inr rfl⟩
    · exact ⟨α₂, hα₂, Or.inl h12, Or.inr rfl⟩
    · exact ⟨α₁, hα₁, Or.inr rfl, Or.inl h21⟩
  obtain_dep ⟨α₀, hα₀, h10, h20⟩ := compareM
  obtain ⟨V₀, hV₀⟩ := ZF.v_exists_l I hZF (hLim.1.mem hα₀)
  obtain_dep ⟨α₀', hα₀', h00⟩ := hLim.2.2 α₀ hα₀
  obtain_dep ⟨α₃, hα₃, h03⟩ := hLim.2.2 α₀' hα₀'
  obtain ⟨V₀', hV₀'⟩ := ZF.v_exists_l I hZF (hLim.1.mem hα₀')
  obtain ⟨V₃, hV₃⟩ := ZF.v_exists_l I hZF (hLim.1.mem hα₃)
  have haV₀ : M.mem a V₀ := ZF.v_mono_l I hZF hV₁ hV₀
    (h10.elim (hLim.1.mem hα₀).transitive.memberSubset fun e => fun z hz => e ▸ hz) a ha
  have hbV₀ : M.mem b V₀ := ZF.v_mono_l I hZF hV₂ hV₀
    (h20.elim (hLim.1.mem hα₀).transitive.memberSubset fun e => fun z hz => e ▸ hz) b hb
  obtain_dep ⟨s₁, s₂, hs₁, hs₂, hwp⟩ := hw
  have hs₁V : M.mem s₁ V₀' := (ZF.v_unfold_l I hZF hV₀' s₁).mpr ⟨α₀, V₀, h00, hV₀, fun z hz => (hs₁ z).mp hz ▸ haV₀⟩
  have hs₂V : M.mem s₂ V₀' := (ZF.v_unfold_l I hZF hV₀' s₂).mpr
    ⟨α₀, V₀, h00, hV₀, fun z hz => ((hs₂ z).mp hz).elim (fun e => e ▸ haV₀) (fun e => e ▸ hbV₀)⟩
  have hwV₃ : M.mem w V₃ := (ZF.v_unfold_l I hZF hV₃ w).mpr
    ⟨α₀', V₀', h03, hV₀', fun s hs => ((hwp s).mp hs).elim (fun e => e ▸ hs₁V) (fun e => e ▸ hs₂V)⟩
  exact ZF.v_mono_l I hZF hV₃ hVη (hLim.1.transitive.memberSubset hα₃) w hwV₃

private theorem lc_limit_succ_mem_l {M : Structure.{u}} (hKP : M.Models KP) {η α s : M.Domain}
    (hLim : M.IsLimitOrdinal η) (hα : M.mem α η) (hs : M.SuccessorOf s α) : M.mem s η := by
  obtain_dep ⟨β, hβη, hαβ⟩ := hLim.2.2 α hα
  have hsOrd := KP.successor_isOrdinal hKP (hLim.1.mem hα) hs
  rcases Structure.IsOrdinal.trichotomy hKP.1 hsOrd (hLim.1.mem hβη)
      (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP s β) with hSame | hsβ | hβs
  · exact (hKP.1.eq_of_same_members s β hSame) ▸ hβη
  · exact hLim.1.transitive β hβη s hsβ
  · rcases (hs β).mp hβs with hβα | hEq
    · exact False.elim (KP.mem_irrefl_d hKP β ((hLim.1.mem hβη).transitive α hαβ β hβα))
    · exact False.elim (KP.mem_irrefl_d hKP α ((hKP.1.eq_of_same_members β α hEq) ▸ hαβ))

section CollapseCardinals

/-- 任何大小严格小于 `η` 的 `V_η` 子集仍落在 `V_η` 内部。 -/
theorem lcoll_small_sub_v_eta_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω η V_η X : M.Domain} (hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hSub : M.MemberSubset X V_η)
    (hSmall : M.CardinalLess (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) X η) :
    M.mem X V_η := by
  let _ := hω
  let _ := hωη
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨F_V, hFV, hStepV⟩ := hVη
  have hVη' : V_d I η V_η := ⟨F_V, hFV, hStepV⟩
  let ρV : Env M 1 := ⟨fun _ => F_V, fun _ => F_V⟩
  let φV : BinarySchema 1 := {
    code := closedₛ .existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 3))
      (.mem (.bound 2) .newest)) }
  have hφV x α : φV.denote ρV x α ↔ ∃ W, M.PairMember I α W F_V ∧ M.mem x W := by
    simp only [schema_eval, φV, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨H_rk, hHrk, readH⟩ := zf_least_in_ordinal_l hZF φV ρV hRegη.isCardinal.1 (fun x hx => by
    obtain_dep ⟨α, V, hα, hV, hxV⟩ := (ZF.v_limit_mem_l I hZF hVη' hRegη.isLimitOrdinal.2.2 x).mp (hSub x hx)
    obtain ⟨W, hαW⟩ := (hFV.1.2.2 α).mp hα
    have hVW := ZF.v_unique_l I hZF hV (hFV.recursionValue_of_pairMember hα hαW)
    exact ⟨α, hα, (hφV x α).mpr ⟨W, hαW, hVW ▸ hxV⟩⟩)
  obtain_dep ⟨G_rk, hGrk, readG⟩ := fn0_to_interp_l I hZF hHrk
  obtain_dep ⟨R_rk, hRrk⟩ := ZF.exists_range_of_setFunction hZF I hGrk.1 hGrk.2.1
  have hRsub : M.MemberSubset R_rk η := fun α hα => by
    obtain_dep ⟨x, hx⟩ := (hRrk α).mp hα
    exact (readH x α ((readG x α).mp hx)).2.1
  have hGrk_R : M.IsSetFunctionFromTo I G_rk X R_rk :=
    ⟨hGrk.1, hGrk.2.1, fun x hx => let ⟨α, _, hxα⟩ := hGrk.2.2 x hx; ⟨α, (hRrk α).mpr ⟨x, hxα⟩, hxα⟩⟩
  have hRleX : M.CardinalLessOrEqual I R_rk X :=
    ZFC.surjection_bound_l I hZFC hGrk_R fun α hα => ((hRrk α).mp hα).imp fun x hx =>
      ⟨hGrk.input_mem_of_pairMember hx, hx⟩
  obtain_dep ⟨ν, hνη, hXν⟩ := ZF.ordinal_small_bound_l I hZF hRegη.isCardinal.1 hSmall
  obtain ⟨f₁, hf₁⟩ := hRleX
  obtain ⟨f₂, hf₂⟩ := hXν
  obtain_dep ⟨b, hbη, hRb⟩ := (ZF.small_subset_bounded_l I hZF hRegη hRsub hνη
    (ZF.exists_compositionInjection hZF I hf₁ hf₂)).exists_bound
  obtain_dep ⟨b', hb'η, hbb'⟩ := hRegη.isLimitOrdinal.2.2 b hbη
  obtain_dep ⟨V_b', hVb'⟩ := ZF.v_exists_l I hZF (hRegη.isCardinal.1.mem hb'η)
  obtain_dep ⟨b'', hb''η, hbb''⟩ := hRegη.isLimitOrdinal.2.2 b' hb'η
  obtain_dep ⟨V_b'', hVb''⟩ := ZF.v_exists_l I hZF (hRegη.isCardinal.1.mem hb''η)
  have hSub_Vb'' : M.mem X V_b'' := (ZF.v_unfold_l I hZF hVb'' X).mpr ⟨b', V_b', hbb'', hVb', fun x hx => by
    obtain_dep ⟨α, _, hxα⟩ := hHrk.2.1 x hx
    have hαR : M.mem α R_rk := (hRrk α).mpr ⟨x, (readG x α).mpr hxα⟩
    obtain_dep ⟨W, hαW, hxW⟩ := (hφV x α).mp (readH x α hxα).2.2
    have hWα := hFV.recursionValue_of_pairMember (hRsub α hαR) hαW
    have hαb' : M.mem α b' := (hRb α hαR).elim (fun e => e ▸ hbb')
      (fun h => (hRegη.isCardinal.1.mem hb'η).transitive b hbb' α h)
    exact ZF.v_mono_l I hZF hWα hVb' ((hRegη.isCardinal.1.mem hb'η).transitive.memberSubset hαb') x hxW⟩
  exact ZF.v_mono_l I hZF hVb'' hVη' (hRegη.isCardinal.1.transitive.memberSubset hb''η) X hSub_Vb''

/-- 对任意 `μ ∈ η`，`Coll(ω₁, < η)` 扩张中的函数 `F : e(μ) → e(η)` 在 `e(η)` 中严格有界。 -/
theorem lcoll_eta_bounded_map_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η V_η B_η R_η b : M.Domain} (hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hStrη : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (O : Cond_order_d M B_η R_η B_η) {G : M.Domain → Prop} (hG : Generic_d M B_η R_η B_η G) (hb : G b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B_η R_η B_η G s (e a))
    {μ : M.Domain} (hμη : M.mem μ η)
    {F : (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G).Domain} :
    let hZF := ZFC.models_zf_l hZFC
    let E := extension_l M hZF B_η R_η B_η G
    let hE := preserves_zfc_l O hZFC hG
    let J := kpair_interpretation_l E hE.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hE)))
    E.IsSetFunctionFromTo J F (e μ) (e η) →
      ∃ β, M.mem β η ∧ ∀ x y, E.PairMember J x y F → E.mem y (e β) := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  dsimp only
  intro hF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  obtain_dep ⟨f, _, hFval⟩ := value_name_l F
  let ρBad : Env M 7 := ((((((⟨fun _ => B_η, fun _ => B_η⟩ : Env M 1).push R_η).push B_η).push b).push f).push μ).push η
  let φBad : UnarySchema 7 := {
    code := closedₛ .existsE (.existsE (.existsE (.conj (.mem (.bound 2) (.bound 5))
      (.conj (.mem (.bound 1) (.bound 4)) (.conj (.mem .newest (.bound 4))
        (.conj (.neg (Formula.extensionalEq (.bound 1) .newest))
          (.conj (value_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 3) (.bound 2) (.bound 1))
            (value_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 3) (.bound 2) .newest)))))))) }
  have hφBad p : φBad.denote ρBad p ↔ ∃ x α₁ α₂, M.mem x μ ∧ M.mem α₁ η ∧ M.mem α₂ η ∧ α₁ ≠ α₂ ∧
      Value_d M B_η R_η B_η b f p x α₁ ∧ Value_d M B_η R_η B_η b f p x α₂ := by
    simp only [schema_eval, φBad, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      value_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  have hνBad : Defined_d M (fun p => ∃ x α₁ α₂, M.mem x μ ∧ M.mem α₁ η ∧ M.mem α₂ η ∧ α₁ ≠ α₂ ∧
      Value_d M B_η R_η B_η b f p x α₁ ∧ Value_d M B_η R_η B_η b f p x α₂) :=
    ⟨7, φBad, ρBad, hφBad⟩
  have hNoBad : ¬ ∃ p, G p ∧ ∃ x α₁ α₂, M.mem x μ ∧ M.mem α₁ η ∧ M.mem α₂ η ∧ α₁ ≠ α₂ ∧
      Value_d M B_η R_η B_η b f p x α₁ ∧ Value_d M B_η R_η B_η b f p x α₂ := by
    rintro ⟨p, hp, x, α₁, α₂, _, _, _, hne, h1, h2⟩
    have hE1 := (value_truth_l O hZF hG hb e he hv hFval x α₁).mp ⟨p, hp, h1⟩
    have hE2 := (value_truth_l O hZF hG hb e he hv hFval x α₂).mp ⟨p, hp, h2⟩
    exact hne (hi (hF.1.2 (e x) (e α₁) (e α₂) hE1 hE2))
  obtain_dep ⟨p₀, hp₀G, hp₀Neg⟩ := (generic_decide_l O hZF hG hνBad).elim (fun h => False.elim (hNoBad h)) id
  let ρD : Env M 6 := (((((⟨fun _ => B_η, fun _ => B_η⟩ : Env M 1).push R_η).push B_η).push b).push f).push p₀
  let φD : BinarySchema 6 := {
    code := closedₛ .existsE (.conj (below_m (.bound 8) (.bound 7) (.bound 6) .newest (.bound 3))
      (value_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) .newest (.bound 2) (.bound 1))) }
  have hφD x α : φD.denote ρD x α ↔ ∃ q, Below_d M B_η R_η B_η q p₀ ∧ Value_d M B_η R_η B_η b f q x α := by
    simp only [schema_eval, φD, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      below_sat_l M hZF.1, value_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  let φB : BinarySchema 7 := {
    code := closedₛ .forallE (.imp (.mem .newest (.bound 3))
      (.imp (.existsE (.conj (below_m (.bound 10) (.bound 9) (.bound 8) .newest (.bound 5))
          (value_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) .newest (.bound 3) (.bound 1))))
        (.mem .newest (.bound 1)))) }
  have hφB x β : φB.denote (ρD.push η) x β ↔
      ∀ α, M.mem α η → (∃ q, Below_d M B_η R_η B_η q p₀ ∧ Value_d M B_η R_η B_η b f q x α) → M.mem α β := by
    simp only [schema_eval, φB, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      below_sat_l M hZF.1, value_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨H_bnd, hHbnd, readH⟩ := zf_least_in_ordinal_l hZF φB (ρD.push η) hRegη.isCardinal.1 (fun x hx => by
    let φDx : UnarySchema 7 := { code := φD.code }
    obtain_dep ⟨Dx, hDx'⟩ := ZF.separation_exists_d hZF φDx (ρD.push x) η
    have hDx α : M.mem α Dx ↔ M.mem α η ∧ φD.denote ρD x α :=
      (hDx' α).trans (and_congr_right fun _ => Iff.rfl)
    let φU : BinarySchema 7 := {
      code := closedₛ .conj (below_m (.bound 8) (.bound 7) (.bound 6) .newest (.bound 3))
        (value_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) .newest (.bound 2) (.bound 1)) }
    have hφU α q : φU.denote (ρD.push x) α q ↔
        Below_d M B_η R_η B_η q p₀ ∧ Value_d M B_η R_η B_η b f q x α := by
      simp only [schema_eval, φU, Formula.satisfies_conj_iff, below_sat_l M hZF.1,
        value_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    obtain_dep ⟨g_x, hgx_fn, hgx_spec⟩ := ZFC.uniformize_formula_l I hZFC φU (ρD.push x) (X := Dx) (Y := B_η)
      fun α hα => let ⟨q, hqp, hvq⟩ := (hφD x α).mp ((hDx α).mp hα).2; ⟨q, hqp.1, (hφU α q).mpr ⟨hqp, hvq⟩⟩
    have hAnti_u α₁ α₂ q₁ q₂ (h1 : M.PairMember I α₁ q₁ g_x) (h2 : M.PairMember I α₂ q₂ g_x)
        (hcmp : Cmp_d M B_η R_η B_η q₁ q₂) : α₁ = α₂ := by
      apply Classical.byContradiction
      intro hne
      obtain_dep ⟨r, hrq₁, hrq₂⟩ := hcmp
      have hqp₁ := (hφU α₁ q₁).mp (hgx_spec α₁ q₁ h1)
      have hqp₂ := (hφU α₂ q₂).mp (hgx_spec α₂ q₂ h2)
      have hrp₀ := below_trans_l O (hG.proper p₀ hp₀G).1 hrq₁ hqp₁.1
      exact hp₀Neg r hrp₀ ⟨x, α₁, α₂, hx, ((hDx α₁).mp (hgx_fn.input_mem_of_pairMember h1)).1,
        ((hDx α₂).mp (hgx_fn.input_mem_of_pairMember h2)).1, hne,
        value_lower_l O b f x α₁ q₁ r hqp₁.1.1 hrq₁ hqp₁.2,
        value_lower_l O b f x α₂ q₂ r hqp₂.1.1 ⟨hrq₁.1, hrq₁.2.1, hrq₂⟩ hqp₂.2⟩
    obtain_dep ⟨Ax, hAx⟩ := ZF.exists_range_of_setFunction hZF I hgx_fn.1 hgx_fn.2.1
    have hAxAnti : Antichain_d M B_η R_η B_η Ax := ⟨fun q hq => by
      obtain ⟨α, hαq⟩ := (hAx q).mp hq
      have hqp := ((hφU α q).mp (hgx_spec α q hαq)).1
      exact ⟨hqp.1, hqp.2.1⟩, fun q₁ q₂ h1 h2 hcmp => by
      obtain ⟨α₁, hα₁⟩ := (hAx q₁).mp h1
      obtain ⟨α₂, hα₂⟩ := (hAx q₂).mp h2
      exact hgx_fn.1.2 α₁ q₁ q₂ hα₁ (hAnti_u α₁ α₂ q₁ q₂ hα₁ hα₂ hcmp ▸ hα₂)⟩
    have hDxAx : M.IsSetInjectionFromTo I g_x Dx Ax :=
      ⟨⟨hgx_fn.1, hgx_fn.2.1, fun α hα => let ⟨q, _, hαq⟩ := hgx_fn.2.2 α hα; ⟨q, (hAx q).mpr ⟨α, hαq⟩, hαq⟩⟩,
       fun α₁ α₂ q h1 h2 => let hqp := ((hφU α₁ q).mp (hgx_spec α₁ q h1)).1;
        hAnti_u α₁ α₂ q q h1 h2 ⟨q, below_refl_l O hqp.1 hqp.2.1, O.refl q hqp.1⟩⟩
    obtain_dep ⟨k_x, hk_x⟩ := (lcoll_eta_cc_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη hAxAnti).1
    have hDxLt : M.CardinalLess I Dx η :=
      ⟨ZF.exists_compositionInjection hZF I hDxAx hk_x, fun hEq =>
        let ⟨g_eq, hg_eq⟩ := hEq.symm hZF I
        (lcoll_eta_cc_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη hAxAnti).2
          (ZF.equinumerous_of_cardinalLessOrEqual hZF I ⟨k_x, hk_x⟩
            (ZF.exists_compositionInjection hZF I hg_eq.1 hDxAx))⟩
    obtain_dep ⟨ν_x, hνx, hDxν⟩ := ZF.ordinal_small_bound_l I hZF hRegη.isCardinal.1 hDxLt
    obtain_dep ⟨bx, hbxη, hbx⟩ := (ZF.small_subset_bounded_l I hZF hRegη
      (fun α hα => ((hDx α).mp hα).1) hνx hDxν).exists_bound
    obtain_dep ⟨bx', hbx'η, hbb'⟩ := hRegη.isLimitOrdinal.2.2 bx hbxη
    exact ⟨bx', hbx'η, (hφB x bx').mpr fun α hαη hαD =>
      let h := hbx α ((hDx α).mpr ⟨hαη, (hφD x α).mpr hαD⟩)
      h.elim (fun e => e ▸ hbb') (fun hlt => (hRegη.isCardinal.1.mem hbx'η).transitive bx hbb' α hlt)⟩)
  obtain_dep ⟨G_bnd, hGbnd, readG⟩ := fn0_to_interp_l I hZF hHbnd
  obtain_dep ⟨R_bnd, hRbnd⟩ := ZF.exists_range_of_setFunction hZF I hGbnd.1 hGbnd.2.1
  have hRsub : M.MemberSubset R_bnd η := fun α hα => let ⟨x, hx⟩ := (hRbnd α).mp hα; (readH x α ((readG x α).mp hx)).2.1
  have hGbnd_R : M.IsSetFunctionFromTo I G_bnd μ R_bnd :=
    ⟨hGbnd.1, hGbnd.2.1, fun x hx => let ⟨α, _, hxα⟩ := hGbnd.2.2 x hx; ⟨α, (hRbnd α).mpr ⟨x, hxα⟩, hxα⟩⟩
  have hRleμ : M.CardinalLessOrEqual I R_bnd μ :=
    ZFC.surjection_bound_l I hZFC hGbnd_R fun α hα => ((hRbnd α).mp hα).imp fun x hx =>
      ⟨hGbnd.input_mem_of_pairMember hx, hx⟩
  obtain_dep ⟨β₀, hβ₀η, hRbound⟩ := (ZF.small_subset_bounded_l I hZF hRegη hRsub hμη hRleμ).exists_bound
  obtain_dep ⟨β, hβη, hβ₀β⟩ := hRegη.isLimitOrdinal.2.2 β₀ hβ₀η
  refine ⟨β, hβη, fun x' y' hxy' => ?_⟩
  obtain ⟨x, hxμ, rfl⟩ := (he μ x').mp (hF.input_mem_of_pairMember hxy')
  obtain ⟨α, hαη, rfl⟩ := (he η y').mp (hF.output_mem_of_pairMember hxy')
  obtain_dep ⟨r, hrG, hrV⟩ := (value_truth_l O hZF hG hb e he hv hFval x α).mpr hxy'
  obtain_dep ⟨q, hqG, hqp₀, hqr⟩ := hG.directed p₀ r hp₀G hrG
  obtain_dep ⟨bx, _, hxbx⟩ := hHbnd.2.1 x hxμ
  have hqB := (hG.proper q hqG).1
  have hqz := (hG.proper q hqG).2
  have hqD : ∃ q, Below_d M B_η R_η B_η q p₀ ∧ Value_d M B_η R_η B_η b f q x α :=
    ⟨q, ⟨hqB, hqz, hqp₀⟩, value_lower_l O b f x α r q (hG.proper r hrG).1 ⟨hqB, hqz, hqr⟩ hrV⟩
  have hαbx : M.mem α bx := (hφB x bx).mp (readH x bx hxbx).2.2 α hαη hqD
  have hbxβ₀ := hRbound bx ((hRbnd bx).mpr ⟨x, (readG x bx).mpr hxbx⟩)
  have hbxβ : M.mem bx β := hbxβ₀.elim (fun e => e ▸ hβ₀β)
    (fun h => (hRegη.isCardinal.1.mem hβη).transitive β₀ hβ₀β bx h)
  exact (he β (e α)).mpr ⟨α, (hRegη.isCardinal.1.mem hβη).transitive bx hbxβ α hαbx, rfl⟩

/-- `Coll(ω₁, < η)` 扩张保持 `e(η)` 为正则基数且严格后继于 `e(κ)`，并满足 `(NS1)` 算术。 -/
theorem lcoll_cardinals_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η V_η B_η R_η b : M.Domain} (hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hStrη : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (O : Cond_order_d M B_η R_η B_η)
    (hc : Closed_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) B_η R_η B_η ω)
    {G : M.Domain → Prop} (hG : Generic_d M B_η R_η B_η G) (hb : G b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B_η R_η B_η G s (e a)) :
    let hZF := ZFC.models_zf_l hZFC
    let E := extension_l M hZF B_η R_η B_η G
    let hE := preserves_zfc_l O hZFC hG
    let J := kpair_interpretation_l E hE.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hE)))
    E.Models ZFC ∧ E.IsOmega (e ω) ∧ E.IsHartogsNumber J (e κ) (e ω) ∧
      E.IsRegularCardinal J (e η) ∧ E.IsCardinalSuccessor J (e η) (e κ) ∧
      (∀ Pow_κ, E.IsPowerSetOf Pow_κ (e κ) → E.Equinumerous J Pow_κ (e η)) ∧
      (∀ S, Oc_stationary_d (e κ) (e S) ↔ Oc_stationary_d κ S) := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  let E := extension_l M hZF B_η R_η B_η G
  obtain_dep ⟨hE, hωE, hκE, hStat, _⟩ :=
    lcoll_on_preserves_omega1_stationary_l hZFC O hω hκ hc hG hb e hi he hv
  let hEZF := ZFC.models_zf_l hE
  let hEKP := ZF.modelsKP hEZF
  let J := kpair_interpretation_l E hE.1 (KP.exists_pair hEKP)
  have hOrdηE : E.IsOrdinal (e η) :=
    image_ordinal_l e hi he hZF.1 (internal_foundation_l O hZF hG) hRegη.isCardinal.1
  have hLimηE : E.IsLimitOrdinal (e η) := ⟨hOrdηE,
    let ⟨x₀, hx₀⟩ := hRegη.isLimitOrdinal.2.1; ⟨e x₀, (he η (e x₀)).mpr ⟨x₀, hx₀, rfl⟩⟩,
    fun β' hβ' => let ⟨β, hβη, hβeq⟩ := (he η β').mp hβ'
      let ⟨γ, hγη, hβγ⟩ := hRegη.isLimitOrdinal.2.2 β hβη
      ⟨e γ, (he η (e γ)).mpr ⟨γ, hγη, rfl⟩, hβeq ▸ (he γ (e β)).mpr ⟨β, hβγ, rfl⟩⟩⟩
  have hCardηE : E.IsCardinal J (e η) := by
    refine ⟨hOrdηE, fun β' hβ' hEq => ?_⟩
    obtain ⟨μ, hμη, rfl⟩ := (he η β').mp hβ'
    obtain_dep ⟨F, hF⟩ := hEq
    obtain_dep ⟨β, hβη, hBnd⟩ := lcoll_eta_bounded_map_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη O hG hb e hi he hv hμη hF.1.1
    obtain_dep ⟨γ, hγη, hβγ⟩ := hRegη.isLimitOrdinal.2.2 β hβη
    obtain_dep ⟨x, _, hxγ⟩ := hF.2 (e γ) ((he η (e γ)).mpr ⟨γ, hγη, rfl⟩)
    obtain_dep ⟨γ', hγ'β, hEqγ⟩ := (he β (e γ)).mp (hBnd x (e γ) hxγ)
    have hγeq := hi hEqγ
    subst γ'
    exact KP.mem_irrefl_d hKP β ((hRegη.isCardinal.1.mem hβη).transitive γ hγ'β β hβγ)
  have hRegηE : E.IsRegularCardinal J (e η) := by
    refine ⟨hCardηE, Structure.IsLimitOrdinal.hasCofinalOrdinalSequence_self hEZF J hLimηE, fun γ ⟨seq, hSeq⟩ => ?_⟩
    rcases hOrdηE.trichotomy hE.1 hSeq.isIncreasing.1.1.1 (KP.difference_exists_d hEKP)
        (KP.intersection_exists_d hEKP (e η) γ) with hSame | hηγ | hγη
    · exact Or.inl (hE.1.eq_of_same_members (e η) γ hSame)
    · exact Or.inr hηγ
    · obtain ⟨μ, hμη, rfl⟩ := (he η γ).mp hγη
      have hSeqFn : E.IsSetFunctionFromTo J seq (e μ) (e η) :=
        ⟨hSeq.isIncreasing.1.1.2.1, hSeq.isIncreasing.1.1.2.2, fun i hi' => by
          obtain_dep ⟨v, hv'⟩ := (hSeq.isIncreasing.1.1.2.2 i).mp hi'
          exact ⟨v, hSeq.value_mem hi' hv', hv'⟩⟩
      obtain_dep ⟨β, hβη, hBnd⟩ := lcoll_eta_bounded_map_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη O hG hb e hi he hv hμη hSeqFn
      obtain_dep ⟨ran, hRan, hUnion⟩ := hSeq.isLimit.2.2
      obtain_dep ⟨v, hvRan, hβv⟩ := (hUnion (e β)).mp ((he η (e β)).mpr ⟨β, hβη, rfl⟩)
      obtain_dep ⟨i, hi'⟩ := (hRan v).mp hvRan
      have hvβ := hBnd i v hi'
      exact False.elim (KP.mem_irrefl_d hEKP (e β) ((hOrdηE.mem ((he η (e β)).mpr ⟨β, hβη, rfl⟩)).transitive v hvβ (e β) hβv))
  have hSuccE : E.IsCardinalSuccessor J (e η) (e κ) := by
    refine ⟨hCardηE, (he η (e κ)).mpr ⟨κ, hκη, rfl⟩, fun γ hγCard hκγ => ?_⟩
    rcases hOrdηE.trichotomy hE.1 hγCard.1 (KP.difference_exists_d hEKP)
        (KP.intersection_exists_d hEKP (e η) γ) with hSame | hηγ | hγη
    · exact Or.inl (hE.1.eq_of_same_members (e η) γ hSame)
    · exact Or.inr hηγ
    · obtain ⟨ξ, hξη, rfl⟩ := (he η γ).mp hγη
      obtain ⟨δ, hδ⟩ := KP.exists_successor hKP ξ
      have hδη := lc_limit_succ_mem_l hKP hRegη.isLimitOrdinal hξη hδ
      have hξδ : M.mem ξ δ := (hδ ξ).mpr (Or.inr fun _ => Iff.rfl)
      obtain_dep ⟨B_δ, R_δ, hColδ⟩ := lcoll_on_exists_l hZF ω κ δ
      obtain_dep ⟨B_tail, R_tail, J_tail, hJ_tail, hColT⟩ := lcoll_tail_exists_l hZF ω κ δ η
      obtain_dep ⟨G_δ, hGδ, b_δ, hbδ, e_δ, hi_δ, he_δ, hv_δ, hOT, H_tail, hHtail, _, _, _, _,
        b_η', hbη', e_η', hv_η', _, _, _, _, e_T, _, he_T, hi_T,
        φ, φ_mem, φ_inj, φ_surj, φ_grd⟩ :=
        lcoll_factor_l hZFC hω (hRegη.isCardinal.1.transitive δ hδη) hJ_tail hColη hColδ hColT hG
      obtain_dep ⟨O_δ, _, _, _, _⟩ := lcoll_on_order_l hZF hColδ
      have hEδ := preserves_zfc_l O_δ hZFC hGδ
      let hEδZF := ZFC.models_zf_l hEδ
      let hEδKP := ZF.modelsKP hEδZF
      obtain_dep ⟨f_col, hf_col⟩ := lcoll_on_collapse_l hZFC O_δ hω hκ hColδ hGδ hbδ e_δ hi_δ he_δ hv_δ hξδ
      have hE_δT := preserves_zfc_l hOT hEδ hHtail
      let E_T := extension_l (extension_l M hZF B_δ R_δ B_δ G_δ) hEδZF (e_δ B_tail) (e_δ R_tail) (e_δ B_tail) H_tail
      let J_T := kpair_interpretation_l E_T hE_δT.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hE_δT)))
      have hf_T : E_T.IsSetInjectionFromTo J_T (e_T f_col) (e_T (e_δ ξ)) (e_T (e_δ κ)) :=
        image_injection_l (hEM := hEδ.1) (hPM := KP.exists_pair hEδKP)
          (hEN := hE_δT.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hE_δT))) e_T hi_T he_T hf_col
      let ψ : E_T.Domain → E.Domain := fun y => Classical.choose (φ_surj y)
      have hψ_spec (y : E_T.Domain) : φ (ψ y) = y := Classical.choose_spec (φ_surj y)
      have hψ_inj : Function.Injective ψ := fun y₁ y₂ h =>
        (hψ_spec y₁).symm.trans ((congrArg φ h).trans (hψ_spec y₂))
      have hψ_mem : ∀ a y, E.mem y (ψ a) ↔ ∃ x, E_T.mem x a ∧ ψ x = y := fun a y =>
        ⟨fun hy => ⟨φ y, (hψ_spec a).symm ▸ (φ_mem y (ψ a)).mp hy,
          φ_inj ((hψ_spec (φ y)).symm ▸ rfl)⟩,
         fun ⟨x, hx, hxy⟩ => (φ_mem y (ψ a)).mpr (by rw [← hxy, hψ_spec x, hψ_spec a]; exact hx)⟩
      have h_eed (x : M.Domain) : e x = e_η' x := by
        obtain_dep ⟨s, hs, _, _⟩ := zf_check_l M hZF (hG.proper b hb).1 x
        obtain_dep ⟨t, ht, _, _⟩ := zf_check_l M hZF (hG.proper b_η' hbη').1 x
        obtain_dep ⟨r, hrG, hrb, hrb'⟩ := hG.directed b b_η' hb hbη'
        exact (qval_eq_l O hZF hG (hv x s hs) (hv_η' x t ht)).mp
          ⟨r, hrG, check_force_bases_l O hZF (hG.proper b hb).1 (hG.proper b_η' hbη').1 hs ht
            (hG.proper r hrG).1 hrb hrb'⟩
      have hψ_grd (x : M.Domain) : ψ (e_T (e_δ x)) = e x :=
        (φ_inj ((hψ_spec _).trans (φ_grd x).symm)).trans (h_eed x).symm
      have hf_E : E.IsSetInjectionFromTo J (ψ (e_T f_col)) (e ξ) (e κ) :=
        hψ_grd ξ ▸ hψ_grd κ ▸ image_injection_l (hEM := hE_δT.1)
          (hPM := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hE_δT)))
          (hEN := hE.1) (hPN := KP.exists_pair hEKP) ψ hψ_inj hψ_mem hf_T
      have hEq_ξκ : E.Equinumerous J (e ξ) (e κ) := ZF.equinumerous_of_cardinalLessOrEqual hEZF J
        ⟨ψ (e_T f_col), hf_E⟩ (ZF.exists_inclusionInjection hEZF J (hγCard.1.transitive (e κ) hκγ))
      exact False.elim (hγCard.2 (e κ) hκγ (hEq_ξκ.symm hEZF J))
  have hPow_eq : ∀ Pow_κ, E.IsPowerSetOf Pow_κ (e κ) → E.Equinumerous J Pow_κ (e η) := by
    intro Pow_κ hPow
    have hη_le_Pow : E.CardinalLessOrEqual J (e η) Pow_κ := by
      obtain_dep ⟨α, F_enum, hαOrd, hF_bij⟩ := ZFC.ordinal_enum_l hE J Pow_κ
      obtain_dep ⟨ν, G_bij, hνCard, hνPow_bij⟩ := ZF.bounded_cardinal_l J hEZF hαOrd
        (ZFC.surjection_bound_l J hE hF_bij.1 hF_bij.2)
      have hνPow : E.Equinumerous J ν Pow_κ := ⟨G_bij, hνPow_bij⟩
      have hPowLess := ZF.cardinalLess_powerSet hEZF J hPow
      have hκCard := hκE.isCardinal hEZF J
      have hκν : E.mem (e κ) ν := by
        rcases hκCard.1.trichotomy hE.1 hνCard.1 (KP.difference_exists_d hEKP)
            (KP.intersection_exists_d hEKP (e κ) ν) with hSame | hκν | hνκ
        · exact False.elim (hPowLess.2 ((hE.1.eq_of_same_members (e κ) ν hSame) ▸ hνPow))
        · exact hκν
        · obtain_dep ⟨g_inv, hg_inv⟩ := hνPow.symm hEZF J
          obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hEZF J (hκCard.1.transitive ν hνκ)
          exact False.elim (hPowLess.2 (ZF.equinumerous_of_cardinalLessOrEqual hEZF J
            (ZF.exists_singletonInjectionToPowerSet hEZF J hPow)
            (ZF.exists_compositionInjection hEZF J hg_inv.1 hinc)))
      have hη_le_ν : E.CardinalLessOrEqual J (e η) ν := (hSuccE.2.2 ν hνCard hκν).elim
        (fun eEq => by rw [eEq]; exact ZF.exists_identityBijection hEZF J ν |>.imp fun _ hf => hf.1)
        (fun hην => ZF.exists_inclusionInjection hEZF J (hνCard.1.transitive (e η) hην))
      obtain ⟨f₁, hf₁⟩ := hη_le_ν
      obtain ⟨f₂, hf₂⟩ := hνPow
      exact ZF.exists_compositionInjection hEZF J hf₁ hf₂.1
    have hPow_le_η : E.CardinalLessOrEqual J Pow_κ (e η) := by
      obtain_dep ⟨P_B, hPB⟩ := ZF.exists_powerSet hZF B_η
      let ρU : Env M 2 := (⟨fun _ => κ, fun _ => κ⟩ : Env M 1).push P_B
      let φU : UnarySchema 2 := { code := closedₛ Formula.isFunctionFromTo kpair_convention_l .newest (.bound 2) (.bound 1) }
      obtain_dep ⟨U_nice, hU'⟩ := ZF.separation_exists_d hZF φU ρU V_η
      have hU f : M.mem f U_nice ↔ M.mem f V_η ∧ M.IsSetFunctionFromTo I f κ P_B := by
        refine (hU' f).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φU, ρU, Formula.satisfies_isFunctionFromTo_iff I hZF.1,
          Definitional.Term.eval_newest, Term.eval_bound]
        rfl
      obtain ⟨g_Vη, hg_Vη⟩ := ZFC.inaccessible_enumeration_l I hZFC hω hωη hRegη hStrη hVη
      obtain_dep ⟨g_inv, hg_inv⟩ := ZF.exists_inverseBijection hZF I hg_Vη
      obtain_dep ⟨inc_U, hinc_U⟩ := ZF.exists_inclusionInjection hZF I fun f hf => ((hU f).mp hf).1
      obtain_dep ⟨g_U, hg_U⟩ := ZF.exists_compositionInjection hZF I hinc_U hg_inv.1
      have hg_U_E : E.IsSetInjectionFromTo J (e g_U) (e U_nice) (e η) :=
        image_injection_l (hEM := hZF.1) (hPM := KP.exists_pair hKP) (hEN := hE.1) (hPN := KP.exists_pair hEKP)
          e hi he hg_U
      have hGnd : ∀ a, Gval_d M B_η R_η B_η G a (e a) := fun a =>
        let ⟨s, hs, _, _⟩ := zf_check_l M hZF (hG.proper b hb).1 a
        ⟨b, s, hb, hs, hv a s hs⟩
      obtain_dep ⟨G_set, hGset, _⟩ := hG.value_set_l hZF O e hGnd
      let ρEval : Env E 2 := (⟨fun _ => e κ, fun _ => e κ⟩ : Env E 1).push G_set
      let φEval : BinarySchema 2 := {
        code := closedₛ .forallE (.iff (.mem .newest (.bound 1))
          (.conj (.mem .newest (.bound 4)) (.existsE (.existsE (.conj
            (Formula.orderedPairMem kpair_convention_l (.bound 2) (.bound 1) (.bound 4))
            (.conj (.mem .newest (.bound 1)) (.mem .newest (.bound 5)))))))) }
      have hφEval f' X' : φEval.denote ρEval f' X' ↔ ∀ γ', E.mem γ' X' ↔
          E.mem γ' (e κ) ∧ ∃ A' p', E.PairMember J γ' A' f' ∧ E.mem p' A' ∧ E.mem p' G_set := by
        simp only [schema_eval, φEval, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
          Formula.satisfies_mem_iff, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
          Formula.satisfies_orderedPairMem_iff J, Definitional.Term.eval_newest, Term.eval_bound]
        rfl
      obtain_dep ⟨Eval, hEvalFn, hEvalSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hEZF J φEval ρEval
        (source := e U_nice) (target := Pow_κ)
        (fun f' _ => by
          let φS : UnarySchema 3 := {
            code := closedₛ .existsE (.existsE (.conj
              (Formula.orderedPairMem kpair_convention_l (.bound 2) (.bound 1) (.bound 3))
              (.conj (.mem .newest (.bound 1)) (.mem .newest (.bound 4))))) }
          let ρS : Env E 3 := ((⟨fun _ => e κ, fun _ => e κ⟩ : Env E 1).push G_set).push f'
          obtain_dep ⟨X', hX'⟩ := ZF.separation_exists_d hEZF φS ρS (e κ)
          refine ⟨X', (hφEval f' X').mpr fun γ' => (hX' γ').trans (and_congr_right fun _ => ?_)⟩
          simp only [schema_read, φS, ρS, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
            Formula.satisfies_orderedPairMem_iff J, Formula.satisfies_mem_iff,
            Definitional.Term.eval_newest, Term.eval_bound]
          rfl)
        (fun f' _ X₁ X₂ h1 h2 => hE.1.eq_of_same_members X₁ X₂ fun γ' =>
          ((hφEval f' X₁).mp h1 γ').trans ((hφEval f' X₂).mp h2 γ').symm)
        (fun _ X' _ h => (hPow X').mpr fun γ' hγ' => (((hφEval _ X').mp h γ').mp hγ').1)
      obtain_dep ⟨hBsubV, _⟩ := lcoll_v_eta_equinum_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη
      have hEvalSurj : E.IsSetSurjectiveOnto J Eval (e U_nice) Pow_κ := fun X hXPow => by
        obtain_dep ⟨τ_X, _, hτ_X⟩ := value_name_l X
        let ρA : Env M 5 := ((((⟨fun _ => B_η, fun _ => B_η⟩ : Env M 1).push R_η).push B_η).push b).push τ_X
        let φA : BinarySchema 5 := {
          code := closedₛ .conj (antichain_m (.bound 6) (.bound 5) (.bound 4) .newest)
            (.conj (.forallE (.imp (.mem .newest (.bound 1))
                (.conj (.mem .newest (.bound 7)) (.conj (.neg (Formula.extensionalEq .newest (.bound 5)))
                  (.existsE (.conj (check_m (.bound 5) (.bound 3) .newest)
                    (mem_force_m (.bound 8) (.bound 7) (.bound 6) (.bound 1) .newest (.bound 4))))))))
              (.forallE (.imp (.mem .newest (.bound 7)) (.imp (.neg (Formula.extensionalEq .newest (.bound 5)))
                (.imp (.existsE (.conj (check_m (.bound 5) (.bound 3) .newest)
                    (mem_force_m (.bound 8) (.bound 7) (.bound 6) (.bound 1) .newest (.bound 4))))
                  (.existsE (.conj (.mem .newest (.bound 2))
                    (cmp_m (.bound 8) (.bound 7) (.bound 6) (.bound 1) .newest)))))))) }
        have hφA γ A : φA.denote ρA γ A ↔ Antichain_d M B_η R_η B_η A ∧
            (∀ a, M.mem a A → M.mem a B_η ∧ a ≠ B_η ∧
              ∃ s, Check_d M b γ s ∧ Mem_force_d M B_η R_η B_η a s τ_X) ∧
            (∀ q, M.mem q B_η → q ≠ B_η →
              (∃ s, Check_d M b γ s ∧ Mem_force_d M B_η R_η B_η q s τ_X) →
              ∃ a, M.mem a A ∧ Cmp_d M B_η R_η B_η q a) := by
          simp only [schema_eval, φA, Formula.satisfies_conj_iff, antichain_sat_l M hZF.1,
            Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
            Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
            Formula.satisfies_exists_iff, check_sat_l M hZF.1, mem_force_sat_l M hZF.1, cmp_sat_l M hZF.1,
            Definitional.Term.eval_newest, Term.eval_bound]
          rfl
        obtain_dep ⟨f_X, hfX_fn, hfX_spec⟩ := ZFC.uniformize_formula_l I hZFC φA ρA (X := κ) (Y := V_η) (fun γ _ => by
          let φD : UnarySchema 6 := {
            code := closedₛ .conj (.neg (Formula.extensionalEq .newest (.bound 4)))
              (.existsE (.conj (check_m (.bound 4) (.bound 2) .newest)
                (mem_force_m (.bound 7) (.bound 6) (.bound 5) (.bound 1) .newest (.bound 3)))) }
          obtain ⟨D_γ, hD_γ'⟩ := ZF.separation_exists_d hZF φD (ρA.push γ) B_η
          have hD_γ p : M.mem p D_γ ↔ M.mem p B_η ∧ p ≠ B_η ∧
              ∃ s, Check_d M b γ s ∧ Mem_force_d M B_η R_η B_η p s τ_X := by
            refine (hD_γ' p).trans (and_congr_right fun _ => ?_)
            simp only [schema_read, φD, ρA, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
              Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_exists_iff,
              check_sat_l M hZF.1, mem_force_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
            rfl
          obtain_dep ⟨A_γ, hA_sub, hA_anti, hA_max⟩ := antichain_subset_l hZFC O D_γ
          have hA_Vsub : M.MemberSubset A_γ V_η := fun a ha => hBsubV a ((hD_γ a).mp (hA_sub a ha)).1
          have hA_V : M.mem A_γ V_η := lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη hA_Vsub
            (lcoll_eta_cc_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη hA_anti)
          exact ⟨A_γ, hA_V, (hφA γ A_γ).mpr ⟨hA_anti, fun a ha => (hD_γ a).mp (hA_sub a ha),
            fun q hqB hqne hqf => hA_max q ((hD_γ q).mpr ⟨hqB, hqne, hqf⟩) hqB hqne⟩⟩)
        have hfX_V : M.MemberSubset f_X V_η := fun w hw => by
          obtain_dep ⟨γ, A, hγA⟩ := hfX_fn.1.1 w hw
          obtain_dep ⟨α₁, V₁, hα₁, hV₁, hγV₁⟩ := (ZF.v_limit_mem_l I hZF hVη hRegη.isLimitOrdinal.2.2 γ).mp
            (ZF.v_ordinal_mem_l I hZF hVη (hRegη.isCardinal.1.transitive κ hκη γ
              (hfX_fn.input_mem_of_pairMember ⟨w, hγA, hw⟩)))
          obtain_dep ⟨α₂, V₂, hα₂, hV₂, hAV₂⟩ := (ZF.v_limit_mem_l I hZF hVη hRegη.isLimitOrdinal.2.2 A).mp
            (hfX_fn.output_mem_of_pairMember ⟨w, hγA, hw⟩)
          exact lc_v_kpair_mem_l hZF hRegη.isLimitOrdinal hVη hα₁ hV₁ hγV₁ hα₂ hV₂ hAV₂
            ((lc_kpair_iff_l hZF.1 I w γ A).mp hγA)
        have hfX_le_κ : M.CardinalLessOrEqual I f_X κ := by
          let φK : BinarySchema 1 := {
            code := closedₛ .existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 3))
              (kpair_m (.bound 1) (.bound 2) .newest)) }
          have hφK γ w : φK.denote ⟨fun _ => f_X, fun _ => f_X⟩ γ w ↔
              ∃ A, M.PairMember I γ A f_X ∧ KPair_d M w γ A := by
            simp only [schema_eval, φK, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
              Formula.satisfies_orderedPairMem_iff I, kpair_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
            rfl
          obtain_dep ⟨Fk, hFkFn, hFkSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φK ⟨fun _ => f_X, fun _ => f_X⟩
            (source := κ) (target := f_X)
            (fun γ hγ => let ⟨A, _, hγA⟩ := hfX_fn.2.2 γ hγ; let ⟨w, hCw, hw⟩ := hγA;
              ⟨w, (hφK γ w).mpr ⟨A, hγA, (lc_kpair_iff_l hZF.1 I w γ A).mp hCw⟩⟩)
            (fun γ _ w₁ w₂ h1 h2 => by
              obtain_dep ⟨A₁, hγA₁, hKw1⟩ := (hφK γ w₁).mp h1
              obtain_dep ⟨A₂, hγA₂, hKw2⟩ := (hφK γ w₂).mp h2
              have hAeq := hfX_fn.1.2 γ A₁ A₂ hγA₁ hγA₂
              subst A₂
              exact kpair_unique_l M hZF.1 hKw1 hKw2)
            (fun γ w _ h => let ⟨A, ⟨w', hCw', hw'⟩, hKw⟩ := (hφK γ w).mp h
              have : w = w' := kpair_unique_l M hZF.1 hKw ((lc_kpair_iff_l hZF.1 I w' γ A).mp hCw')
              this ▸ hw')
          exact ZFC.surjection_bound_l I hZFC hFkFn fun w hw => by
            obtain_dep ⟨γ, A, hCw⟩ := hfX_fn.1.1 w hw
            have hγ := hfX_fn.input_mem_of_pairMember ⟨w, hCw, hw⟩
            exact ⟨γ, hγ, (hFkSpec γ w).mpr ⟨hγ, (hφK γ w).mpr ⟨A, ⟨w, hCw, hw⟩, (lc_kpair_iff_l hZF.1 I w γ A).mp hCw⟩⟩⟩
        obtain_dep ⟨fk, hfk⟩ := hfX_le_κ
        obtain ⟨fkη, hfkη⟩ := ZF.exists_inclusionInjection hZF I (hRegη.isCardinal.1.transitive.memberSubset hκη)
        have hfX_lt_η : M.CardinalLess I f_X η :=
          ⟨ZF.exists_compositionInjection hZF I hfk hfkη, fun hEq =>
            let ⟨g_eq, hg_eq⟩ := hEq.symm hZF I
            hRegη.isCardinal.2 κ hκη (ZF.equinumerous_of_cardinalLessOrEqual hZF I
              (ZF.exists_inclusionInjection hZF I (hRegη.isCardinal.1.transitive.memberSubset hκη))
              (ZF.exists_compositionInjection hZF I hg_eq.1 hfk))⟩
        have hfX_U : M.mem f_X U_nice := (hU f_X).mpr ⟨lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη hfX_V hfX_lt_η,
          hfX_fn.1, hfX_fn.2.1, fun γ hγκ => let ⟨A, _, hγA⟩ := hfX_fn.2.2 γ hγκ;
            ⟨A, (hPB A).mpr fun a ha => (((hφA γ A).mp (hfX_spec γ A hγA)).2.1 a ha).1, hγA⟩⟩
        obtain_dep ⟨X', _, hFX'⟩ := hEvalFn.2.2 (e f_X) ((he U_nice (e f_X)).mpr ⟨f_X, hfX_U, rfl⟩)
        have hfX_kpair : ∀ p, M.mem p f_X → ∃ γ A, KPair_d M p γ A := fun p hp =>
          let ⟨γ, A, hC⟩ := hfX_fn.1.1 p hp; ⟨γ, A, (lc_kpair_iff_l hZF.1 I p γ A).mp hC⟩
        have hEqXX' : X' = X := hE.1.eq_of_same_members X' X fun γ' => by
          have hSpec := (hφEval (e f_X) X').mp ((hEvalSpec (e f_X) X').mp hFX').2 γ'
          refine hSpec.trans ⟨?_, ?_⟩
          · rintro ⟨hγ'κ, A', p', hγA', hpA', hpG'⟩
            obtain ⟨γ, _, rfl⟩ := (he κ γ').mp hγ'κ
            obtain ⟨p₀, hp₀G, rfl⟩ := (hGset p').mp hpG'
            obtain_dep ⟨γ₀, A, hγ₀A, hEqγ, rfl⟩ := (image_entries_l e he hfX_kpair (e γ) A').mp
              ((lc_pm_iff_l hE.1 J (e f_X) (e γ) A').mp hγA')
            have hγeq : γ₀ = γ := hi hEqγ
            subst γ₀
            obtain_dep ⟨p₁, hp₁A, hpeq⟩ := (he A (e p₀)).mp hpA'
            have hp₁eq : p₁ = p₀ := hi hpeq
            subst p₁
            obtain_dep ⟨_, _, s, hs, hForce⟩ := ((hφA γ A).mp (hfX_spec γ A
              ((lc_pm_iff_l hZF.1 I f_X γ A).mpr hγ₀A))).2.1 p₀ hp₁A
            exact (qval_mem_forcing_l O hZF hG (hv γ s hs) hτ_X).mp ⟨p₀, hp₀G, hForce⟩
          · intro hγX
            obtain ⟨γ, hγκ, rfl⟩ := (he κ γ').mp ((hPow X).mp hXPow γ' hγX)
            obtain_dep ⟨s, hs, _, _⟩ := zf_check_l M hZF (hG.proper b hb).1 γ
            obtain_dep ⟨r, hrG, hrF⟩ := (qval_mem_forcing_l O hZF hG (hv γ s hs) hτ_X).mpr hγX
            obtain_dep ⟨A, _, hγA⟩ := hfX_fn.2.2 γ hγκ
            let φM : UnarySchema 4 := {
              code := closedₛ .existsE (.conj (.mem .newest (.bound 2)) (below_m (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest)) }
            let ρM : Env M 4 := (((⟨fun _ => B_η, fun _ => B_η⟩ : Env M 1).push R_η).push B_η).push A
            obtain_dep ⟨D_m, hDm⟩ := ZF.separation_exists_d hZF φM ρM B_η
            have hDm_spec p : M.mem p D_m ↔ M.mem p B_η ∧ ∃ a, M.mem a A ∧ Below_d M B_η R_η B_η p a := by
              refine (hDm p).trans (and_congr_right fun _ => ?_)
              simp only [schema_read, φM, ρM, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
                Formula.satisfies_mem_iff, below_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
              rfl
            have hd_r : Dense_d M B_η R_η B_η (fun p => M.mem p D_m) r := by
              intro q hqr
              have hqF := (regular_mem_l O s τ_X).1 r q (hG.proper r hrG).1 hqr hrF
              obtain_dep ⟨a, haA, u, huq, hua⟩ := ((hφA γ A).mp (hfX_spec γ A hγA)).2.2 q hqr.1 hqr.2.1 ⟨s, hs, hqF⟩
              exact ⟨u, huq, (hDm_spec u).mpr ⟨huq.1, a, haA, huq.1, huq.2.1, hua⟩⟩
            obtain_dep ⟨u, huG, huDm⟩ := hG.meets r hrG D_m hd_r
            obtain_dep ⟨_, a, haA, hua⟩ := (hDm_spec u).mp huDm
            have haG := hG.upward u a huG (((hφA γ A).mp (hfX_spec γ A hγA)).2.1 a haA).1 hua.2.2
            exact_pack ⟨(he κ (e γ)).mpr ⟨γ, hγκ, rfl⟩, e A, e a,
              (lc_pm_iff_l hE.1 J (e f_X) (e γ) (e A)).mpr
                ((image_entry_iff_l e hi he (KP.exists_pair hKP) hE.1 γ A f_X).mp
                  ((lc_pm_iff_l hZF.1 I f_X γ A).mp hγA)),
              (he A (e a)).mpr ⟨a, haA, rfl⟩, (hGset (e a)).mpr ⟨a, haG, rfl⟩⟩
        exact ⟨e f_X, (he U_nice (e f_X)).mpr ⟨f_X, hfX_U, rfl⟩, hEqXX' ▸ hFX'⟩
      obtain_dep ⟨k_Eval, hk_Eval⟩ := ZFC.surjection_bound_l J hE hEvalFn hEvalSurj
      exact ZF.exists_compositionInjection hEZF J hk_Eval hg_U_E
    exact ZF.equinumerous_of_cardinalLessOrEqual hEZF J hPow_le_η hη_le_Pow
  exact_pack ⟨hE, hωE, hκE, hRegηE, hSuccE, hPow_eq, hStat⟩

end CollapseCardinals

section TailPreservation

private theorem iso_stationary_l {E₁ E₂ : Structure.{u}} (φ : E₁.Domain → E₂.Domain)
    (hMem : ∀ x y, E₁.mem x y ↔ E₂.mem (φ x) (φ y))
    (hSurj : Function.Surjective φ) {κ S : E₁.Domain} :
    Oc_stationary_d (φ κ) (φ S) ↔ Oc_stationary_d κ S := by
  let ψ : E₂.Domain → E₁.Domain := fun y => Classical.choose (hSurj y)
  have hψ (y : E₂.Domain) : φ (ψ y) = y := Classical.choose_spec (hSurj y)
  have hMemR (x : E₁.Domain) (y : E₂.Domain) : E₁.mem x (ψ y) ↔ E₂.mem (φ x) y := by
    rw [hMem x (ψ y), hψ y]
  have hMemL (x : E₂.Domain) (y : E₁.Domain) : E₁.mem (ψ x) y ↔ E₂.mem x (φ y) := by
    rw [hMem (ψ x) y, hψ x]
  have hMemLL (x y : E₂.Domain) : E₁.mem (ψ x) (ψ y) ↔ E₂.mem x y := by
    rw [hMem (ψ x) (ψ y), hψ x, hψ y]
  have hψ_acc (C₂ : E₂.Domain) (β : E₁.Domain) :
      Oc_acc_d (ψ C₂) β ↔ Oc_acc_d C₂ (φ β) := by
    refine and_congr ?_ ?_
    · exact ⟨fun ⟨x, hx₁, hx₂⟩ => ⟨φ x, (hMem x β).mp hx₁, (hMemR x C₂).mp hx₂⟩,
        fun ⟨y, hy₁, hy₂⟩ => ⟨ψ y, (hMemL y β).mpr hy₁, (hMemLL y C₂).mpr hy₂⟩⟩
    · refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
      · obtain_dep ⟨z, hzx, hxb, hzC⟩ := h (ψ x) ((hMemL x β).mpr hx)
        exact ⟨φ z, (hMem z β).mp hzx, (hMemL x z).mp hxb, (hMemR z C₂).mp hzC⟩
      · obtain_dep ⟨z, hzx, hxb, hzC⟩ := h (φ x) ((hMem x β).mp hx)
        exact ⟨ψ z, (hMemL z β).mpr hzx, (hMemR x z).mpr hxb, (hMemLL z C₂).mpr hzC⟩
  have hφ_acc (C₁ : E₁.Domain) (β : E₁.Domain) :
      Oc_acc_d C₁ β ↔ Oc_acc_d (φ C₁) (φ β) := by
    have he := hψ_acc (φ C₁) β
    have hψC : ∀ x, E₁.mem x (ψ (φ C₁)) ↔ E₁.mem x C₁ := fun x =>
      (hMem x (ψ (φ C₁))).trans (by rw [hψ (φ C₁)]; exact (hMem x C₁).symm)
    refine ⟨fun h => he.mp ?_, fun h => ?_⟩
    · exact ⟨let ⟨x, hx₁, hx₂⟩ := h.1; ⟨x, hx₁, (hψC x).mpr hx₂⟩,
        fun x hx => let ⟨z, hzx, hxz, hzC⟩ := h.2 x hx; ⟨z, hzx, hxz, (hψC z).mpr hzC⟩⟩
    · have h' := he.mpr h
      exact ⟨let ⟨x, hx₁, hx₂⟩ := h'.1; ⟨x, hx₁, (hψC x).mp hx₂⟩,
        fun x hx => let ⟨z, hzx, hxz, hzC⟩ := h'.2 x hx; ⟨z, hzx, hxz, (hψC z).mp hzC⟩⟩
  refine ⟨fun ⟨hSub₂, hStat₂⟩ => ⟨fun x hx => (hMem x κ).mpr (hSub₂ (φ x) ((hMem x S).mp hx)),
      fun C₁ hC₁ => ?_⟩,
    fun ⟨hSub₁, hStat₁⟩ => ⟨fun y hy => ?_, fun C₂ hC₂ => ?_⟩⟩
  · have hC₂ : Oc_club_d (φ κ) (φ C₁) :=
      ⟨⟨fun y hy => (hMemL y κ).mp (hC₁.1.1 (ψ y) ((hMemL y C₁).mpr hy)),
        fun y hy hAcc => (hMemL y C₁).mp
          (hC₁.1.2 (ψ y) ((hMemL y κ).mpr hy) ((hφ_acc C₁ (ψ y)).mpr (by rw [hψ y]; exact hAcc)))⟩,
       fun y hy => let ⟨β, hβC, hyβ⟩ := hC₁.2 (ψ y) ((hMemL y κ).mpr hy)
        ⟨φ β, (hMem β C₁).mp hβC, (hMemL y β).mp hyβ⟩⟩
    obtain_dep ⟨y, hyS, hyC⟩ := hStat₂ (φ C₁) hC₂
    exact ⟨ψ y, (hMemL y S).mpr hyS, (hMemL y C₁).mpr hyC⟩
  · obtain ⟨x, rfl⟩ := hSurj y
    exact (hMem x κ).mp (hSub₁ x ((hMem x S).mpr hy))
  · have hC₁ : Oc_club_d κ (ψ C₂) :=
      ⟨⟨fun x hx => (hMem x κ).mpr (hC₂.1.1 (φ x) ((hMemR x C₂).mp hx)),
        fun x hx hAcc => (hMemR x C₂).mpr (hC₂.1.2 (φ x) ((hMem x κ).mp hx) ((hψ_acc C₂ x).mp hAcc))⟩,
       fun x hx => let ⟨β, hβC, hxβ⟩ := hC₂.2 (φ x) ((hMem x κ).mp hx)
        ⟨ψ β, (hMemLL β C₂).mpr hβC, (hMemR x β).mpr hxβ⟩⟩
    obtain_dep ⟨x, hxS, hxC⟩ := hStat₁ (ψ C₂) hC₁
    exact ⟨φ x, (hMem x S).mp hxS, (hMemR x C₂).mp hxC⟩

/-- 沿因子分解 `E_η ≃ E_α[H_tail]` 传递平稳性：`S_η` 在 `E_η` 中于 `e_η(κ)` 上平稳，
当且仅当对应集合 `S_α` 在中间模型 `E_α` 中于 `e_α(κ)` 上平稳。 -/
theorem lcoll_tail_stationary_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ α η B_η R_η B_α R_α B_tail R_tail b_η b_α : M.Domain}
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (hColα : Lcoll_on_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ α B_α R_α)
    (O_η : Cond_order_d M B_η R_η B_η) {G_η : M.Domain → Prop} (hGη : Generic_d M B_η R_η B_η G_η)
    (hbη : G_η b_η)
    (e_η : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G_η).Domain)
    (hv_η : ∀ a s, Check_d M b_η a s → Qval_d M B_η R_η B_η G_η s (e_η a))
    {G_α : M.Domain → Prop} (hGα : Generic_d M B_α R_α B_α G_α)
    (hbα : G_α b_α)
    (e_α : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).Domain)
    (hi_α : Function.Injective e_α)
    (he_α : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).mem y (e_α a) ↔ ∃ x, M.mem x a ∧ e_α x = y)
    (hv_α : ∀ a s, Check_d M b_α a s → Qval_d M B_α R_α B_α G_α s (e_α a))
    (O_T : Cond_order_d (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α) (e_α B_tail) (e_α R_tail) (e_α B_tail))
    {H_tail : (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).Domain → Prop}
    (hHtail : Generic_d (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α) (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail)
    (hClosedT : Closed_d (kpair_interpretation_l _ (preserves_zfc_l (lcoll_on_order_l (ZFC.models_zf_l hZFC) hColα).1 hZFC hGα).1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l (preserves_zfc_l (lcoll_on_order_l (ZFC.models_zf_l hZFC) hColα).1 hZFC hGα)))))
      (e_α B_tail) (e_α R_tail) (e_α B_tail) (e_α ω))
    {b_η' : M.Domain} (hbη' : G_η b_η')
    (e_η' : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G_η).Domain)
    (hv_η' : ∀ a s, Check_d M b_η' a s → Qval_d M B_η R_η B_η G_η s (e_η' a))
    {b_T : (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).Domain} (hbT : H_tail b_T)
    (e_T : (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).Domain →
      (extension_l (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α)
        (ZFC.models_zf_l (preserves_zfc_l (lcoll_on_order_l (ZFC.models_zf_l hZFC) hColα).1 hZFC hGα))
        (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).Domain)
    (hi_T : Function.Injective e_T)
    (he_T : ∀ a y, (extension_l (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α)
      (ZFC.models_zf_l (preserves_zfc_l (lcoll_on_order_l (ZFC.models_zf_l hZFC) hColα).1 hZFC hGα))
      (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).mem y (e_T a) ↔ ∃ x, (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).mem x a ∧ e_T x = y)
    (hv_T : ∀ a s, Check_d _ b_T a s →
      Qval_d _ (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail s (e_T a))
    (φ : (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G_η).Domain →
      (extension_l (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α)
        (ZFC.models_zf_l (preserves_zfc_l (lcoll_on_order_l (ZFC.models_zf_l hZFC) hColα).1 hZFC hGα))
        (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).Domain)
    (φ_mem : ∀ x y, (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G_η).mem x y ↔
      (extension_l (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α)
        (ZFC.models_zf_l (preserves_zfc_l (lcoll_on_order_l (ZFC.models_zf_l hZFC) hColα).1 hZFC hGα))
        (e_α B_tail) (e_α R_tail) (e_α B_tail) H_tail).mem (φ x) (φ y))
    (φ_surj : Function.Surjective φ)
    (φ_grd : ∀ a, φ (e_η' a) = e_T (e_α a))
    {S_η} {S_α} (hMatch : φ S_η = e_T S_α) :
    Oc_stationary_d (e_η κ) S_η ↔ Oc_stationary_d (e_α κ) S_α := by
  let _ := hColη
  let hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨O_α, _, _, _, _⟩ := lcoll_on_order_l hZF hColα
  obtain_dep ⟨hEα, hωEα, hκEα, _, _⟩ := lcoll_on_preserves_omega1_stationary_l hZFC O_α hω hκ
    (lcoll_on_closed_l hZFC hω hColα).1 hGα hbα e_α hi_α he_α hv_α
  obtain_dep ⟨_, _, _, hTailStat, _⟩ := lcoll_on_preserves_omega1_stationary_l hEα O_T hωEα hκEα hClosedT
    hHtail hbT e_T hi_T he_T hv_T
  have hκEq : e_η κ = e_η' κ := by
    obtain_dep ⟨s, hs, _, _⟩ := zf_check_l M hZF (hGη.proper b_η hbη).1 κ
    obtain_dep ⟨t, ht, _, _⟩ := zf_check_l M hZF (hGη.proper b_η' hbη').1 κ
    obtain_dep ⟨r, hrG, hrb, hrb'⟩ := hGη.directed b_η b_η' hbη hbη'
    exact (qval_eq_l O_η hZF hGη (hv_η κ s hs) (hv_η' κ t ht)).mp
      ⟨r, hrG, check_force_bases_l O_η hZF (hGη.proper b_η hbη).1 (hGη.proper b_η' hbη').1 hs ht
        (hGη.proper r hrG).1 hrb hrb'⟩
  have hκ₂ : φ (e_η κ) = e_T (e_α κ) := (congrArg φ hκEq).trans (φ_grd κ)
  have hIso := iso_stationary_l φ φ_mem φ_surj (κ := e_η κ) (S := S_η)
  rw [hκ₂, hMatch] at hIso
  exact hIso.symm.trans (hTailStat S_α)

end TailPreservation

end YesMetaZFC.SetTheory.Pmax.Prep