import YesMetaZFC.SetTheory.Pmax.Prep.LevyCollapse
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import YesMetaZFC.SetTheory.InaccessibleEnumeration
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Ideal.Nonstationary
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
import YesMetaZFC.Model.Forcing.CCC.Bounds
import YesMetaZFC.Model.Forcing.Stage.AntichainChoice
import YesMetaZFC.Model.Forcing.Extension.FunctionNames

/-! # Woodin 阶上的 Lévy 坍缩秩界与 `< η`-链条件

在 Woodin 基数 `η` 上证明 `Coll(ω₁, < η)` 的前期组合性质：
1. `woodin_inaccessible_above_omega1_l`：由 `Woodin_d I η` 与 `ω₁ = h(ω)` 导出 `η` 强不可达且 `κ ∈ η`；
2. `lcoll_v_eta_equinum_l`：条件集满足 `B_η ⊆ V_η` 且 `B_η ≈ η`；
3. `oc_cof_gt_omega_stationary_l` 与 `lcoll_eta_cc_l`：在 `η` 上共尾度大于 `ω` 的序数集平稳，
   结合 Fodor 引理与 `< η`-完备性证明 `Coll(ω₁, < η)` 满足 `< η`-链条件（任意反链基数 `< η`）。

基数算术 `(NS1)` 与尾部平稳性保持见 `LevyCardinals.lean`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.InnerModel
universe u

section CardinalsAndRank

private theorem lcc_kpair_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (q a b : M.Domain) :
    I.Codes q a b ↔ KPair_d M q a b := by
  let σ : Env M 3 := ((⟨fun _ => q, fun _ => q⟩ : Env M 1).push a).push b
  exact (I.satisfies_code_iff σ (.bound 2) (.bound 1) .newest).symm.trans
    (kpair_sat_l M hE σ (.bound 2) (.bound 1) .newest)

private theorem lcc_pm_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (F a b : M.Domain) :
    M.PairMember I a b F ↔ Entry_d M a b F :=
  ⟨fun ⟨q, hC, hq⟩ => ⟨q, (lcc_kpair_iff_l hE I q a b).mp hC, hq⟩,
   fun ⟨q, hK, hq⟩ => ⟨q, (lcc_kpair_iff_l hE I q a b).mpr hK, hq⟩⟩

/-- 在极限序数内比较两个成员并取较大者。 -/
private theorem limit_max_mem_l {M : Structure.{u}} (hE : Extensional M) {η a b : M.Domain}
    (hLim : M.IsLimitOrdinal η) (ha : M.mem a η) (hb : M.mem b η) :
    ∃ m, M.mem m η ∧ (M.mem a m ∨ a = m) ∧ (M.mem b m ∨ b = m) := by
  rcases hLim.1.wellOrder.linear.compare a ha b hb with hEq | hab | hba
  · exact ⟨b, hb, Or.inr (hE.eq_of_same_members a b hEq), Or.inr rfl⟩
  · exact ⟨b, hb, Or.inl hab, Or.inr rfl⟩
  · exact ⟨a, ha, Or.inr rfl, Or.inl hba⟩

/-- 若 `a, b ∈ V_{α₀}`（`α₀ ∈ θ` 且 `θ` 为极限序数），则 Kuratowski 有序对 `⟨a, b⟩` 落入 `V_{α₂}`。 -/
private theorem v_kpair_step_mem_l {M : Structure.{u}} (hZF : M.Models ZF)
    {θ α₀ V₀ : M.Domain} (hLim : M.IsLimitOrdinal θ) (hα₀ : M.mem α₀ θ)
    (hV₀ : V_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α₀ V₀) :
    ∃ α₂ V₂, M.mem α₂ θ ∧ M.mem α₀ α₂ ∧
      V_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α₂ V₂ ∧
      (∀ x, M.mem x V₀ → M.mem x V₂) ∧
      ∀ p a b, KPair_d M p a b → M.mem a V₀ → M.mem b V₀ → M.mem p V₂ := by
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  obtain_dep ⟨α₁, hα₁θ, h01⟩ := hLim.2.2 α₀ hα₀
  obtain_dep ⟨α₂, hα₂θ, h12⟩ := hLim.2.2 α₁ hα₁θ
  obtain ⟨V₁, hV₁⟩ := ZF.v_exists_l I hZF (hLim.1.mem hα₁θ)
  obtain ⟨V₂, hV₂⟩ := ZF.v_exists_l I hZF (hLim.1.mem hα₂θ)
  have h02 := (hLim.1.mem hα₂θ).transitive α₁ h12 α₀ h01
  have hV02 : ∀ x, M.mem x V₀ → M.mem x V₂ := fun x hx =>
    ZF.v_mono_l I hZF hV₀ hV₂ ((hLim.1.mem hα₂θ).transitive.memberSubset h02) x hx
  refine_pack ⟨α₂, V₂, hα₂θ, h02, hV₂, hV02, fun p a b hKp ha hb => ?_⟩
  obtain_dep ⟨s₁, s₂, hs₁, hs₂, hp⟩ := hKp
  have hs₁V : M.mem s₁ V₁ := (ZF.v_unfold_l I hZF hV₁ s₁).mpr
    ⟨α₀, V₀, h01, hV₀, fun z hz => (hs₁ z).mp hz ▸ ha⟩
  have hs₂V : M.mem s₂ V₁ := (ZF.v_unfold_l I hZF hV₁ s₂).mpr
    ⟨α₀, V₀, h01, hV₀, fun z hz => ((hs₂ z).mp hz).elim (fun e => e ▸ ha) (fun e => e ▸ hb)⟩
  exact (ZF.v_unfold_l I hZF hV₂ p).mpr ⟨α₁, V₁, h12, hV₁, fun s hs =>
    ((hp s).mp hs).elim (fun e => e ▸ hs₁V) (fun e => e ▸ hs₂V)⟩

/-- 在极限序数 `θ` 内，任意 `S ⊆ V_{α₀}` 均作为成员落入 `V_θ`。 -/
private theorem v_subset_mem_next_l {M : Structure.{u}} (hZF : M.Models ZF)
    {θ α₀ V₀ V_θ S : M.Domain} (hLim : M.IsLimitOrdinal θ) (hα₀ : M.mem α₀ θ)
    (hV₀ : V_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α₀ V₀)
    (hVθ : V_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) θ V_θ)
    (hSub : M.MemberSubset S V₀) : M.mem S V_θ := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨α₁, hα₁θ, h01⟩ := hLim.2.2 α₀ hα₀
  obtain ⟨V₁, hV₁⟩ := ZF.v_exists_l I hZF (hLim.1.mem hα₁θ)
  have hSV₁ : M.mem S V₁ := (ZF.v_unfold_l I hZF hV₁ S).mpr ⟨α₀, V₀, h01, hV₀, hSub⟩
  exact v_transitive_l I hVθ V₁ (ZF.v_mem_l I hZF hV₁ hVθ hα₁θ) S hSV₁

/-- 在极限序数 `η` 内，任意成员的后继仍属于 `η`。 -/
private theorem limit_succ_mem_l {M : Structure.{u}} (hKP : M.Models KP) {η α s : M.Domain}
    (hLim : M.IsLimitOrdinal η) (hα : M.mem α η) (hs : M.SuccessorOf s α) : M.mem s η := by
  obtain_dep ⟨β, hβη, hαβ⟩ := hLim.2.2 α hα
  have hsOrd := KP.successor_isOrdinal hKP (hLim.1.mem hα) hs
  have hβOrd := hLim.1.mem hβη
  rcases Structure.IsOrdinal.trichotomy hKP.1 hsOrd hβOrd
      (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP s β) with
    hSame | hsβ | hβs
  · exact (hKP.1.eq_of_same_members s β hSame) ▸ hβη
  · exact hLim.1.transitive β hβη s hsβ
  · rcases (hs β).mp hβs with hβα | hEq
    · exact False.elim (KP.mem_irrefl_d hKP β (hβOrd.transitive α hαβ β hβα))
    · exact False.elim (KP.mem_irrefl_d hKP α ((hKP.1.eq_of_same_members β α hEq) ▸ hαβ))

/-- 提取条件 `p ∈ B_η` 的第一坐标集合 `S_p ⊆ η` 并给出其上界 `b_p ∈ η`（`M.CardinalLessOrEqual I S_p ω`）。 -/
private theorem lcoll_cond_coord_bound_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η B_η R_η p : M.Domain} (_hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (hp : M.mem p B_η) :
    ∃ S_p b_p, M.MemberSubset S_p η ∧ M.mem b_p η ∧
      (∀ w u y ξ γ, M.mem w p → KPair_d M w u y → KPair_d M u ξ γ → M.mem ξ S_p) ∧
      ∀ ξ, M.mem ξ S_p → M.mem ξ b_p ∨ ξ = b_p := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hCond := (hColη.1 p).mp hp
  let φξ : BinarySchema 0 := {
    code := closedₛ .existsE (.existsE (.existsE (.conj (kpair_m (.bound 4) (.bound 2) (.bound 1))
      (kpair_m (.bound 2) (.bound 3) .newest)))) }
  have hφξ (w ξ : M.Domain) : φξ.denote ⟨Fin.elim0, fun _ => p⟩ w ξ ↔
      ∃ u y γ, KPair_d M w u y ∧ KPair_d M u ξ γ := by
    simp only [schema_eval, φξ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      kpair_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨G_c, hGc_fn, hGc_spec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φξ
    ⟨Fin.elim0, fun _ => p⟩ (source := p) (target := η)
    (fun w hw => by
      obtain_dep ⟨u, y, hCw⟩ := hCond.1.1 w hw
      obtain_dep ⟨ξ, γ, hKu, _, _, _⟩ := hCond.2.1 u y ⟨w, hCw, hw⟩
      exact ⟨ξ, (hφξ w ξ).mpr ⟨u, y, γ, (lcc_kpair_iff_l hZF.1 I w u y).mp hCw, hKu⟩⟩)
    (fun w _ ξ₁ ξ₂ h1 h2 => by
      obtain_dep ⟨u₁, _, _, hKw1, hKu1⟩ := (hφξ w ξ₁).mp h1
      obtain_dep ⟨u₂, _, _, hKw2, hKu2⟩ := (hφξ w ξ₂).mp h2
      obtain ⟨rfl, _⟩ := kpair_injective_l M hKw1 hKw2
      exact (kpair_injective_l M hKu1 hKu2).1)
    (fun w ξ hw h => by
      obtain_dep ⟨u, y, _, hKw, hKu⟩ := (hφξ w ξ).mp h
      obtain_dep ⟨ξ', _, hKu', hξ'η, _, _⟩ := hCond.2.1 u y ⟨w, (lcc_kpair_iff_l hZF.1 I w u y).mpr hKw, hw⟩
      exact (kpair_injective_l M hKu hKu').1 ▸ hξ'η)
  obtain_dep ⟨S_p, hSp⟩ := ZF.exists_range_of_setFunction hZF I hGc_fn.1 hGc_fn.2.1
  have hSpSub : M.MemberSubset S_p η := fun ξ hξ => by
    obtain_dep ⟨w, hw⟩ := (hSp ξ).mp hξ
    exact hGc_fn.output_mem_of_pairMember hw
  have hGc_sub : M.IsSetFunctionFromTo I G_c p S_p :=
    ⟨hGc_fn.1, hGc_fn.2.1, fun w hw => let ⟨ξ, _, hwξ⟩ := hGc_fn.2.2 w hw;
      ⟨ξ, (hSp ξ).mpr ⟨w, hwξ⟩, hwξ⟩⟩
  have hSpSurj : M.IsSetSurjectiveOnto I G_c p S_p := fun ξ hξ =>
    ((hSp ξ).mp hξ).imp fun w hw => ⟨hGc_fn.input_mem_of_pairMember hw, hw⟩
  obtain_dep ⟨f_S, hf_S⟩ := ZFC.surjection_bound_l I hZFC hGc_sub hSpSurj
  obtain_dep ⟨f_p, hf_p⟩ := hCond.2.2
  have hSpLeω : M.CardinalLessOrEqual I S_p ω := ZF.exists_compositionInjection hZF I hf_S hf_p
  obtain_dep ⟨b_p, hb_pη, hSpB⟩ := (ZF.small_subset_bounded_l I hZF hRegη hSpSub hωη hSpLeω).exists_bound
  exact_pack ⟨S_p, b_p, hSpSub, hb_pη, fun w u y ξ γ hw hKw hKu =>
    (hSp ξ).mpr ⟨w, (hGc_spec w ξ).mpr ⟨hw, (hφξ w ξ).mpr ⟨u, y, γ, hKw, hKu⟩⟩⟩,
    fun ξ h => (hSpB ξ h).symm⟩

/-- Woodin 基数 `η` 强不可达，且 `ω₁ = h(ω) ∈ η`。 -/
theorem woodin_inaccessible_above_omega1_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η : M.Domain} (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hW : Woodin_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η) :
    let hZF := ZFC.models_zf_l hZFC
    let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
    M.mem ω η ∧ M.IsRegularCardinal I η ∧ M.IsStrongLimitCardinal I η ∧
      M.IsRegularCardinal I κ ∧ M.mem ω κ ∧ M.mem κ η := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  obtain_dep ⟨ω₀, _, hω₀, hωδ, hRegη, hStrη, _, _⟩ := hW
  have hωEq : ω₀ = ω := hZF.1.eq_of_same_members ω₀ ω fun x => ⟨hω₀.2 ω hω.1 x, hω.2 ω₀ hω₀.1 x⟩
  subst ω₀
  obtain ⟨idω, hidω⟩ := ZF.exists_identityBijection hZF I ω
  have hωκ : M.mem ω κ := (hκ.2 ω (hω.isOrdinal hKP)).mpr ⟨idω, hidω.1⟩
  have hωInf : M.IsInfiniteCardinal I ω ω := ⟨ZF.omega_cardinal_l I hZF hω, idω, hidω.1⟩
  have hκReg := ZFC.hartogs_regular_l I hZFC hω hωInf hκ
  obtain ⟨Pω, hPω⟩ := ZF.exists_powerSet hZF ω
  obtain_dep ⟨μ, hμη, hPωμ⟩ := ZF.ordinal_small_bound_l I hZF hRegη.isCardinal.1 (hStrη.2 ω hωδ Pω hPω)
  have hμOrd := hRegη.isCardinal.1.mem hμη
  have hκη : M.mem κ η := by
    rcases hμOrd.trichotomy hZF.1 hκ.1 (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP μ κ) with
      hSame | hμκ | hκμ
    · exact (hZF.1.eq_of_same_members μ κ hSame) ▸ hμη
    · have hμω := (hκ.2 μ hμOrd).mp hμκ
      have hPωω : M.CardinalLessOrEqual I Pω ω := by
        obtain ⟨f₁, hf₁⟩ := hPωμ
        obtain ⟨f₂, hf₂⟩ := hμω
        exact ZF.exists_compositionInjection hZF I hf₁ hf₂
      have hEq := ZF.equinumerous_of_cardinalLessOrEqual hZF I
        (ZF.exists_singletonInjectionToPowerSet hZF I hPω) hPωω
      exact False.elim ((ZF.cardinalLess_powerSet hZF I hPω).2 hEq)
    · exact hRegη.isCardinal.1.transitive μ hμη κ hκμ
  exact_pack ⟨hωδ, hRegη, hStrη, hκReg, hωκ, hκη⟩

/-- 条件集满足 `B_η ⊆ V_η` 且 `B_η ≈ η`。 -/
theorem lcoll_v_eta_equinum_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η V_η B_η R_η : M.Domain} (hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hStrη : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η) :
    let hZF := ZFC.models_zf_l hZFC
    let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
    M.MemberSubset B_η V_η ∧ M.Equinumerous I B_η η := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hωκ : M.mem ω κ := by
    obtain ⟨idω, hidω⟩ := ZF.exists_identityBijection hZF I ω
    exact (hκ.2 ω (hω.isOrdinal hKP)).mpr ⟨idω, hidω.1⟩
  have hSubV : M.MemberSubset B_η V_η := by
    intro p hp
    have hCond := (hColη.1 p).mp hp
    obtain_dep ⟨S_p, b_p, _, hb_pη, hSp_mem, hSpB⟩ :=
      lcoll_cond_coord_bound_l hZFC hω hωη hRegη hColη hp
    obtain_dep ⟨α₀, hα₀η, hmax_κ, hmax_b⟩ := limit_max_mem_l hZF.1 hRegη.isLimitOrdinal hκη hb_pη
    obtain_dep ⟨α_base, hαb_η, hα₀_base⟩ := hRegη.isLimitOrdinal.2.2 α₀ hα₀η
    obtain_dep ⟨V_base, hVb⟩ := ZF.v_exists_l I hZF (hRegη.isCardinal.1.mem hαb_η)
    obtain_dep ⟨α₂, V₂, hα₂η, _, hV₂, hV_mono2, hPair2⟩ :=
      v_kpair_step_mem_l hZF hRegη.isLimitOrdinal hαb_η hVb
    obtain_dep ⟨α₄, V₄, hα₄η, _, hV₄, _, hPair4⟩ :=
      v_kpair_step_mem_l hZF hRegη.isLimitOrdinal hα₂η hV₂
    have hBaseOrd := hRegη.isCardinal.1.mem hαb_η
    have hSub_V4 : M.MemberSubset p V₄ := fun w hw => by
      obtain_dep ⟨u, y, hCw⟩ := hCond.1.1 w hw
      have hKw := (lcc_kpair_iff_l hZF.1 I w u y).mp hCw
      obtain_dep ⟨ξ, γ, hKu, _, hγκ, hyξ⟩ := hCond.2.1 u y ⟨w, hCw, hw⟩
      have hξ_sp := hSp_mem w u y ξ γ hw hKw hKu
      have hξα₀ : M.mem ξ α_base := by
        have hb_α₀ : M.mem b_p α_base := hmax_b.elim
          (fun h => hBaseOrd.transitive α₀ hα₀_base b_p h) (fun e => e ▸ hα₀_base)
        rcases hSpB ξ hξ_sp with hξb | rfl
        · exact hBaseOrd.transitive b_p hb_α₀ ξ hξb
        · exact hb_α₀
      have hγα₀ : M.mem γ α_base := by
        have hκα_base : M.mem κ α_base := hmax_κ.elim
          (fun h => hBaseOrd.transitive α₀ hα₀_base κ h) (fun e => e ▸ hα₀_base)
        exact hBaseOrd.transitive κ hκα_base γ hγκ
      have hyα₀ : M.mem y α_base := hBaseOrd.transitive ξ hξα₀ y hyξ
      exact hPair4 w u y hKw
        (hPair2 u ξ γ hKu (ZF.v_ordinal_mem_l I hZF hVb hξα₀) (ZF.v_ordinal_mem_l I hZF hVb hγα₀))
        (hV_mono2 y (ZF.v_ordinal_mem_l I hZF hVb hyα₀))
    exact v_subset_mem_next_l hZF hRegη.isLimitOrdinal hα₄η hV₄ hVη hSub_V4
  have hB_le_η : M.CardinalLessOrEqual I B_η η := by
    obtain ⟨f_Vη, hf_Vη⟩ := ZFC.inaccessible_enumeration_l I hZFC hω hωη hRegη hStrη hVη
    obtain_dep ⟨g_inv, hg_inv⟩ := ZF.exists_inverseBijection hZF I hf_Vη
    obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hZF I hSubV
    exact ZF.exists_compositionInjection hZF I hinc hg_inv.1
  have hη_le_B : M.CardinalLessOrEqual I η B_η := by
    obtain ⟨e₀, he₀⟩ := KP.exists_empty hKP
    have he₀κ : M.mem e₀ κ := hκ.1.transitive ω hωκ e₀ (by
      obtain_dep ⟨z, hz, hzω⟩ := hω.1.1
      have : z = e₀ := hZF.1.eq_of_same_members z e₀ fun x => iff_of_false (hz x) (he₀ x)
      exact this ▸ hzω)
    let φS : BinarySchema 1 := {
      code := closedₛ .existsE (.existsE (.existsE (.conj
        (.forallE (.iff (.mem .newest (.bound 3))
          (.disj (.mem .newest (.bound 5)) (Formula.extensionalEq .newest (.bound 5)))))
        (.conj (.forallE (.iff (.mem .newest (.bound 4)) (Formula.extensionalEq .newest (.bound 1))))
          (.conj (kpair_m (.bound 1) (.bound 2) (.bound 5))
            (kpair_m .newest (.bound 1) (.bound 4))))))) }
    have hφS (α q : M.Domain) : φS.denote (⟨fun _ => e₀, fun _ => e₀⟩ : Env M 1) α q ↔
        ∃ s u w, (∀ x, M.mem x s ↔ M.mem x α ∨ x = α) ∧
          (∀ z, M.mem z q ↔ z = w) ∧ KPair_d M u s e₀ ∧ KPair_d M w u α := by
      simp only [schema_eval, φS, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
        Formula.satisfies_disj_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
        kpair_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    obtain_dep ⟨F_emb, hFfn, hFspec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φS
      (⟨fun _ => e₀, fun _ => e₀⟩ : Env M 1) (source := η) (target := B_η)
      (fun α _ => by
        obtain_dep ⟨s, hs⟩ := KP.exists_successor hKP α
        obtain_dep ⟨u, hCu⟩ := I.total s e₀
        obtain_dep ⟨w, hCw⟩ := I.total u α
        obtain_dep ⟨q, hq⟩ := KP.exists_singleton hKP w
        have hs' : ∀ x, M.mem x s ↔ M.mem x α ∨ x = α := fun x =>
          (hs x).trans (or_congr Iff.rfl ⟨hZF.1.eq_of_same_members x α, fun h _ => h ▸ Iff.rfl⟩)
        exact ⟨q, (hφS α q).mpr ⟨s, u, w, hs', hq, (lcc_kpair_iff_l hZF.1 I u s e₀).mp hCu,
          (lcc_kpair_iff_l hZF.1 I w u α).mp hCw⟩⟩)
      (fun α _ q₁ q₂ h1 h2 => by
        obtain_dep ⟨s₁, u₁, w₁, hs₁, hq₁, hu₁, hw₁⟩ := (hφS α q₁).mp h1
        obtain_dep ⟨s₂, u₂, w₂, hs₂, hq₂, hu₂, hw₂⟩ := (hφS α q₂).mp h2
        have hs_eq : s₁ = s₂ := hZF.1.eq_of_same_members s₁ s₂ fun x => (hs₁ x).trans (hs₂ x).symm
        subst hs_eq
        have hu_eq : u₁ = u₂ := kpair_unique_l M hZF.1 hu₁ hu₂
        subst hu_eq
        have hw_eq : w₁ = w₂ := kpair_unique_l M hZF.1 hw₁ hw₂
        subst hw_eq
        exact hZF.1.eq_of_same_members q₁ q₂ fun z => (hq₁ z).trans (hq₂ z).symm)
      (fun α q hα h => by
        obtain_dep ⟨s, u, w, hs, hq, hu, hw⟩ := (hφS α q).mp h
        have hs_succ : M.SuccessorOf s α := fun x =>
          (hs x).trans (or_congr Iff.rfl ⟨fun h _ => h ▸ Iff.rfl, hZF.1.eq_of_same_members x α⟩)
        have hsη := limit_succ_mem_l hKP hRegη.isLimitOrdinal hα hs_succ
        have hFun : M.IsSetFunction I q :=
          ⟨fun z hz => ⟨u, α, (lcc_kpair_iff_l hZF.1 I z u α).mpr (((hq z).mp hz).symm ▸ hw)⟩,
           fun u' y₁ y₂ ⟨z₁, hC₁, hz₁⟩ ⟨z₂, hC₂, hz₂⟩ =>
            (kpair_injective_l M ((lcc_kpair_iff_l hZF.1 I w u' y₁).mp ((hq z₁).mp hz₁ ▸ hC₁))
              ((lcc_kpair_iff_l hZF.1 I w u' y₂).mp ((hq z₂).mp hz₂ ▸ hC₂))).2⟩
        have hPairs : ∀ u' y', M.PairMember I u' y' q →
            ∃ ξ γ, KPair_d M u' ξ γ ∧ M.mem ξ η ∧ M.mem γ κ ∧ M.mem y' ξ := by
          rintro u' y' ⟨z, hC, hz⟩
          obtain ⟨rfl, hy'⟩ := kpair_injective_l M
            ((lcc_kpair_iff_l hZF.1 I w u' y').mp ((hq z).mp hz ▸ hC)) hw
          exact_pack ⟨s, e₀, hu, hsη, he₀κ, hy'.symm ▸ (hs α).mpr (Or.inr rfl)⟩
        have hLe : M.CardinalLessOrEqual I q ω :=
          lcoll_card_insert_omega_l hZF hω
            (ZF.exists_inclusionInjection hZF I fun z hz => False.elim (he₀ z hz))
            fun z => (hq z).trans ⟨Or.inr, fun h => h.elim (fun hz => False.elim (he₀ z hz)) id⟩
        exact (hColη.1 q).mpr ⟨hFun, hPairs, hLe⟩)
    refine ⟨F_emb, hFfn, fun α₁ α₂ q h1 h2 => ?_⟩
    obtain_dep ⟨_, _, w₁, _, hq₁, _, hw₁⟩ := (hφS α₁ q).mp ((hFspec α₁ q).mp h1).2
    obtain_dep ⟨_, _, w₂, _, hq₂, _, hw₂⟩ := (hφS α₂ q).mp ((hFspec α₂ q).mp h2).2
    have hw₁q : M.mem w₁ q := (hq₁ w₁).mpr rfl
    have hweq : w₁ = w₂ := (hq₂ w₁).mp hw₁q
    subst hweq
    exact (kpair_injective_l M hw₁ hw₂).2
  exact ⟨hSubV, ZF.equinumerous_of_cardinalLessOrEqual hZF I hB_le_η hη_le_B⟩

end CardinalsAndRank

section DeltaSystemCC

/-- 在不可达基数 `η` 中，对 `ω`-序列有界（即共尾度 `> ω`）的极限序数集平稳。 -/
theorem oc_cof_gt_omega_stationary_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η S_cof : M.Domain} (_hω : M.IsOmega ω) (_hωη : M.mem ω η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hκReg : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ)
    (hωκ : M.mem ω κ) (hκη : M.mem κ η)
    (hS : ∀ α, M.mem α S_cof ↔ M.mem α η ∧ M.IsLimitOrdinal α ∧
      ∀ g, M.IsSetFunctionFromTo (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) g ω α →
        ∃ β, M.mem β α ∧ ∀ n y, M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) n y g → M.mem y β) :
    Oc_stationary_d η S_cof := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  refine ⟨fun α hα => ((hS α).mp hα).1, fun C hC => ?_⟩
  let φN : BinarySchema 1 := { code := closedₛ .conj (.mem (.bound 1) .newest) (.mem .newest (.bound 2)) }
  have hφN γ δ : φN.denote ⟨fun _ => C, fun _ => C⟩ γ δ ↔ M.mem γ δ ∧ M.mem δ C := by
    simp only [schema_eval, φN, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨G₀, hG₀, readG₀⟩ := zf_least_in_ordinal_l hZF φN ⟨fun _ => C, fun _ => C⟩ hRegη.isCardinal.1
    fun γ hγ => let ⟨δ, hδC, hγδ⟩ := hC.2 γ hγ; ⟨δ, hC.1.1 δ hδC, (hφN γ δ).mpr ⟨hγδ, hδC⟩⟩
  obtain ⟨e₀, he₀⟩ := KP.exists_empty hKP
  let ρRec : Env M 3 := ((⟨fun _ => η, fun _ => η⟩ : Env M 1).push G₀).push e₀
  let φRec : BinarySchema 3 := {
    code := closedₛ .existsE (.conj
      (.forallE (.iff (.mem .newest (.bound 1))
        (.existsE (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 5))
          (.mem (.bound 2) .newest))))))
      (.disj (.conj (.mem .newest (.bound 5)) (rd_entry0_m .newest (.bound 1) (.bound 4)))
        (.conj (.neg (.mem .newest (.bound 5))) (Formula.extensionalEq (.bound 1) (.bound 3))))) }
  have hφRec f x : φRec.denote ρRec f x ↔ ∃ U,
      (∀ z, M.mem z U ↔ ∃ α y, M.PairMember I α y f ∧ M.mem z y) ∧
      ((M.mem U η ∧ Rd_entry_d U x G₀) ∨ (¬ M.mem U η ∧ x = e₀)) := by
    simp only [schema_eval, φRec, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_disj_iff,
      rd_entry0_sat_l hZF.1, Formula.satisfies_neg_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  have hFunc : M.IsClassFunctionOnTransfiniteSequences I (φRec.denote ρRec) := by
    rintro f ⟨_, _, hf_fn, hf_dom⟩
    obtain_dep ⟨ran_f, hran_f⟩ := ZF.exists_range_of_setFunction hZF I hf_fn hf_dom
    obtain_dep ⟨U, hU⟩ := KP.exists_union hKP ran_f
    have hUspec z : M.mem z U ↔ ∃ α y, M.PairMember I α y f ∧ M.mem z y :=
      (hU z).trans ⟨fun ⟨y, hy, hzy⟩ => let ⟨α, hαy⟩ := (hran_f y).mp hy; ⟨α, y, hαy, hzy⟩,
        fun ⟨α, y, hαy, hzy⟩ => ⟨y, (hran_f y).mpr ⟨α, hαy⟩, hzy⟩⟩
    have hUuniq V (hV : ∀ z, M.mem z V ↔ ∃ α y, M.PairMember I α y f ∧ M.mem z y) : V = U :=
      hZF.1.eq_of_same_members V U fun z => (hV z).trans (hUspec z).symm
    by_cases hUη : M.mem U η
    · obtain_dep ⟨x, _, hUx⟩ := hG₀.2.1 U hUη
      refine ⟨x, (hφRec f x).mpr ⟨U, hUspec, Or.inl ⟨hUη, hUx⟩⟩, fun y hy => ?_⟩
      obtain_dep ⟨V, hV, hcases⟩ := (hφRec f y).mp hy
      have := hUuniq V hV; subst V
      exact hcases.elim
        (fun ⟨_, hUy⟩ => hG₀.2.2 U hUη y (hG₀.bound_l hUy).2 x (hG₀.bound_l hUx).2 hUy hUx)
        fun ⟨hno, _⟩ => False.elim (hno hUη)
    · refine ⟨e₀, (hφRec f e₀).mpr ⟨U, hUspec, Or.inr ⟨hUη, rfl⟩⟩, fun y hy => ?_⟩
      obtain_dep ⟨V, hV, hcases⟩ := (hφRec f y).mp hy
      have := hUuniq V hV; subst V
      exact hcases.elim (fun ⟨hYes, _⟩ => False.elim (hUη hYes)) And.right
  obtain_dep ⟨F_seq, hFrec⟩ := ZF.recursiveSequence_exists hZF I ρRec φRec hFunc hκReg.isCardinal.1
  have hF_dom (α : M.Domain) : M.mem α κ ↔ ∃ v, M.PairMember I α v F_seq := hFrec.1.2.2 α
  have hF_in {α v : M.Domain} (hv : M.PairMember I α v F_seq) : M.mem α κ := (hF_dom α).mpr ⟨v, hv⟩
  have hStep : ∀ α, M.mem α κ →
      ∀ v, M.PairMember I α v F_seq → M.mem v C ∧ ∀ ξ u, M.mem ξ α → M.PairMember I ξ u F_seq → M.mem u v := by
    classical
    apply Classical.byContradiction
    intro hBadEx
    let ρB : Env M 3 := ((⟨fun _ => C, fun _ => C⟩ : Env M 1).push F_seq).push κ
    let φB : UnarySchema 3 := {
      code := closedₛ .existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 3))
        (.neg (.conj (.mem .newest (.bound 4)) (.forallE (.forallE (.imp (.mem (.bound 1) (.bound 3)) (.imp
          (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 5))
          (.mem .newest (.bound 2))))))))) }
    obtain_dep ⟨Bad, hBad⟩ := ZF.separation_exists_d hZF φB ρB κ
    have hBadSpec α : M.mem α Bad ↔ M.mem α κ ∧
        ∃ v, M.PairMember I α v F_seq ∧ ¬ (M.mem v C ∧ ∀ ξ u, M.mem ξ α → M.PairMember I ξ u F_seq → M.mem u v) := by
      refine (hBad α).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φB, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
        Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
        Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    have hNeBad : ∃ α, M.mem α Bad := by
      apply Classical.byContradiction
      intro hNo
      exact hBadEx fun α hα v hv => Classical.byContradiction fun hn => hNo ⟨α, (hBadSpec α).mpr ⟨hα, v, hv, hn⟩⟩
    obtain_dep ⟨α, hαBad, hαMin⟩ := hκReg.isCardinal.1.wellOrder.least Bad
      (fun x hx => ((hBadSpec x).mp hx).1) hNeBad
    obtain_dep ⟨hακ, v, hαv, hvBad⟩ := (hBadSpec α).mp hαBad
    obtain_dep ⟨f, hRestr, hRecSat⟩ := hFrec.2 α hακ v hαv
    obtain_dep ⟨U, hUspec, hUcases⟩ := (hφRec f v).mp hRecSat
    have hIH ξ (hξ : M.mem ξ α) u (hξu : M.PairMember I ξ u F_seq) :
        M.mem u C ∧ ∀ ζ w, M.mem ζ ξ → M.PairMember I ζ w F_seq → M.mem w u := by
      apply Classical.byContradiction
      intro hno
      have hξκ := hκReg.isCardinal.1.transitive α hακ ξ hξ
      have hξBad : M.mem ξ Bad := (hBadSpec ξ).mpr ⟨hξκ, u, hξu, hno⟩
      rcases hαMin ξ hξBad with hSame | hαξ
      · exact KP.mem_irrefl_d hKP ξ ((hZF.1.eq_of_same_members α ξ hSame) ▸ hξ)
      · exact KP.mem_irrefl_d hKP α ((hκReg.isCardinal.1.mem hακ).transitive ξ hξ α hαξ)
    have hUη : M.mem U η := by
      have hUSub : M.MemberSubset U η := fun z hz => by
        obtain_dep ⟨ξ, u, hξu, hzu⟩ := (hUspec z).mp hz
        have hξα : M.mem ξ α := ((hRestr.2 ξ u).mp hξu).1
        have huC := (hIH ξ hξα u ((hRestr.2 ξ u).mp hξu).2).1
        exact hRegη.isCardinal.1.transitive u (hC.1.1 u huC) z hzu
      have hUOrd : M.IsOrdinal U := KP.ordinal_of_transitive_l hKP (fun z hz w hw => by
        obtain_dep ⟨ξ, u, hξu, hzu⟩ := (hUspec z).mp hz
        have hξα : M.mem ξ α := ((hRestr.2 ξ u).mp hξu).1
        have huη := hC.1.1 u (hIH ξ hξα u ((hRestr.2 ξ u).mp hξu).2).1
        exact (hUspec w).mpr ⟨ξ, u, hξu, (hRegη.isCardinal.1.mem huη).transitive z hzu w hw⟩)
        fun z hz => hRegη.isCardinal.1.mem (hUSub z hz)
      have hf_fn : M.IsSetFunction I f :=
        ⟨hRestr.1, fun ξ u₁ u₂ h1 h2 =>
          hFrec.1.2.1.2 ξ u₁ u₂ ((hRestr.2 ξ u₁).mp h1).2 ((hRestr.2 ξ u₂).mp h2).2⟩
      have hf_dom : M.IsDomainOf I α f := fun ξ =>
        ⟨fun hξ => let ⟨u, hu⟩ := (hF_dom ξ).mp (hκReg.isCardinal.1.transitive α hακ ξ hξ)
          ⟨u, (hRestr.2 ξ u).mpr ⟨hξ, hu⟩⟩,
         fun ⟨_, hu⟩ => ((hRestr.2 ξ _).mp hu).1⟩
      obtain_dep ⟨ran_f, hran_f⟩ := ZF.exists_range_of_setFunction hZF I hf_fn hf_dom
      have hranSub : M.MemberSubset ran_f η := fun u hu => by
        obtain ⟨ξ, hξu⟩ := (hran_f u).mp hu
        have hξα : M.mem ξ α := ((hRestr.2 ξ u).mp hξu).1
        exact hC.1.1 u (hIH ξ hξα u ((hRestr.2 ξ u).mp hξu).2).1
      have hαOrd := hκReg.isCardinal.1.mem hακ
      obtain ⟨id_α, hid_α⟩ := ZF.exists_identityBijection hZF I α
      have hranLe : M.CardinalLessOrEqual I ran_f α := ZF.ordinal_image_bound_l I hZF hαOrd ⟨id_α, hid_α.1⟩
        ⟨hf_fn, hf_dom, fun ξ hξ => by
          obtain_dep ⟨u, hu⟩ := (hf_dom ξ).mp hξ
          exact ⟨u, (hran_f u).mpr ⟨ξ, hu⟩, hu⟩⟩
        fun u hu => ((hran_f u).mp hu).imp fun ξ hξu => ⟨((hRestr.2 ξ u).mp hξu).1, hξu⟩
      have hαη := hRegη.isCardinal.1.transitive κ hκη α hακ
      obtain_dep ⟨b, hbη, hrb⟩ := (ZF.small_subset_bounded_l I hZF hRegη hranSub hαη hranLe).exists_bound
      have hUb : M.MemberSubset U b := fun z hz => by
        obtain_dep ⟨ξ, u, hξu, hzu⟩ := (hUspec z).mp hz
        have hur : M.mem u ran_f := (hran_f u).mpr ⟨ξ, hξu⟩
        rcases hrb u hur with rfl | hub
        · exact hzu
        · exact (hRegη.isCardinal.1.mem hbη).transitive u hub z hzu
      exact ordinal_down_l hKP hUOrd hRegη.isCardinal.1 hUb hbη
    rcases hUcases with ⟨_, hUv⟩ | ⟨hNo, _⟩
    · obtain_dep ⟨hUv', hvC⟩ := (hφN U v).mp (readG₀ U v hUv).2.2
      refine hvBad ⟨hvC, fun ξ u hξα hξu => ?_⟩
      have hSubU : M.MemberSubset u U := fun z hz => (hUspec z).mpr
        ⟨ξ, u, (hRestr.2 ξ u).mpr ⟨hξα, hξu⟩, hz⟩
      have huη := hC.1.1 u (hIH ξ hξα u hξu).1
      have hUOrd : M.IsOrdinal U := hRegη.isCardinal.1.mem hUη
      rcases Structure.IsOrdinal.trichotomy hZF.1 (hRegη.isCardinal.1.mem huη) hUOrd
          (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP u U) with hEq | huU | hUu
      · exact (hZF.1.eq_of_same_members u U hEq).symm ▸ hUv'
      · exact (hRegη.isCardinal.1.mem (hC.1.1 v hvC)).transitive U hUv' u huU
      · exact False.elim (KP.mem_irrefl_d hKP U (hSubU U hUu))
    · exact False.elim (hNo hUη)
  obtain_dep ⟨ranF, hranF⟩ := ZF.exists_range_of_setFunction hZF I hFrec.1.2.1 hFrec.1.2.2
  have hranSub : M.MemberSubset ranF η := fun v hv => by
    obtain ⟨α, hαv⟩ := (hranF v).mp hv
    exact hC.1.1 v (hStep α (hF_in hαv) v hαv).1
  obtain ⟨id_κ, hid_κ⟩ := ZF.exists_identityBijection hZF I κ
  have hranLe : M.CardinalLessOrEqual I ranF κ := ZF.ordinal_image_bound_l I hZF hκReg.isCardinal.1
    ⟨id_κ, hid_κ.1⟩ ⟨hFrec.1.2.1, hFrec.1.2.2, fun α hα => by
      obtain ⟨v, hαv⟩ := (hF_dom α).mp hα
      exact ⟨v, (hranF v).mpr ⟨α, hαv⟩, hαv⟩⟩
    fun v hv => ((hranF v).mp hv).imp fun α hαv => ⟨hF_in hαv, hαv⟩
  obtain_dep ⟨b, hbη, hrb⟩ := (ZF.small_subset_bounded_l I hZF hRegη hranSub hκη hranLe).exists_bound
  obtain ⟨δ, hδ⟩ := KP.exists_union hKP ranF
  have hδSub : M.MemberSubset δ b := fun x hx => by
    obtain_dep ⟨v, hv, hxv⟩ := (hδ x).mp hx
    rcases hrb v hv with rfl | hvb
    · exact hxv
    · exact (hRegη.isCardinal.1.mem hbη).transitive v hvb x hxv
  have hδOrd : M.IsOrdinal δ := KP.ordinal_of_transitive_l hKP (fun x hx y hy => by
    obtain_dep ⟨v, hv, hxv⟩ := (hδ x).mp hx
    exact (hδ y).mpr ⟨v, hv, (hRegη.isCardinal.1.mem (hranSub v hv)).transitive x hxv y hy⟩)
    fun x hx => (hRegη.isCardinal.1.mem hbη).mem (hδSub x hx)
  have hδη : M.mem δ η := ordinal_down_l hKP hδOrd hRegη.isCardinal.1 hδSub hbη
  have hAcc : Oc_acc_d C δ := by
    refine ⟨?_, ?_⟩
    · obtain ⟨a₀, ha₀κ⟩ := hκReg.isLimitOrdinal.2.1
      obtain_dep ⟨a₁, ha₁κ, ha₀₁⟩ := hκReg.isLimitOrdinal.2.2 a₀ ha₀κ
      obtain ⟨v₀, h0⟩ := (hF_dom a₀).mp ha₀κ
      obtain ⟨v₁, h1⟩ := (hF_dom a₁).mp ha₁κ
      exact ⟨v₀, (hδ v₀).mpr ⟨v₁, (hranF v₁).mpr ⟨a₁, h1⟩, (hStep a₁ ha₁κ v₁ h1).2 a₀ v₀ ha₀₁ h0⟩,
        (hStep a₀ ha₀κ v₀ h0).1⟩
    · intro β hβδ
      obtain_dep ⟨v, hvran, hβv⟩ := (hδ β).mp hβδ
      obtain_dep ⟨a, haF⟩ := (hranF v).mp hvran
      have haκ := hF_in haF
      obtain_dep ⟨a₁, ha₁κ, ha₁⟩ := hκReg.isLimitOrdinal.2.2 a haκ
      obtain_dep ⟨a₂, ha₂κ, ha₁₂⟩ := hκReg.isLimitOrdinal.2.2 a₁ ha₁κ
      obtain ⟨v₁, h1⟩ := (hF_dom a₁).mp ha₁κ
      obtain ⟨v₂, h2⟩ := (hF_dom a₂).mp ha₂κ
      have hv₁C := (hStep a₁ ha₁κ v₁ h1).1
      have hvv₁ := (hStep a₁ ha₁κ v₁ h1).2 a v ha₁ haF
      have hv₁₂ := (hStep a₂ ha₂κ v₂ h2).2 a₁ v₁ ha₁₂ h1
      exact ⟨v₁, (hδ v₁).mpr ⟨v₂, (hranF v₂).mpr ⟨a₂, h2⟩, hv₁₂⟩,
        (hRegη.isCardinal.1.mem (hC.1.1 v₁ hv₁C)).transitive v hvv₁ β hβv, hv₁C⟩
  have hδC : M.mem δ C := hC.1.2 δ hδη hAcc
  refine ⟨δ, (hS δ).mpr ⟨hδη, hAcc.limit_l (hRegη.isCardinal.1.mem hδη), fun g hg => ?_⟩, hδC⟩
  let ρg : Env M 2 := (⟨fun _ => F_seq, fun _ => F_seq⟩ : Env M 1).push g
  let φg : BinarySchema 2 := {
    code := closedₛ .existsE (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 3) (.bound 1) (.bound 4))
      (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 5)) (.mem (.bound 1) .newest)))) }
  have hφg n α : φg.denote ρg n α ↔
      ∃ y v, M.PairMember I n y g ∧ M.PairMember I α v F_seq ∧ M.mem y v := by
    simp only [schema_eval, φg, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
      Term.eval_bound]
    rfl
  obtain_dep ⟨H0, hH0, readH0⟩ := zf_least_in_ordinal_l hZF φg ρg hκReg.isCardinal.1 (fun n hnω => by
    obtain_dep ⟨y, hyδ, hny⟩ := hg.2.2 n hnω
    obtain_dep ⟨v, hvran, hyv⟩ := (hδ y).mp hyδ
    obtain ⟨α, hαF⟩ := (hranF v).mp hvran
    exact ⟨α, hF_in hαF, (hφg n α).mpr ⟨y, v, hny, hαF, hyv⟩⟩)
  obtain_dep ⟨H_fn, hHfn, readHfn⟩ := fn0_to_interp_l I hZF hH0
  obtain_dep ⟨ranH, hranH⟩ := ZF.exists_range_of_setFunction hZF I hHfn.1 hHfn.2.1
  have hranHsub : M.MemberSubset ranH κ := fun α hα => by
    obtain_dep ⟨n, hn⟩ := (hranH α).mp hα
    exact (readH0 n α ((readHfn n α).mp hn)).2.1
  have hHfn_sub : M.IsSetFunctionFromTo I H_fn ω ranH := ⟨hHfn.1, hHfn.2.1, fun n hn =>
    let ⟨α, _, hnα⟩ := hHfn.2.2 n hn; ⟨α, (hranH α).mpr ⟨n, hnα⟩, hnα⟩⟩
  have hRanhLe : M.CardinalLessOrEqual I ranH ω :=
    ZFC.surjection_bound_l I hZFC hHfn_sub fun α hα => ((hranH α).mp hα).imp fun n hn =>
      ⟨hHfn.input_mem_of_pairMember hn, hn⟩
  obtain_dep ⟨b_κ, hb_κ, hbH⟩ := (ZF.small_subset_bounded_l I hZF hκReg hranHsub hωκ hRanhLe).exists_bound
  obtain_dep ⟨ξ_star, hξ_star, hbξ⟩ := hκReg.isLimitOrdinal.2.2 b_κ hb_κ
  obtain ⟨β, hξβ⟩ := (hF_dom ξ_star).mp hξ_star
  obtain_dep ⟨ξ_up, hξ_up, hξξ⟩ := hκReg.isLimitOrdinal.2.2 ξ_star hξ_star
  obtain ⟨v_up, hξ_up_v⟩ := (hF_dom ξ_up).mp hξ_up
  have hβδ : M.mem β δ := (hδ β).mpr ⟨v_up, (hranF v_up).mpr ⟨ξ_up, hξ_up_v⟩,
    (hStep ξ_up hξ_up v_up hξ_up_v).2 ξ_star β hξξ hξβ⟩
  refine ⟨β, hβδ, fun n y hny => ?_⟩
  have hnω := hg.input_mem_of_pairMember hny
  obtain_dep ⟨α, _, hnα⟩ := hH0.2.1 n hnω
  obtain_dep ⟨y', v, hny', hαv, hy'v⟩ := (hφg n α).mp (readH0 n α hnα).2.2
  have hy_eq := hg.1.2 n y y' hny hny'
  have hαR : M.mem α ranH := (hranH α).mpr ⟨n, (readHfn n α).mpr hnα⟩
  have hαξ : M.mem α ξ_star := (hbH α hαR).elim (fun e => e ▸ hbξ)
    (fun h => (hκReg.isCardinal.1.mem hξ_star).transitive b_κ hbξ α h)
  have hvβ := (hStep ξ_star hξ_star β hξβ).2 α v hαξ hαv
  exact (hRegη.isCardinal.1.mem (hC.1.1 β (hStep ξ_star hξ_star β hξβ).1)).transitive v hvβ y (hy_eq.symm ▸ hy'v)

/-- 在可数序列有界的序数 `α` 下，条件 `p ∈ B_η` 的 `< α` 第一坐标均严格界于某个 `β ∈ α`。 -/
private theorem lcoll_prefix_bound_in_cof_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η B_η R_η p α : M.Domain} (_hω : M.IsOmega ω)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (hp : M.mem p B_η) (hαLim : M.IsLimitOrdinal α)
    (hαCof : ∀ g, M.IsSetFunctionFromTo (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) g ω α →
      ∃ β, M.mem β α ∧ ∀ n y, M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) n y g → M.mem y β) :
    ∃ β, M.mem β α ∧ ∀ w u y ξ γ, M.mem w p → KPair_d M w u y → KPair_d M u ξ γ →
      M.mem ξ α → M.mem ξ β := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  have hCond := (hColη.1 p).mp hp
  let φPα : UnarySchema 1 := {
    code := closedₛ .existsE (.existsE (.existsE (.existsE (.conj (kpair_m (.bound 4) (.bound 3) (.bound 2))
      (.conj (kpair_m (.bound 3) (.bound 1) .newest) (.mem (.bound 1) (.bound 5))))))) }
  have hφPα w : φPα.denote ⟨fun _ => α, fun _ => α⟩ w ↔
      ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ α := by
    simp only [schema_eval, φPα, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      kpair_sat_l M hZF.1, Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain ⟨p_α, hpα⟩ := ZF.separation_exists_d hZF φPα ⟨fun _ => α, fun _ => α⟩ p
  have hpαSpec w : M.mem w p_α ↔ M.mem w p ∧
      ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ α :=
    (hpα w).trans (and_congr_right fun _ => hφPα w)
  let φD : UnarySchema 1 := {
    code := closedₛ .existsE (.existsE (.existsE (.existsE (.conj (kpair_m (.bound 3) (.bound 2) (.bound 1))
      (.conj (kpair_m (.bound 2) (.bound 4) .newest) (.mem (.bound 3) (.bound 5))))))) }
  have hφD ξ : φD.denote ⟨fun _ => p, fun _ => p⟩ ξ ↔
      ∃ w u y γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem w p := by
    simp only [schema_eval, φD, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      kpair_sat_l M hZF.1, Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain ⟨D_α, hD⟩ := ZF.separation_exists_d hZF φD ⟨fun _ => p, fun _ => p⟩ α
  have hDspec ξ : M.mem ξ D_α ↔ M.mem ξ α ∧
      ∃ w u y γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem w p :=
    (hD ξ).trans (and_congr_right fun _ => hφD ξ)
  by_cases hNe : ∃ ξ₀, M.mem ξ₀ D_α
  · obtain ⟨ξ₀, hξ₀D⟩ := hNe
    let φM : BinarySchema 0 := {
      code := closedₛ .existsE (.existsE (.existsE (.conj (kpair_m (.bound 4) (.bound 2) (.bound 1))
        (kpair_m (.bound 2) (.bound 3) .newest)))) }
    have hφM w ξ : φM.denote ⟨Fin.elim0, fun _ => α⟩ w ξ ↔
        ∃ u y γ, KPair_d M w u y ∧ KPair_d M u ξ γ := by
      simp only [schema_eval, φM, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        kpair_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    obtain_dep ⟨m_fn, hm_fn, hm_spec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φM
      ⟨Fin.elim0, fun _ => α⟩ (source := p_α) (target := D_α)
      (fun w hw => by
        obtain_dep ⟨hwp, u, y, ξ, γ, hKw, hKu, hξα⟩ := (hpαSpec w).mp hw
        exact ⟨ξ, (hφM w ξ).mpr ⟨u, y, γ, hKw, hKu⟩⟩)
      (fun w _ ξ₁ ξ₂ h1 h2 => by
        obtain_dep ⟨u₁, _, _, hKw1, hKu1⟩ := (hφM w ξ₁).mp h1
        obtain_dep ⟨u₂, _, _, hKw2, hKu2⟩ := (hφM w ξ₂).mp h2
        obtain ⟨rfl, _⟩ := kpair_injective_l M hKw1 hKw2
        exact (kpair_injective_l M hKu1 hKu2).1)
      (fun w ξ hw h => by
        obtain_dep ⟨hwp, u', y', ξ', γ', hKw', hKu', hξ'α⟩ := (hpαSpec w).mp hw
        obtain_dep ⟨u, y, γ, hKw, hKu⟩ := (hφM w ξ).mp h
        obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKw hKw'
        obtain ⟨rfl, _⟩ := kpair_injective_l M hKu hKu'
        exact (hDspec ξ).mpr ⟨hξ'α, w, u, y, γ, hKw, hKu, hwp⟩)
    have hm_surj : M.IsSetSurjectiveOnto I m_fn p_α D_α := fun ξ hξ => by
      obtain_dep ⟨hξα, w, u, y, γ, hKw, hKu, hwp⟩ := (hDspec ξ).mp hξ
      have hwpα : M.mem w p_α := (hpαSpec w).mpr ⟨hwp, u, y, ξ, γ, hKw, hKu, hξα⟩
      exact ⟨w, hwpα, (hm_spec w ξ).mpr ⟨hwpα, (hφM w ξ).mpr ⟨u, y, γ, hKw, hKu⟩⟩⟩
    obtain ⟨f₁, hf₁⟩ := ZFC.surjection_bound_l I hZFC hm_fn hm_surj
    obtain_dep ⟨f_inc, hf_inc⟩ := ZF.exists_inclusionInjection hZF I fun w hw => ((hpαSpec w).mp hw).1
    obtain_dep ⟨f_p, hf_p⟩ := hCond.2.2
    obtain_dep ⟨f_inc_p, hf_inc_p⟩ := ZF.exists_compositionInjection hZF I hf_inc hf_p
    have hD_le_ω : M.CardinalLessOrEqual I D_α ω :=
      ZF.exists_compositionInjection hZF I hf₁ hf_inc_p
    obtain_dep ⟨f_D, hf_D⟩ := hD_le_ω
    obtain_dep ⟨g, hg_fn, hg_retract⟩ := ZF.injection_retract_l I hZF hf_D
      (fun ξ hξ => ((hDspec ξ).mp hξ).1) ((hDspec ξ₀).mp hξ₀D).1
    obtain_dep ⟨β, hβα, hβbound⟩ := hαCof g hg_fn
    refine ⟨β, hβα, fun w u y ξ γ hwp hKw hKu hξα => ?_⟩
    have hξD : M.mem ξ D_α := (hDspec ξ).mpr ⟨hξα, w, u, y, γ, hKw, hKu, hwp⟩
    obtain_dep ⟨n, _, hnξ⟩ := hf_D.1.2.2 ξ hξD
    exact hβbound n ξ (hg_retract ξ n hnξ)
  · obtain ⟨β₀, hβ₀α⟩ := hαLim.2.1
    exact ⟨β₀, hβ₀α, fun w u y ξ γ hwp hKw hKu hξα =>
      False.elim (hNe ⟨ξ, (hDspec ξ).mpr ⟨hξα, w, u, y, γ, hKw, hKu, hwp⟩⟩)⟩

/-- `Coll(ω₁, < η)` 满足 `< η`-链条件：每个反链的基数严格小于 `η`。 -/
theorem lcoll_eta_cc_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η V_η B_η R_η : M.Domain} (hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hStrη : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    {A : M.Domain} (hAnti : Antichain_d M B_η R_η B_η A) :
    M.CardinalLess (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) A η := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hωκ : M.mem ω κ := by
    obtain ⟨idω, hidω⟩ := ZF.exists_identityBijection hZF I ω
    exact (hκ.2 ω (hω.isOrdinal hKP)).mpr ⟨idω, hidω.1⟩
  have hκReg := ZFC.hartogs_regular_l I hZFC hω ⟨ZF.omega_cardinal_l I hZF hω,
    ZF.exists_identityBijection hZF I ω |>.imp fun f hf => hf.1⟩ hκ
  obtain ⟨hBsubV, hBEqη⟩ := lcoll_v_eta_equinum_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη
  have hAleη : M.CardinalLessOrEqual I A η := by
    obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hZF I fun a ha => (hAnti.1 a ha).1
    obtain_dep ⟨b, hb⟩ := hBEqη
    exact ZF.exists_compositionInjection hZF I hinc hb.1
  refine ⟨hAleη, fun hEq => ?_⟩
  obtain_dep ⟨F_inj, hFinj⟩ := (hEq.symm hZF I).imp fun f hf => hf.1
  -- 1. 构造 `S_cof` 并证明其在 `η` 上平稳
  let φCof : UnarySchema 1 := {
    code := closedₛ .conj (KP.limit0_m .newest) (.forallE (.imp (Formula.isFunctionFromTo kpair_convention_l .newest (.bound 2) (.bound 1))
      (Formula.existsMem (.bound 1) (.forallE (.forallE (.imp
        (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 3)) (.mem .newest (.bound 2)))))))) }
  obtain_dep ⟨S_cof, hScof_sep⟩ := ZF.separation_exists_d hZF φCof ⟨fun _ => ω, fun _ => ω⟩ η
  have hScof α : M.mem α S_cof ↔ M.mem α η ∧ M.IsLimitOrdinal α ∧
      ∀ g, M.IsSetFunctionFromTo I g ω α → ∃ β, M.mem β α ∧ ∀ n y, M.PairMember I n y g → M.mem y β := by
    refine (hScof_sep α).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φCof, Formula.satisfies_conj_iff, KP.limit0_sat_l hKP, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_isFunctionFromTo_iff I hZF.1,
      Formula.satisfies_existsMem_iff, Formula.satisfies_orderedPairMem_iff I,
      Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  have hScofStat := oc_cof_gt_omega_stationary_l hZFC hω hωη hRegη hκReg hωκ hκη hScof
  obtain ⟨NS_η, hNS⟩ := ns_ideal_exists_l hZF η
  have hPosIff := ns_pos_iff_stationary_l hNS
  have hNormal := ns_normal_l I hZFC hω hωη hRegη hNS
  have hComp := ns_complete_l I hZFC hω hωη hRegη hNS
  have hIdη := ns_is_ideal_l I hZF hω hωη hRegη hNS
  have hScofPos : Id_pos_d η NS_η S_cof := (hPosIff S_cof).mpr hScofStat
  -- 2. Fodor 引理固定 `< α` 截断坐标的上界 `β₀ ∈ η`
  let ρr : Env M 1 := ⟨fun _ => F_inj, fun _ => F_inj⟩
  let φr : BinarySchema 1 := {
    code := closedₛ .conj (.mem .newest (.bound 1))
      (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 3))
        (.forallE (.forallE (.forallE (.forallE (.forallE (.imp
          (.conj (.mem (.bound 4) (.bound 5))
            (.conj (kpair_m (.bound 4) (.bound 3) (.bound 2))
              (.conj (kpair_m (.bound 3) (.bound 1) .newest) (.mem (.bound 1) (.bound 7)))))
          (.mem (.bound 1) (.bound 6)))))))))) }
  have hφr α β : φr.denote ρr α β ↔ M.mem β α ∧ ∃ p, M.PairMember I α p F_inj ∧
      ∀ w u y ξ γ, M.mem w p → KPair_d M w u y → KPair_d M u ξ γ → M.mem ξ α → M.mem ξ β := by
    simp only [schema_eval, φr, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff, kpair_sat_l M hZF.1, and_imp,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨r₀, hr₀, readR₀⟩ := zf_least_in_ordinal_l hZF φr ρr hRegη.isCardinal.1 (fun α hαS => by
    obtain_dep ⟨hαη, hαLim, hαCof⟩ := (hScof α).mp hαS
    obtain_dep ⟨p, hpA, hαp⟩ := hFinj.1.2.2 α hαη
    have hpB := (hAnti.1 p hpA).1
    obtain_dep ⟨β, hβα, hbound⟩ := lcoll_prefix_bound_in_cof_l hZFC hω hColη hpB hαLim hαCof
    exact ⟨β, hRegη.isCardinal.1.transitive α hαη β hβα, (hφr α β).mpr ⟨hβα, p, hαp, hbound⟩⟩)
  have hr₀_reg : ∀ α β, M.mem α S_cof → Rd_entry_d α β r₀ → M.mem β α :=
    fun α β _ hαβ => ((hφr α β).mp (readR₀ α β hαβ).2.2).1
  obtain_dep ⟨β₀, S₁, hβ₀η, hS₁Pos, hS₁Spec⟩ := hNormal S_cof r₀ hScofPos hr₀ hr₀_reg
  have hS₁Sub : M.MemberSubset S₁ η := fun α hα => ((hScof α).mp ((hS₁Spec α).mp hα).1).1
  -- 3. `S₁` 上的截断条件全落在某个小秩层 `V_γ` 内（`|V_γ| ≤ μ < η`）
  obtain_dep ⟨α₀, hα₀η, hmaxκ, hmaxβ⟩ := limit_max_mem_l hZF.1 hRegη.isLimitOrdinal hκη hβ₀η
  obtain_dep ⟨α_b, hαb_η, hα₀b⟩ := hRegη.isLimitOrdinal.2.2 α₀ hα₀η
  obtain_dep ⟨V_b, hVb⟩ := ZF.v_exists_l I hZF (hRegη.isCardinal.1.mem hαb_η)
  obtain_dep ⟨α₂, V₂, hα₂η, _, hV₂, hV_mono2, hPair2⟩ :=
    v_kpair_step_mem_l hZF hRegη.isLimitOrdinal hαb_η hVb
  obtain_dep ⟨α₄, V₄, hα₄η, _, hV₄, _, hPair4⟩ :=
    v_kpair_step_mem_l hZF hRegη.isLimitOrdinal hα₂η hV₂
  obtain_dep ⟨γ₀, hγ₀η, hα₄γ⟩ := hRegη.isLimitOrdinal.2.2 α₄ hα₄η
  obtain ⟨V_γ, hVγ⟩ := ZF.v_exists_l I hZF (hRegη.isCardinal.1.mem hγ₀η)
  have hBaseOrd := hRegη.isCardinal.1.mem hαb_η
  have hPrefix_in_Vγ α (hαS₁ : M.mem α S₁) : ∃ q, M.mem q V_γ ∧
      ∀ w, M.mem w q ↔ ∃ p, M.PairMember I α p F_inj ∧ M.mem w p ∧
        ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ α := by
    obtain ⟨hαScof, hαβ₀⟩ := (hS₁Spec α).mp hαS₁
    have hαη := ((hScof α).mp hαScof).1
    obtain_dep ⟨p, hpA, hαp⟩ := hFinj.1.2.2 α hαη
    have hpB := (hAnti.1 p hpA).1
    have hCond := (hColη.1 p).mp hpB
    let φQ : UnarySchema 1 := {
      code := closedₛ .existsE (.existsE (.existsE (.existsE (.conj (kpair_m (.bound 4) (.bound 3) (.bound 2))
        (.conj (kpair_m (.bound 3) (.bound 1) .newest) (.mem (.bound 1) (.bound 5))))))) }
    obtain_dep ⟨q, hq⟩ := ZF.separation_exists_d hZF φQ ⟨fun _ => α, fun _ => α⟩ p
    have hqSpec w : M.mem w q ↔ M.mem w p ∧
        ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ α := by
      refine (hq w).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φQ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        kpair_sat_l M hZF.1, Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    have hSub_V4 : M.MemberSubset q V₄ := fun w hw => by
      obtain_dep ⟨hwp, u, y, ξ, γ, hKw, hKu, hξα⟩ := (hqSpec w).mp hw
      have hCw := (lcc_kpair_iff_l hZF.1 I w u y).mpr hKw
      obtain_dep ⟨ξ', γ', hKu', _, hγκ, hyξ'⟩ := hCond.2.1 u y ⟨w, hCw, hwp⟩
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKu hKu'
      obtain_dep ⟨p', hαp', hbound_β₀⟩ := ((hφr α β₀).mp (readR₀ α β₀ hαβ₀).2.2).2
      have hξβ₀ : M.mem ξ β₀ :=
        hbound_β₀ w u y ξ γ ((hFinj.1.1.2 α p' p hαp' hαp) ▸ hwp) hKw hKu hξα
      have hβ₀_b : M.mem β₀ α_b := hmaxβ.elim (fun h => hBaseOrd.transitive α₀ hα₀b β₀ h) (fun e => e ▸ hα₀b)
      have hκ_b : M.mem κ α_b := hmaxκ.elim (fun h => hBaseOrd.transitive α₀ hα₀b κ h) (fun e => e ▸ hα₀b)
      have hξb : M.mem ξ α_b := hBaseOrd.transitive β₀ hβ₀_b ξ hξβ₀
      have hγb : M.mem γ α_b := hBaseOrd.transitive κ hκ_b γ hγκ
      have hyb : M.mem y α_b := hBaseOrd.transitive ξ hξb y hyξ'
      exact hPair4 w u y hKw
        (hPair2 u ξ γ hKu (ZF.v_ordinal_mem_l I hZF hVb hξb) (ZF.v_ordinal_mem_l I hZF hVb hγb))
        (hV_mono2 y (ZF.v_ordinal_mem_l I hZF hVb hyb))
    have hqVγ : M.mem q V_γ := (ZF.v_unfold_l I hZF hVγ q).mpr ⟨α₄, V₄, hα₄γ, hV₄, hSub_V4⟩
    refine ⟨q, hqVγ, fun w => (hqSpec w).trans ⟨fun ⟨hwp, hrest⟩ => ⟨p, hαp, hwp, hrest⟩,
      fun ⟨p', hαp', hwp', hrest⟩ => ⟨(hFinj.1.1.2 α p' p hαp' hαp) ▸ hwp', hrest⟩⟩⟩
  -- 4. 映射 `G₁ : V_γ → 𝒫(η)` 收集每个前缀对应的 `S₁`-纤维，再通过 `g : V_γ ↪ μ` 与 `< η`-完备性抽平稳纤维 `S₂`
  obtain_dep ⟨μ, hμη, g, hg⟩ := ZFC.inaccessible_level_small_l I hZFC hω hωη hRegη hStrη hγ₀η hVγ
  obtain ⟨P_η, hPη⟩ := ZF.exists_powerSet hZF η
  let ρQ : Env M 2 := (⟨fun _ => F_inj, fun _ => F_inj⟩ : Env M 1).push S₁
  let φQ : BinarySchema 2 := {
    code := closedₛ .forallE (.iff (.mem .newest (.bound 1))
      (.conj (.mem .newest (.bound 3))
        (.forallE (.iff (.mem .newest (.bound 3))
          (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 6))
            (.conj (.mem (.bound 1) .newest) (.existsE (.existsE (.existsE (.existsE
              (.conj (kpair_m (.bound 5) (.bound 3) (.bound 2))
                (.conj (kpair_m (.bound 3) (.bound 1) .newest)
                  (.mem (.bound 1) (.bound 6))))))))))))))) }
  have hφQ q T : φQ.denote ρQ q T ↔ ∀ α, M.mem α T ↔ M.mem α S₁ ∧
      ∀ w, M.mem w q ↔ ∃ p, M.PairMember I α p F_inj ∧ M.mem w p ∧
        ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ α := by
    simp only [schema_eval, φQ, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_orderedPairMem_iff I, kpair_sat_l M hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  let ψSep : UnarySchema 2 := {
    code := closedₛ .forallE (.iff (.mem .newest (.bound 2))
      (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 4))
        (.conj (.mem (.bound 1) .newest) (.existsE (.existsE (.existsE (.existsE
          (.conj (kpair_m (.bound 5) (.bound 3) (.bound 2))
            (.conj (kpair_m (.bound 3) (.bound 1) .newest)
              (.mem (.bound 1) (.bound 6)))))))))))) }
  have hψSep q α : ψSep.denote ((⟨fun _ => F_inj, fun _ => F_inj⟩ : Env M 1).push q) α ↔
      ∀ w, M.mem w q ↔ ∃ p, M.PairMember I α p F_inj ∧ M.mem w p ∧
        ∃ u y ξ γ, KPair_d M w u y ∧ KPair_d M u ξ γ ∧ M.mem ξ α := by
    simp only [schema_eval, ψSep, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, kpair_sat_l M hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨G₁, hG₁fn, hG₁spec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φQ ρQ
    (source := V_γ) (target := P_η)
    (fun q _ => by
      obtain_dep ⟨T, hT⟩ := ZF.separation_exists_d hZF ψSep ((⟨fun _ => F_inj, fun _ => F_inj⟩ : Env M 1).push q) S₁
      exact ⟨T, (hφQ q T).mpr fun α => (hT α).trans (and_congr_right fun _ => hψSep q α)⟩)
    (fun q _ T₁ T₂ h1 h2 => hZF.1.eq_of_same_members T₁ T₂ fun α =>
      ((hφQ q T₁).mp h1 α).trans ((hφQ q T₂).mp h2 α).symm)
    (fun q T _ h => (hPη T).mpr fun α hα => hS₁Sub α (((hφQ q T).mp h α).mp hα).1)
  have hGoodQ : ∃ q₀ T₀, M.mem q₀ V_γ ∧ M.PairMember I q₀ T₀ G₁ ∧ ¬ M.mem T₀ NS_η := by
    apply Classical.byContradiction
    intro hAllNS
    obtain ⟨e₀, he₀⟩ := KP.exists_empty hKP
    let ρM : Env M 2 := (⟨fun _ => g, fun _ => g⟩ : Env M 1).push G₁
    let φM : BinarySchema 2 := {
      code := closedₛ .disj
        (.existsE (.conj (Formula.orderedPairMem kpair_convention_l .newest (.bound 2) (.bound 4))
          (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 3))))
        (.conj (.neg (.existsE (Formula.orderedPairMem kpair_convention_l .newest (.bound 2) (.bound 4))))
          (.forallE (.neg (.mem .newest (.bound 1))))) }
    have hφM i T : φM.denote ρM i T ↔
        (∃ q, M.PairMember I q i g ∧ M.PairMember I q T G₁) ∨
        ((¬ ∃ q, M.PairMember I q i g) ∧ ∀ x, ¬ M.mem x T) := by
      simp only [schema_eval, φM, Formula.satisfies_disj_iff, Formula.satisfies_exists_iff,
        Formula.satisfies_conj_iff, Formula.satisfies_orderedPairMem_iff I,
        Formula.satisfies_neg_iff, Formula.satisfies_forall_iff, Formula.satisfies_mem_iff,
        Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    obtain_dep ⟨F_ns, hFns_fn, hFns_spec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φM ρM
      (source := μ) (target := NS_η)
      (fun i _ => by
        by_cases hEx : ∃ q, M.PairMember I q i g
        · obtain_dep ⟨q, hqi⟩ := hEx
          obtain_dep ⟨T, _, hqT⟩ := hG₁fn.2.2 q (hg.1.input_mem_of_pairMember hqi)
          exact ⟨T, (hφM i T).mpr (Or.inl ⟨q, hqi, hqT⟩)⟩
        · exact ⟨e₀, (hφM i e₀).mpr (Or.inr ⟨hEx, he₀⟩)⟩)
      (fun i _ T₁ T₂ h1 h2 => by
        rcases (hφM i T₁).mp h1 with ⟨q₁, hq1i, hq1T⟩ | ⟨hNo1, he1⟩ <;>
          rcases (hφM i T₂).mp h2 with ⟨q₂, hq2i, hq2T⟩ | ⟨hNo2, he2⟩
        · have := hg.2 q₁ q₂ i hq1i hq2i
          subst q₂
          exact hG₁fn.1.2 q₁ T₁ T₂ hq1T hq2T
        · exact False.elim (hNo2 ⟨q₁, hq1i⟩)
        · exact False.elim (hNo1 ⟨q₂, hq2i⟩)
        · exact hZF.1.eq_of_same_members T₁ T₂ fun x => iff_of_false (he1 x) (he2 x))
      (fun i T _ h => by
        rcases (hφM i T).mp h with ⟨q, hqi, hqT⟩ | ⟨_, heT⟩
        · exact Classical.byContradiction fun hNot =>
            hAllNS ⟨q, T, hg.1.input_mem_of_pairMember hqi, hqT, hNot⟩
        · obtain_dep ⟨o, ho, hoNS⟩ := hIdη.1.2.1
          exact (hZF.1.eq_of_same_members T o fun x => iff_of_false (heT x) (ho x)) ▸ hoNS)
    have hFn0 := fn0_of_function_l hKP hFns_fn
    obtain_dep ⟨B_un, hBunNS, hBunSpec⟩ := hComp μ F_ns hμη hFn0
    have hS₁_sub_B : M.MemberSubset S₁ B_un := fun α hα => by
      obtain_dep ⟨q, hqVγ, hqSpec⟩ := hPrefix_in_Vγ α hα
      obtain_dep ⟨i, hiμ, hqi⟩ := hg.1.2.2 q hqVγ
      obtain_dep ⟨T, _, hqT⟩ := hG₁fn.2.2 q hqVγ
      have hαT : M.mem α T := ((hφQ q T).mp ((hG₁spec q T).mp hqT).2 α).mpr ⟨hα, hqSpec⟩
      obtain_dep ⟨p_ns, hC_ns, hpF⟩ := (hFns_spec i T).mpr ⟨hiμ, (hφM i T).mpr (Or.inl ⟨q, hqi, hqT⟩)⟩
      have hiT : Rd_entry_d i T F_ns := ⟨p_ns, (lcc_kpair_iff_l hZF.1 I p_ns i T).mp hC_ns, hpF⟩
      exact (hBunSpec α).mpr ⟨hS₁Sub α hα, i, T, hiμ, hiT, hαT⟩
    exact hS₁Pos.2 (hIdη.1.2.2.1 B_un S₁ hBunNS hS₁_sub_B)
  -- 5. 沿 `S₂` 找出一对 `< α₂`-分离的相容条件，破坏反链性质
  obtain_dep ⟨q₀, S₂, hq₀Vγ, hq₀S₂, hS₂notNS⟩ := hGoodQ
  have hS₂Sub : M.MemberSubset S₂ η := fun α hα => hS₁Sub α ((hφQ q₀ S₂).mp ((hG₁spec q₀ S₂).mp hq₀S₂).2 α |>.mp hα).1
  have hS₂Stat := ((hPosIff S₂).mp ⟨hS₂Sub, hS₂notNS⟩).2
  have hClub_η : Oc_club_d η η := ⟨⟨fun _ h => h, fun _ h _ => h⟩, hRegη.isLimitOrdinal.2.2⟩
  obtain_dep ⟨α₁, hα₁S₂', _⟩ := hS₂Stat η hClub_η
  have hα₁η := hS₂Sub α₁ hα₁S₂'
  obtain_dep ⟨p₁, hp₁A, hα₁p₁⟩ := hFinj.1.2.2 α₁ hα₁η
  have hp₁B := (hAnti.1 p₁ hp₁A).1
  obtain_dep ⟨_, b₁, _, hb₁η, hb₁_mem, hb₁B⟩ := lcoll_cond_coord_bound_l hZFC hω hωη hRegη hColη hp₁B
  obtain_dep ⟨δ₁, hδ₁η, hα₁δ₁, hb₁δ₁⟩ := limit_max_mem_l hZF.1 hRegη.isLimitOrdinal hα₁η hb₁η
  obtain_dep ⟨δ₂, hδ₂η, hδ₁₂⟩ := hRegη.isLimitOrdinal.2.2 δ₁ hδ₁η
  obtain_dep ⟨C_tail, hC_tail, hC_tail_spec⟩ := oc_tail_club_l hKP hRegη.isLimitOrdinal hδ₂η
  obtain_dep ⟨α₂, hα₂S₂, hα₂C⟩ := hS₂Stat C_tail hC_tail
  have hα₂η := hS₂Sub α₂ hα₂S₂
  have hδ₂α₂ : M.mem δ₂ α₂ := ((hC_tail_spec α₂).mp hα₂C).2
  have hα₁α₂ : M.mem α₁ α₂ :=
    hα₁δ₁.elim (fun h => (hRegη.isCardinal.1.mem hα₂η).transitive δ₂ hδ₂α₂ α₁
      ((hRegη.isCardinal.1.mem hδ₂η).transitive δ₁ hδ₁₂ α₁ h))
      (fun e => (hRegη.isCardinal.1.mem hα₂η).transitive δ₂ hδ₂α₂ α₁ (e ▸ hδ₁₂))
  have hα₁ne₂ : α₁ ≠ α₂ := fun he => KP.mem_irrefl_d hKP α₁ (he ▸ hα₁α₂)
  obtain_dep ⟨p₂, hp₂A, hα₂p₂⟩ := hFinj.1.2.2 α₂ hα₂η
  have hp₂B := (hAnti.1 p₂ hp₂A).1
  have hp₁ne₂ : p₁ ≠ p₂ := fun he => hα₁ne₂ (hFinj.2 α₁ α₂ p₁ hα₁p₁ (he ▸ hα₂p₂))
  have hq₁Spec w := (((hφQ q₀ S₂).mp ((hG₁spec q₀ S₂).mp hq₀S₂).2 α₁).mp hα₁S₂').2 w
  have hq₂Spec w := (((hφQ q₀ S₂).mp ((hG₁spec q₀ S₂).mp hq₀S₂).2 α₂).mp hα₂S₂).2 w
  obtain ⟨p₁₂, hp₁₂⟩ := KP.exists_unionOfTwo hKP p₁ p₂
  have hp₁₂B : M.mem p₁₂ B_η := by
    have hCond₁ := (hColη.1 p₁).mp hp₁B
    have hCond₂ := (hColη.1 p₂).mp hp₂B
    refine (hColη.1 p₁₂).mpr ⟨⟨fun w hw => ((hp₁₂ w).mp hw).elim (hCond₁.1.1 w) (hCond₂.1.1 w),
      fun u y₁ y₂ ⟨w₁, hC₁, hw₁⟩ ⟨w₂, hC₂, hw₂⟩ => ?_⟩,
      fun u y ⟨w, hCw, hw⟩ => ((hp₁₂ w).mp hw).elim (fun h => hCond₁.2.1 u y ⟨w, hCw, h⟩)
        (fun h => hCond₂.2.1 u y ⟨w, hCw, h⟩),
      lcoll_card_union_two_omega_l hZFC hω hCond₁.2.2 hCond₂.2.2 hp₁₂⟩
    have hKw₁ := (lcc_kpair_iff_l hZF.1 I w₁ u y₁).mp hC₁
    have hKw₂ := (lcc_kpair_iff_l hZF.1 I w₂ u y₂).mp hC₂
    rcases (hp₁₂ w₁).mp hw₁ with hw₁p₁ | hw₁p₂ <;> rcases (hp₁₂ w₂).mp hw₂ with hw₂p₁ | hw₂p₂
    · exact hCond₁.1.2 u y₁ y₂ ⟨w₁, hC₁, hw₁p₁⟩ ⟨w₂, hC₂, hw₂p₁⟩
    · obtain_dep ⟨ξ, γ, hKu, _, _, _⟩ := hCond₁.2.1 u y₁ ⟨w₁, hC₁, hw₁p₁⟩
      have hξS := hb₁_mem w₁ u y₁ ξ γ hw₁p₁ hKw₁ hKu
      have hξδ₁ : M.mem ξ δ₁ ∨ ξ = δ₁ := (hb₁B ξ hξS).elim
        (fun h => hb₁δ₁.elim (fun h1 => Or.inl ((hRegη.isCardinal.1.mem hδ₁η).transitive b₁ h1 ξ h))
          (fun e => Or.inl (e ▸ h)))
        (fun e => e ▸ hb₁δ₁)
      have hξα₂ : M.mem ξ α₂ := hξδ₁.elim
        (fun h => (hRegη.isCardinal.1.mem hα₂η).transitive δ₂ hδ₂α₂ ξ
          ((hRegη.isCardinal.1.mem hδ₂η).transitive δ₁ hδ₁₂ ξ h))
        (fun e => (hRegη.isCardinal.1.mem hα₂η).transitive δ₂ hδ₂α₂ ξ (e ▸ hδ₁₂))
      have hw₂q₀ : M.mem w₂ q₀ := (hq₂Spec w₂).mpr ⟨p₂, hα₂p₂, hw₂p₂, u, y₂, ξ, γ, hKw₂, hKu, hξα₂⟩
      obtain_dep ⟨p₁', hα₁p₁', hw₂p₁', _⟩ := (hq₁Spec w₂).mp hw₂q₀
      have hp₁eq : p₁' = p₁ := hFinj.1.1.2 α₁ p₁' p₁ hα₁p₁' hα₁p₁
      exact hCond₁.1.2 u y₁ y₂ ⟨w₁, hC₁, hw₁p₁⟩ ⟨w₂, hC₂, hp₁eq ▸ hw₂p₁'⟩
    · obtain_dep ⟨ξ, γ, hKu, _, _, _⟩ := hCond₁.2.1 u y₂ ⟨w₂, hC₂, hw₂p₁⟩
      have hξS := hb₁_mem w₂ u y₂ ξ γ hw₂p₁ hKw₂ hKu
      have hξδ₁ : M.mem ξ δ₁ ∨ ξ = δ₁ := (hb₁B ξ hξS).elim
        (fun h => hb₁δ₁.elim (fun h1 => Or.inl ((hRegη.isCardinal.1.mem hδ₁η).transitive b₁ h1 ξ h))
          (fun e => Or.inl (e ▸ h)))
        (fun e => e ▸ hb₁δ₁)
      have hξα₂ : M.mem ξ α₂ := hξδ₁.elim
        (fun h => (hRegη.isCardinal.1.mem hα₂η).transitive δ₂ hδ₂α₂ ξ
          ((hRegη.isCardinal.1.mem hδ₂η).transitive δ₁ hδ₁₂ ξ h))
        (fun e => (hRegη.isCardinal.1.mem hα₂η).transitive δ₂ hδ₂α₂ ξ (e ▸ hδ₁₂))
      have hw₁q₀ : M.mem w₁ q₀ := (hq₂Spec w₁).mpr ⟨p₂, hα₂p₂, hw₁p₂, u, y₁, ξ, γ, hKw₁, hKu, hξα₂⟩
      obtain_dep ⟨p₁', hα₁p₁', hw₁p₁', _⟩ := (hq₁Spec w₁).mp hw₁q₀
      have hp₁eq : p₁' = p₁ := hFinj.1.1.2 α₁ p₁' p₁ hα₁p₁' hα₁p₁
      exact hCond₁.1.2 u y₁ y₂ ⟨w₁, hC₁, hp₁eq ▸ hw₁p₁'⟩ ⟨w₂, hC₂, hw₂p₁⟩
    · exact hCond₂.1.2 u y₁ y₂ ⟨w₁, hC₁, hw₁p₂⟩ ⟨w₂, hC₂, hw₂p₂⟩
  have hCompat : Cmp_d M B_η R_η B_η p₁ p₂ :=
    ⟨p₁₂, ⟨hp₁₂B, fun he => KP.mem_irrefl_d hKP B_η (he ▸ hp₁₂B),
      (hColη.2.2 p₁₂ p₁).mpr ⟨hp₁₂B, hp₁B, fun x hx => (hp₁₂ x).mpr (Or.inl hx)⟩⟩,
      (hColη.2.2 p₁₂ p₂).mpr ⟨hp₁₂B, hp₂B, fun x hx => (hp₁₂ x).mpr (Or.inr hx)⟩⟩
  exact hp₁ne₂ (hAnti.2 p₁ p₂ hp₁A hp₂A hCompat)

end DeltaSystemCC

end YesMetaZFC.SetTheory.Pmax.Prep
