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

/-- 在极限序数内比较两个成员并取较大者。 -/
private theoremₛ limit_max_mem_l {M : Structure.{u}} (hE : Extensional M) {η a b}
    (hLim : M.IsLimitOrdinal η) (ha : M.mem a η) (hb : M.mem b η) :
    ∃ m, M.mem m η ∧ (M.mem a m ∨ a = m) ∧ (M.mem b m ∨ b = m) := by
  rcases hLim.1.compare_eq_l hE ha hb with rfl | hab | hba
  · exact ⟨a, ha, Or.inr rfl, Or.inr rfl⟩
  · exact ⟨b, hb, Or.inl hab, Or.inr rfl⟩
  · exact ⟨a, ha, Or.inr rfl, Or.inl hba⟩

/-- 若 `a, b ∈ V_{α₀}`（`α₀ ∈ θ` 且 `θ` 为极限序数），则 Kuratowski 有序对 `⟨a, b⟩` 落入 `V_{α₂}`。 -/
private theoremₛ v_kpair_step_mem_l {M : Structure.{u}} (hZF : M.Models ZF)
    {θ α₀ V₀ : M.Domain} (hLim : M.IsLimitOrdinal θ) (hα₀ : M.mem α₀ θ)
    (hV₀ : V_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α₀ V₀) :
    ∃ α₂ V₂, M.mem α₂ θ ∧ M.mem α₀ α₂ ∧
      V_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α₂ V₂ ∧
      (∀ x, M.mem x V₀ → M.mem x V₂) ∧
      ∀ p a b, KPair_d M p a b → M.mem a V₀ → M.mem b V₀ → M.mem p V₂ := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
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

/-- 在极限序数 `η` 内，任意成员的后继仍属于 `η`。 -/
private theoremₛ limit_succ_mem_l {M : Structure.{u}} (hKP : M.Models KP) {η α s}
    (hLim : M.IsLimitOrdinal η) (hα : M.mem α η) (hs : M.SuccessorOf s α) : M.mem s η := by
  obtain_dep ⟨β, hβη, hαβ⟩ := hLim.2.2 α hα
  have hβOrd := hLim.1.mem hβη
  rcases KP.ordinal_trichotomy_l hKP (KP.successor_isOrdinal hKP (hLim.1.mem hα) hs) hβOrd with
    rfl | hsβ | hβs
  · exact hβη
  · balance [hLim.1.transitive]
  · rcases (hs β).mp hβs with hβα | hEq
    · exact False.elim (KP.mem_irrefl_d hKP β (hβOrd.transitive α hαβ β hβα))
    · exact False.elim (KP.mem_irrefl_d hKP α ((hKP.1.eq_of_same_members β α hEq) ▸ hαβ))

section
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP Z))

/-- 提取条件 `p ∈ B_η` 的第一坐标集合 `S_p ⊆ η` 并给出其上界 `b_p ∈ η`（`M.CardinalLessOrEqual I S_p ω`）。 -/
private theoremₛ lcoll_cond_coord_bound_l
    {ω κ η B_η R_η p : M.Domain} (_hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hRegη : M.IsRegularCardinal I η) (hColη : Lcoll_d I ω κ η B_η R_η)
    (hp : M.mem p B_η) :
    ∃ S_p b_p, M.MemberSubset S_p η ∧ M.mem b_p η ∧
      (∀ w u y ξ γ, M.mem w p → KPair_d M w u y → KPair_d M u ξ γ → M.mem ξ S_p) ∧
      ∀ ξ, M.mem ξ S_p → M.mem ξ b_p ∨ ξ = b_p := by
  let hZF := Z
  have hCond := (hColη.1 p).mp hp
  letₛ (point) G_c := ⟪w ∈ p ↦ ξ ∈ η | ∃ u y γ, KPair_d(w, u, y) ∧ KPair_d(u, ξ, γ)⟫ using I
  case value =>
    intro w hw
    obtain_dep ⟨u, y, hCw⟩ := hCond.1.1 w hw
    obtain_dep ⟨ξ, γ, hKu, hξη, _, _⟩ := hCond.2.1 u y ⟨w, hCw, hw⟩
    refine ⟨ξ, hξη, ⟨u, y, γ, (prep_kpair_iff_l hZF.1 I w u y).mp hCw, hKu⟩, fun ξ₂ ⟨u₂, _, _, hKw2, hKu2⟩ => ?_⟩
    obtain ⟨rfl, _⟩ := kpair_injective_l M ((prep_kpair_iff_l hZF.1 I w u y).mp hCw) hKw2
    exact (kpair_injective_l M hKu hKu2).1
  letₛ S_p := ⟪ranₛ(G_c)⟫
  have hSpSub : M.MemberSubset S_p η := fun ξ hξ => by
    balance [hG_c.output_mem_of_pairMember] via [(hS_p ξ).mp hξ]
  have hGc_sub : M.IsSetFunctionFromTo I G_c p S_p :=
    ⟨hG_c.1, hG_c.2.1, fun w hw => let ⟨ξ, _, hwξ⟩ := hG_c.2.2 w hw;
      ⟨ξ, (hS_p ξ).mpr ⟨w, hwξ⟩, hwξ⟩⟩
  have hSpSurj : M.IsSetSurjectiveOnto I G_c p S_p := fun ξ hξ =>
    ((hS_p ξ).mp hξ).imp fun w hw => ⟨hG_c.input_mem_of_pairMember hw, hw⟩
  obtain_dep ⟨f_S, hf_S⟩ := ZFC.surjection_bound_l I hZFC hGc_sub hSpSurj
  obtain_dep ⟨f_p, hf_p⟩ := hCond.2.2
  have hSpLeω : M.CardinalLessOrEqual I S_p ω := by balance [ZF.exists_compositionInjection]
  obtain_dep ⟨b_p, hb_pη, hSpB⟩ := (ZF.small_subset_bounded_l I hZF hRegη hSpSub hωη hSpLeω).exists_bound
  exact_pack ⟨S_p, b_p, hSpSub, hb_pη, fun w u y ξ γ hw hKw hKu =>
    (hS_p ξ).mpr ⟨w, (eG_c w ξ).mpr ⟨hw, ⟨u, y, γ, hKw, hKu⟩⟩⟩,
    fun ξ h => (hSpB ξ h).symm⟩

/-- Woodin 基数 `η` 强不可达，且 `ω₁ = h(ω) ∈ η`。 -/
theoremₛ woodin_inaccessible_above_omega1_l
    {ω κ η} (hω : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (hW : Woodin_d I η) :
    M.mem ω η ∧ M.IsRegularCardinal I η ∧ M.IsStrongLimitCardinal I η ∧
      M.IsRegularCardinal I κ ∧ M.mem ω κ ∧ M.mem κ η := by
  let hZF := Z
  let hKP := ZF.modelsKP hZF
  obtain_dep ⟨ω₀, _, hω₀, hωδ, hRegη, hStrη, _, _⟩ := hW
  have hωEq : ω₀ = ω := hω₀.eq_l hZF.1 hω
  subst ω₀
  letₛ idω := ⟪idₛ(ω)⟫ using I
  have hωκ : M.mem ω κ := (hκ.2 ω (hω.isOrdinal hKP)).mpr ⟨idω, hidω.1⟩
  have hκReg := ZFC.hartogs_regular_l I hZFC hω ⟨ZF.omega_cardinal_l I hZF hω, idω, hidω.1⟩ hκ
  letₛ Pω := ⟪𝒫(ω)⟫
  obtain_dep ⟨μ, hμη, hPωμ⟩ := ZF.ordinal_small_bound_l I hZF hRegη.isCardinal.1 (hStrη.2 ω hωδ Pω hPω)
  have hμOrd := hRegη.isCardinal.1.mem hμη
  have hκη : M.mem κ η := by
    rcases KP.ordinal_trichotomy_l hKP hμOrd hκ.1 with rfl | hμκ | hκμ
    · exact hμη
    · have hμω := (hκ.2 μ hμOrd).mp hμκ
      have hPωω : M.CardinalLessOrEqual I Pω ω := by
        obtain ⟨f₁, hf₁⟩ := hPωμ
        balance [ZF.exists_compositionInjection] via [hμω]
      have hEq := ZF.equinumerous_of_cardinalLessOrEqual hZF I
        (ZF.exists_singletonInjectionToPowerSet hZF I hPω) hPωω
      exact False.elim ((ZF.cardinalLess_powerSet hZF I hPω).2 hEq)
    · balance [hRegη.isCardinal.1.transitive]
  exact_pack ⟨hωδ, hRegη, hStrη, hκReg, hωκ, hκη⟩

/-- 条件集满足 `B_η ⊆ V_η` 且 `B_η ≈ η`。 -/
theoremₛ lcoll_v_eta_equinum_l
    {ω κ η V_η B_η R_η} (hω hωη hκ) (hκη : M.mem κ η) (hRegη)
    (hStrη : M.IsStrongLimitCardinal I η) (hVη : V_d I η V_η) (hColη) :
    M.MemberSubset B_η V_η ∧ M.Equinumerous I B_η η := by
  classical
  let hZF := Z
  let hKP := ZF.modelsKP hZF
  letₛ idω := ⟪idₛ(ω)⟫ using I
  have hωκ : M.mem ω κ := (hκ.2 ω (hω.isOrdinal hKP)).mpr ⟨idω, hidω.1⟩
  have hH_Vη : H_d I η V_η := ZFC.inaccessible_hereditary_l I hZFC hω hωη hRegη hStrη hVη
  have hVtr : M.TransitiveSet V_η := v_transitive_l I hVη
  have hSubV : M.MemberSubset B_η V_η := fun p hp => by
    have hCond := (hColη.1 p).mp hp
    refine ZFC.h_small_closed_l I hZFC hω hRegη hωη hH_Vη (fun w hw => ?_) hωη hCond.2.2
    obtain_dep ⟨u, y, hCw⟩ := hCond.1.1 w hw
    obtain_dep ⟨ξ, γ, hKu, hξη, hγκ, hyξ⟩ := hCond.2.1 u y ⟨w, hCw, hw⟩
    have hξV : M.mem ξ V_η := ZF.v_ordinal_mem_l I hZF hVη hξη
    have hγV : M.mem γ V_η := ZF.v_ordinal_mem_l I hZF hVη (hRegη.isCardinal.1.transitive κ hκη γ hγκ)
    have huV : M.mem u V_η := ZFC.h_kpair_l hZFC hω hRegη hωη hH_Vη hKu hξV hγV
    exact ZFC.h_kpair_l hZFC hω hRegη hωη hH_Vη ((prep_kpair_iff_l hZF.1 I w u y).mp hCw) huV (hVtr ξ hξV y hyξ)
  have hB_le_η : M.CardinalLessOrEqual I B_η η := by
    obtain ⟨f_Vη, hf_Vη⟩ := ZFC.inaccessible_enumeration_l I hZFC hω hωη hRegη hStrη hVη
    letₛ g_inv := ⟪invₛ(f_Vη)⟫ via hf_Vη
    letₛ inc := ⟪B_η ↪ V_η⟫ using I via hSubV
    balance [ZF.exists_compositionInjection, hg_inv.1]
  have hη_le_B : M.CardinalLessOrEqual I η B_η := by
    letₛ e₀ := ⟪∅[M]⟫
    have he₀κ : M.mem e₀ κ := hκ.1.transitive ω hωκ e₀ (by
      obtain_dep ⟨z, hz, hzω⟩ := hω.1.1
      exact (hZF.1.eq_of_same_members z e₀ fun x => iff_of_false (hz x) (he₀ x)) ▸ hzω)
    letₛ F_emb := ⟪α ∈ η ↦ q ∈ B_η |
      ∃ s u w, (∀ x, x ∈ s ↔ x ∈ α ∨ x = α) ∧ (∀ z, z ∈ q ↔ z = w) ∧ KPair_d(u, s, e₀) ∧ KPair_d(w, u, α)⟫ using I
      with hFfn, hFspec
    case total =>
      intro α _
      obtain_dep ⟨s, hs⟩ := KP.exists_successor hKP α
      obtain_dep ⟨u, hCu⟩ := I.total s e₀
      obtain_dep ⟨w, hCw⟩ := I.total u α
      obtain_dep ⟨q, hq⟩ := KP.exists_singleton hKP w
      have hs' : ∀ x, M.mem x s ↔ M.mem x α ∨ x = α := fun x =>
        (hs x).trans (or_congr Iff.rfl ⟨hZF.1.eq_of_same_members x α, fun h _ => h ▸ Iff.rfl⟩)
      exact ⟨q, ⟨s, u, w, hs', hq, (prep_kpair_iff_l hZF.1 I u s e₀).mp hCu,
        (prep_kpair_iff_l hZF.1 I w u α).mp hCw⟩⟩
    case unique =>
      intro α _ q₁ q₂ h1 h2
      obtain_dep ⟨s₁, u₁, w₁, hs₁, hq₁, hu₁, hw₁⟩ := h1
      obtain_dep ⟨s₂, u₂, w₂, hs₂, hq₂, hu₂, hw₂⟩ := h2
      have hs_eq := hZF.1.eq_of_same_members s₁ s₂ fun x => (hs₁ x).trans (hs₂ x).symm
      subst hs_eq
      have hu_eq := kpair_unique_l M hZF.1 hu₁ hu₂
      subst hu_eq
      have hw_eq := kpair_unique_l M hZF.1 hw₁ hw₂
      subst hw_eq
      exact hZF.1.eq_of_same_members q₁ q₂ fun z => (hq₁ z).trans (hq₂ z).symm
    case bound =>
      intro α q hα h
      obtain_dep ⟨s, u, w, hs, hq, hu, hw⟩ := h
      have hs_succ : M.SuccessorOf s α := fun x =>
        (hs x).trans (or_congr Iff.rfl ⟨fun h _ => h ▸ Iff.rfl, hZF.1.eq_of_same_members x α⟩)
      have hsη := limit_succ_mem_l hKP hRegη.isLimitOrdinal hα hs_succ
      have hFun : M.IsSetFunction I q :=
        ⟨fun z hz => ⟨u, α, (prep_kpair_iff_l hZF.1 I z u α).mpr (((hq z).mp hz).symm ▸ hw)⟩,
         fun u' y₁ y₂ ⟨z₁, hC₁, hz₁⟩ ⟨z₂, hC₂, hz₂⟩ =>
          (kpair_injective_l M ((prep_kpair_iff_l hZF.1 I w u' y₁).mp ((hq z₁).mp hz₁ ▸ hC₁))
            ((prep_kpair_iff_l hZF.1 I w u' y₂).mp ((hq z₂).mp hz₂ ▸ hC₂))).2⟩
      have hPairs : ∀ u' y', M.PairMember I u' y' q →
          ∃ ξ γ, KPair_d M u' ξ γ ∧ M.mem ξ η ∧ M.mem γ κ ∧ M.mem y' ξ := by
        rintro u' y' ⟨z, hC, hz⟩
        obtain ⟨rfl, hy'⟩ := kpair_injective_l M
          ((prep_kpair_iff_l hZF.1 I w u' y').mp ((hq z).mp hz ▸ hC)) hw
        exact_pack ⟨s, e₀, hu, hsη, he₀κ, hy'.symm ▸ (hs α).mpr (Or.inr rfl)⟩
      have hLe : M.CardinalLessOrEqual I q ω :=
        lcoll_card_insert_omega_l hZF hω
          (ZF.exists_inclusionInjection hZF I fun z hz => False.elim (he₀ z hz))
          fun z => (hq z).trans ⟨Or.inr, fun h => h.elim (fun hz => False.elim (he₀ z hz)) id⟩
      exact (hColη.1 q).mpr ⟨hFun, hPairs, hLe⟩
    refine ⟨F_emb, hFfn, fun α₁ α₂ q h1 h2 => ?_⟩
    obtain_dep ⟨_, _, w₁, _, hq₁, _, hw₁⟩ := ((hFspec α₁ q).mp h1).2
    obtain_dep ⟨_, _, w₂, _, hq₂, _, hw₂⟩ := ((hFspec α₂ q).mp h2).2
    have hweq : w₁ = w₂ := (hq₂ w₁).mp ((hq₁ w₁).mpr rfl)
    subst hweq
    exact (kpair_injective_l M hw₁ hw₂).2
  exact ⟨hSubV, by balance [ZF.equinumerous_of_cardinalLessOrEqual]⟩

end

end CardinalsAndRank

section DeltaSystemCC

variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP Z))

/-- 在不可达基数 `η` 中，对 `ω`-序列有界（即共尾度 `> ω`）的极限序数集平稳。 -/
theoremₛ oc_cof_gt_omega_stationary_l
    {ω κ η S_cof : M.Domain} (_hω : M.IsOmega ω) (_hωη : M.mem ω η)
    (hRegη : M.IsRegularCardinal I η) (hκReg : M.IsRegularCardinal I κ)
    (hωκ : M.mem ω κ) (hκη : M.mem κ η)
    (hS : ∀ α, M.mem α S_cof ↔ M.mem α η ∧ M.IsLimitOrdinal α ∧
      ∀ g, M.IsSetFunctionFromTo I g ω α →
        ∃ β, M.mem β α ∧ ∀ n y, M.PairMember I n y g → M.mem y β) :
    Oc_stationary_d η S_cof := by
  let hZF := Z
  let hKP := ZF.modelsKP hZF
  refine ⟨fun α hα => ((hS α).mp hα).1, fun C hC => ?_⟩
  let φN : BinarySchema 1 := { code := closedₛ .conj (.mem (.bound 1) .newest) (.mem .newest (.bound 2)) }
  have hφN γ δ : φN.denote ⟨fun _ => C, fun _ => C⟩ γ δ ↔ M.mem γ δ ∧ M.mem δ C := by
    simp only [schema_eval, φN, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨G₀, hG₀, readG₀⟩ := zf_least_in_ordinal_l hZF φN ⟨fun _ => C, fun _ => C⟩ hRegη.isCardinal.1
    fun γ hγ => let ⟨δ, hδC, hγδ⟩ := hC.2 γ hγ; ⟨δ, hC.1.1 δ hδC, (hφN γ δ).mpr ⟨hγδ, hδC⟩⟩
  letₛ e₀ := ⟪∅[M]⟫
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
    letₛ ran_f := ⟪ranₛ(f)⟫
    letₛ U := ⟪⋃ran_f⟫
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
    letₛ Bad := ⟪α ∈ κ |
      ∃ v, ⟨α, v⟩[_] ∈ F_seq ∧ ¬ (v ∈ C ∧ ∀ ξ u, ξ ∈ α → ⟨ξ, u⟩[_] ∈ F_seq → u ∈ v)⟫ using I
    have hNeBad : ∃ α, M.mem α Bad := by
      apply Classical.byContradiction
      intro hNo
      exact hBadEx fun α hα v hv => Classical.byContradiction fun hn => hNo ⟨α, (hBad α).mpr ⟨hα, v, hv, hn⟩⟩
    obtain_dep ⟨α, hαBad, hαMin⟩ := hκReg.isCardinal.1.wellOrder.least Bad
      (fun x hx => ((hBad x).mp hx).1) hNeBad
    obtain_dep ⟨hακ, v, hαv, hvBad⟩ := (hBad α).mp hαBad
    obtain_dep ⟨f, hRestr, hRecSat⟩ := hFrec.2 α hακ v hαv
    obtain_dep ⟨U, hUspec, hUcases⟩ := (hφRec f v).mp hRecSat
    have hIH ξ (hξ : M.mem ξ α) u (hξu : M.PairMember I ξ u F_seq) :
        M.mem u C ∧ ∀ ζ w, M.mem ζ ξ → M.PairMember I ζ w F_seq → M.mem w u := by
      apply Classical.byContradiction
      intro hno
      have hξκ := hκReg.isCardinal.1.transitive α hακ ξ hξ
      have hξBad : M.mem ξ Bad := (hBad ξ).mpr ⟨hξκ, u, hξu, hno⟩
      rcases hαMin ξ hξBad with hSame | hαξ
      · exact KP.mem_irrefl_d hKP ξ ((hZF.1.eq_of_same_members α ξ hSame) ▸ hξ)
      · balance [KP.mem_irrefl_d, ((hκReg.isCardinal.1.mem hακ).transitive ξ hξ α hαξ)]
    have hUη : M.mem U η := by
      have hUSub : M.MemberSubset U η := fun z hz => by
        obtain_dep ⟨ξ, u, hξu, hzu⟩ := (hUspec z).mp hz
        have hξα : M.mem ξ α := ((hRestr.2 ξ u).mp hξu).1
        have huC := (hIH ξ hξα u ((hRestr.2 ξ u).mp hξu).2).1
        balance [hRegη.isCardinal.1.transitive, hC.1.1]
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
      letₛ ran_f := ⟪ranₛ(f)⟫
      have hranSub : M.MemberSubset ran_f η := fun u hu => by
        obtain ⟨ξ, hξu⟩ := (hran_f u).mp hu
        have hξα : M.mem ξ α := ((hRestr.2 ξ u).mp hξu).1
        exact hC.1.1 u (hIH ξ hξα u ((hRestr.2 ξ u).mp hξu).2).1
      have hαOrd := hκReg.isCardinal.1.mem hακ
      letₛ id_α := ⟪idₛ(α)⟫ using I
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
      balance [ordinal_down_l, hRegη.isCardinal.1]
    rcases hUcases with ⟨_, hUv⟩ | ⟨hNo, _⟩
    · obtain_dep ⟨hUv', hvC⟩ := (hφN U v).mp (readG₀ U v hUv).2.2
      refine hvBad ⟨hvC, fun ξ u hξα hξu => ?_⟩
      have hSubU : M.MemberSubset u U := fun z hz => (hUspec z).mpr
        ⟨ξ, u, (hRestr.2 ξ u).mpr ⟨hξα, hξu⟩, hz⟩
      have huη := hC.1.1 u (hIH ξ hξα u hξu).1
      have hUOrd : M.IsOrdinal U := hRegη.isCardinal.1.mem hUη
      rcases KP.ordinal_trichotomy_l hKP (hRegη.isCardinal.1.mem huη) hUOrd with rfl | huU | hUu
      · exact hUv'
      · exact (hRegη.isCardinal.1.mem (hC.1.1 v hvC)).transitive U hUv' u huU
      · exact False.elim (KP.mem_irrefl_d hKP U (hSubU U hUu))
    · exact False.elim (hNo hUη)
  letₛ ranF := ⟪ranₛ(F_seq)⟫ via hFrec.1.2
  have hranSub : M.MemberSubset ranF η := fun v hv => by
    obtain ⟨α, hαv⟩ := (hranF v).mp hv
    exact hC.1.1 v (hStep α (hF_in hαv) v hαv).1
  letₛ id_κ := ⟪idₛ(κ)⟫ using I
  have hranLe : M.CardinalLessOrEqual I ranF κ := ZF.ordinal_image_bound_l I hZF hκReg.isCardinal.1
    ⟨id_κ, hid_κ.1⟩ ⟨hFrec.1.2.1, hFrec.1.2.2, fun α hα => by
      obtain ⟨v, hαv⟩ := (hF_dom α).mp hα
      exact ⟨v, (hranF v).mpr ⟨α, hαv⟩, hαv⟩⟩
    fun v hv => ((hranF v).mp hv).imp fun α hαv => ⟨hF_in hαv, hαv⟩
  obtain_dep ⟨b, hbη, hrb⟩ := (ZF.small_subset_bounded_l I hZF hRegη hranSub hκη hranLe).exists_bound
  letₛ δ := ⟪⋃ranF⟫
  have hδSub : M.MemberSubset δ b := fun x hx => by
    obtain_dep ⟨v, hv, hxv⟩ := (hδ x).mp hx
    rcases hrb v hv with rfl | hvb
    · exact hxv
    · exact (hRegη.isCardinal.1.mem hbη).transitive v hvb x hxv
  have hδOrd : M.IsOrdinal δ := KP.ordinal_of_transitive_l hKP (fun x hx y hy => by
    obtain_dep ⟨v, hv, hxv⟩ := (hδ x).mp hx
    exact (hδ y).mpr ⟨v, hv, (hRegη.isCardinal.1.mem (hranSub v hv)).transitive x hxv y hy⟩)
    fun x hx => (hRegη.isCardinal.1.mem hbη).mem (hδSub x hx)
  have hδη : M.mem δ η := by balance [ordinal_down_l, hRegη.isCardinal.1]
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
  letₛ ranH := ⟪ranₛ(H_fn)⟫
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
private theoremₛ lcoll_prefix_bound_in_cof_l
    {ω κ η B_η R_η p α} (_hω : M.IsOmega ω)
    (hColη : Lcoll_d I ω κ η B_η R_η)
    (hp : M.mem p B_η) (hαLim : M.IsLimitOrdinal α)
    (hαCof : ∀ g, M.IsSetFunctionFromTo I g ω α →
      ∃ β, M.mem β α ∧ ∀ n y, M.PairMember I n y g → M.mem y β) :
    ∃ β, M.mem β α ∧ ∀ w u y ξ γ, M.mem w p → KPair_d M w u y → KPair_d M u ξ γ →
      M.mem ξ α → M.mem ξ β := by
  classical
  let hZF := Z
  have hCond := (hColη.1 p).mp hp
  letₛ p_α := ⟪w ∈ p | ∃ u y ξ γ, KPair_d(w, u, y) ∧ KPair_d(u, ξ, γ) ∧ ξ ∈ α⟫
  letₛ D_α := ⟪ξ ∈ α | ∃ w u y γ, KPair_d(w, u, y) ∧ KPair_d(u, ξ, γ) ∧ w ∈ p⟫
  by_cases hNe : ∃ ξ₀, M.mem ξ₀ D_α
  · obtain ⟨ξ₀, hξ₀D⟩ := hNe
    obtainₛ m_fn, hm_fn, hm_spec := ⟪w ∈ p_α ↦ ξ ∈ D_α | ∃ u y γ, KPair_d(w, u, y) ∧ KPair_d(u, ξ, γ)⟫ using I
    case total =>
      intro w hw
      balance via [hp_α]
    case unique =>
      intro w _ ξ₁ ξ₂ h1 h2
      obtain_dep ⟨u₁, _, _, hKw1, hKu1⟩ := h1
      obtain_dep ⟨u₂, _, _, hKw2, hKu2⟩ := h2
      obtain ⟨rfl, _⟩ := kpair_injective_l M hKw1 hKw2
      exact (kpair_injective_l M hKu1 hKu2).1
    case bound =>
      intro w ξ hw h
      obtain_dep ⟨hwp, u', y', ξ', γ', hKw', hKu', hξ'α⟩ := (hp_α w).mp hw
      obtain_dep ⟨u, y, γ, hKw, hKu⟩ := h
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKw hKw'
      obtain ⟨rfl, _⟩ := kpair_injective_l M hKu hKu'
      exact (hD_α ξ).mpr ⟨hξ'α, w, u, y, γ, hKw, hKu, hwp⟩
    have hm_surj : M.IsSetSurjectiveOnto I m_fn p_α D_α := fun ξ hξ => by
      obtain_dep ⟨hξα, w, u, y, γ, hKw, hKu, hwp⟩ := (hD_α ξ).mp hξ
      have hwpα : M.mem w p_α := (hp_α w).mpr ⟨hwp, u, y, ξ, γ, hKw, hKu, hξα⟩
      exact ⟨w, hwpα, (hm_spec w ξ).mpr ⟨hwpα, ⟨u, y, γ, hKw, hKu⟩⟩⟩
    obtain ⟨f₁, hf₁⟩ := ZFC.surjection_bound_l I hZFC hm_fn hm_surj
    letₛ f_inc := ⟪p_α ↪ p⟫ using I via (fun w hw => ((hp_α w).mp hw).1)
    obtain_dep ⟨f_p, hf_p⟩ := hCond.2.2
    obtainₛ f_D, hf_D := ⟪f_p ∘ f_inc ∘ f₁⟫ via hf₁, hf_inc, hf_p
    obtain_dep ⟨g, hg_fn, hg_retract⟩ := ZF.injection_retract_l I hZF hf_D
      (fun ξ hξ => ((hD_α ξ).mp hξ).1) ((hD_α ξ₀).mp hξ₀D).1
    obtain_dep ⟨β, hβα, hβbound⟩ := hαCof g hg_fn
    refine ⟨β, hβα, fun w u y ξ γ hwp hKw hKu hξα => ?_⟩
    have hξD : M.mem ξ D_α := (hD_α ξ).mpr ⟨hξα, w, u, y, γ, hKw, hKu, hwp⟩
    obtain_dep ⟨n, _, hnξ⟩ := hf_D.1.2.2 ξ hξD
    balance [hβbound, hg_retract]
  · obtain ⟨β₀, hβ₀α⟩ := hαLim.2.1
    exact ⟨β₀, hβ₀α, fun w u y ξ γ hwp hKw hKu hξα =>
      False.elim (hNe ⟨ξ, (hD_α ξ).mpr ⟨hξα, w, u, y, γ, hKw, hKu, hwp⟩⟩)⟩

/-- `Coll(ω₁, < η)` 满足 `< η`-链条件：每个反链的基数严格小于 `η`。 -/
theoremₛ lcoll_eta_cc_l
    {ω κ η V_η B_η R_η} (hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hκ : M.IsHartogsNumber I κ ω) (hκη hRegη)
    (hStrη : M.IsStrongLimitCardinal I η)
    (hVη : V_d I η V_η) (hColη)
    {A} (hAnti : Antichain_d M B_η R_η B_η A) :
    M.CardinalLess I A η := by
  classical
  let hZF := Z
  let hKP := ZF.modelsKP hZF
  letₛ idω := ⟪idₛ(ω)⟫ using I
  have hωκ : M.mem ω κ := (hκ.2 ω (hω.isOrdinal hKP)).mpr ⟨idω, hidω.1⟩
  have hκReg := ZFC.hartogs_regular_l I hZFC hω ⟨ZF.omega_cardinal_l I hZF hω, idω, hidω.1⟩ hκ
  obtain ⟨hBsubV, hBEqη⟩ := lcoll_v_eta_equinum_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη
  have hAleη : M.CardinalLessOrEqual I A η := by
    letₛ inc := ⟪A ↪ B_η⟫ using I via (fun a ha => (hAnti.1 a ha).1)
    obtain_dep ⟨b, hb⟩ := hBEqη
    balance [ZF.exists_compositionInjection, hb.1]
  refine ⟨hAleη, fun hEq => ?_⟩
  obtain_dep ⟨F_inj, hFinj⟩ := (hEq.symm hZF I).imp fun f hf => hf.1
  -- 1. 构造 `S_cof` 并证明其在 `η` 上平稳
  letₛ S_cof := ⟪α ∈ η |
    Formula.satisfies_isLimitOrdinal_iff(α) ∧ ∀ g, g :[_] ω ⟶ α →
      ∃ β ∈ α, ∀ n y, ⟨n, y⟩[_] ∈ g → y ∈ β⟫ using I
  have hScofStat := oc_cof_gt_omega_stationary_l hZFC hω hωη hRegη hκReg hωκ hκη hS_cof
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
    obtain_dep ⟨hαη, hαLim, hαCof⟩ := (hS_cof α).mp hαS
    obtain_dep ⟨p, hpA, hαp⟩ := hFinj.1.2.2 α hαη
    have hpB := (hAnti.1 p hpA).1
    obtain_dep ⟨β, hβα, hbound⟩ := lcoll_prefix_bound_in_cof_l hZFC hω hColη hpB hαLim hαCof
    exact ⟨β, hRegη.isCardinal.1.transitive α hαη β hβα, (hφr α β).mpr ⟨hβα, p, hαp, hbound⟩⟩)
  have hr₀_reg : ∀ α β, M.mem α S_cof → Rd_entry_d α β r₀ → M.mem β α :=
    fun α β _ hαβ => ((hφr α β).mp (readR₀ α β hαβ).2.2).1
  obtain_dep ⟨β₀, S₁, hβ₀η, hS₁Pos, hS₁Spec⟩ := hNormal S_cof r₀ hScofPos hr₀ hr₀_reg
  have hS₁Sub : M.MemberSubset S₁ η := fun α hα => ((hS_cof α).mp ((hS₁Spec α).mp hα).1).1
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
    have hαη := ((hS_cof α).mp hαScof).1
    obtain_dep ⟨p, hpA, hαp⟩ := hFinj.1.2.2 α hαη
    have hpB := (hAnti.1 p hpA).1
    have hCond := (hColη.1 p).mp hpB
    letₛ q := ⟪w ∈ p | ∃ u y ξ γ, KPair_d(w, u, y) ∧ KPair_d(u, ξ, γ) ∧ ξ ∈ α⟫
    have hSub_V4 : M.MemberSubset q V₄ := fun w hw => by
      obtain_dep ⟨hwp, u, y, ξ, γ, hKw, hKu, hξα⟩ := (hq w).mp hw
      have hCw := (prep_kpair_iff_l hZF.1 I w u y).mpr hKw
      obtain_dep ⟨ξ', γ', hKu', _, hγκ, hyξ'⟩ := hCond.2.1 u y ⟨w, hCw, hwp⟩
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKu hKu'
      obtain_dep ⟨p', hαp', hbound_β₀⟩ := ((hφr α β₀).mp (readR₀ α β₀ hαβ₀).2.2).2
      have hξβ₀ : M.mem ξ β₀ :=
        hbound_β₀ w u y ξ γ ((hFinj.1.1.2 α p' p hαp' hαp) ▸ hwp) hKw hKu hξα
      have hβ₀_b : M.mem β₀ α_b := hmaxβ.elim (fun h => hBaseOrd.transitive α₀ hα₀b β₀ h) (fun e => e ▸ hα₀b)
      have hκ_b : M.mem κ α_b := hmaxκ.elim (fun h => hBaseOrd.transitive α₀ hα₀b κ h) (fun e => e ▸ hα₀b)
      have hξb : M.mem ξ α_b := by balance [hBaseOrd.transitive]
      balance [hPair4, hPair2, ZF.v_ordinal_mem_l, hV_mono2, hBaseOrd.transitive]
    have hqVγ : M.mem q V_γ := (ZF.v_unfold_l I hZF hVγ q).mpr ⟨α₄, V₄, hα₄γ, hV₄, hSub_V4⟩
    refine ⟨q, hqVγ, fun w => (hq w).trans ⟨fun ⟨hwp, hrest⟩ => ⟨p, hαp, hwp, hrest⟩,
      fun ⟨p', hαp', hwp', hrest⟩ => ⟨(hFinj.1.1.2 α p' p hαp' hαp) ▸ hwp', hrest⟩⟩⟩
  -- 4. 映射 `G₁ : V_γ → 𝒫(η)` 收集每个前缀对应的 `S₁`-纤维，再通过 `g : V_γ ↪ μ` 与 `< η`-完备性抽平稳纤维 `S₂`
  obtain_dep ⟨μ, hμη, g, hg⟩ := ZFC.inaccessible_level_small_l I hZFC hω hωη hRegη hStrη hγ₀η hVγ
  letₛ P_η := ⟪𝒫(η)⟫
  obtainₛ G₁, hG₁fn, hG₁spec := ⟪q ∈ V_γ ↦ T ∈ P_η |
    ∀ α, α ∈ T ↔ α ∈ S₁ ∧ ∀ w, w ∈ q ↔ ∃ p, ⟨α, p⟩[_] ∈ F_inj ∧ w ∈ p ∧ ∃ u y ξ γ, KPair_d(w, u, y) ∧ KPair_d(u, ξ, γ) ∧ ξ ∈ α⟫ using I
  case total =>
    intro q _
    obtainₛ T, hT := ⟪α ∈ S₁ | ∀ w, w ∈ q ↔ ∃ p, ⟨α, p⟩[_] ∈ F_inj ∧ w ∈ p ∧
      ∃ u y ξ γ, KPair_d(w, u, y) ∧ KPair_d(u, ξ, γ) ∧ ξ ∈ α⟫ using I
    exact ⟨T, hT⟩
  case unique =>
    exact fun q _ T₁ T₂ h1 h2 => hZF.1.eq_of_same_members T₁ T₂ fun α =>
      (h1 α).trans (h2 α).symm
  case bound => exact fun q T _ h => (hP_η T).mpr fun α hα => hS₁Sub α ((h α).mp hα).1
  have hGoodQ : ∃ q₀ T₀, M.mem q₀ V_γ ∧ M.PairMember I q₀ T₀ G₁ ∧ ¬ M.mem T₀ NS_η := by
    apply Classical.byContradiction
    intro hAllNS
    letₛ e₀ := ⟪∅[M]⟫
    obtainₛ F_ns, hFns_fn, hFns_spec := ⟪i ∈ μ ↦ T ∈ NS_η |
      (∃ q, ⟨q, i⟩[_] ∈ g ∧ ⟨q, T⟩[_] ∈ G₁) ∨ ((¬ ∃ q, ⟨q, i⟩[_] ∈ g) ∧ ∀ x, x ∉ T)⟫ using I
    case total =>
      intro i _
      by_cases hEx : ∃ q, M.PairMember I q i g
      · obtain_dep ⟨q, hqi⟩ := hEx
        obtain_dep ⟨T, _, hqT⟩ := hG₁fn.2.2 q (hg.1.input_mem_of_pairMember hqi)
        exact ⟨T, (Or.inl ⟨q, hqi, hqT⟩)⟩
      · exact ⟨e₀, (Or.inr ⟨hEx, he₀⟩)⟩
    case unique =>
      intro i _ T₁ T₂ h1 h2
      rcases h1 with ⟨q₁, hq1i, hq1T⟩ | ⟨hNo1, he1⟩ <;>
        rcases h2 with ⟨q₂, hq2i, hq2T⟩ | ⟨hNo2, he2⟩
      · have := hg.2 q₁ q₂ i hq1i hq2i
        subst q₂
        balance [hG₁fn.1.2]
      · exact False.elim (hNo2 ⟨q₁, hq1i⟩)
      · exact False.elim (hNo1 ⟨q₂, hq2i⟩)
      · exact hZF.1.eq_of_same_members T₁ T₂ fun x => iff_of_false (he1 x) (he2 x)
    case bound =>
      intro i T _ h
      rcases h with ⟨q, hqi, hqT⟩ | ⟨_, heT⟩
      · exact Classical.byContradiction fun hNot =>
          hAllNS ⟨q, T, hg.1.input_mem_of_pairMember hqi, hqT, hNot⟩
      · obtain_dep ⟨o, ho, hoNS⟩ := hIdη.1.2.1
        exact (hZF.1.eq_of_same_members T o fun x => iff_of_false (heT x) (ho x)) ▸ hoNS
    have hFn0 := fn0_of_function_l hKP hFns_fn
    obtain_dep ⟨B_un, hBunNS, hBunSpec⟩ := hComp μ F_ns hμη hFn0
    have hS₁_sub_B : M.MemberSubset S₁ B_un := fun α hα => by
      obtain_dep ⟨q, hqVγ, hqSpec⟩ := hPrefix_in_Vγ α hα
      obtain_dep ⟨i, hiμ, hqi⟩ := hg.1.2.2 q hqVγ
      obtain_dep ⟨T, _, hqT⟩ := hG₁fn.2.2 q hqVγ
      have hαT : M.mem α T := (((hG₁spec q T).mp hqT).2 α).mpr ⟨hα, hqSpec⟩
      obtain_dep ⟨p_ns, hC_ns, hpF⟩ := (hFns_spec i T).mpr ⟨hiμ, (Or.inl ⟨q, hqi, hqT⟩)⟩
      have hiT : Rd_entry_d i T F_ns := ⟨p_ns, (prep_kpair_iff_l hZF.1 I p_ns i T).mp hC_ns, hpF⟩
      exact (hBunSpec α).mpr ⟨hS₁Sub α hα, i, T, hiμ, hiT, hαT⟩
    balance [hS₁Pos.2, hIdη.1.2.2.1]
  -- 5. 沿 `S₂` 找出一对 `< α₂`-分离的相容条件，破坏反链性质
  obtain_dep ⟨q₀, S₂, hq₀Vγ, hq₀S₂, hS₂notNS⟩ := hGoodQ
  have hS₂Sub : M.MemberSubset S₂ η := fun α hα => hS₁Sub α (((hG₁spec q₀ S₂).mp hq₀S₂).2 α |>.mp hα).1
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
  have hq₁Spec w := ((((hG₁spec q₀ S₂).mp hq₀S₂).2 α₁).mp hα₁S₂').2 w
  have hq₂Spec w := ((((hG₁spec q₀ S₂).mp hq₀S₂).2 α₂).mp hα₂S₂).2 w
  letₛ p₁₂ := ⟪p₁ ∪ p₂⟫
  have hp₁₂B : M.mem p₁₂ B_η := by
    have hCond₁ := (hColη.1 p₁).mp hp₁B
    have hCond₂ := (hColη.1 p₂).mp hp₂B
    refine (hColη.1 p₁₂).mpr ⟨⟨fun w hw => ((hp₁₂ w).mp hw).elim (hCond₁.1.1 w) (hCond₂.1.1 w),
      fun u y₁ y₂ ⟨w₁, hC₁, hw₁⟩ ⟨w₂, hC₂, hw₂⟩ => ?_⟩,
      fun u y ⟨w, hCw, hw⟩ => ((hp₁₂ w).mp hw).elim (fun h => hCond₁.2.1 u y ⟨w, hCw, h⟩)
        (fun h => hCond₂.2.1 u y ⟨w, hCw, h⟩),
      lcoll_card_union_two_omega_l hZFC hω hCond₁.2.2 hCond₂.2.2 hp₁₂⟩
    have hCross {w_a w_b y_a y_b}
        (hwa : M.mem w_a p₁) (hCa : I.Codes w_a u y_a)
        (hwb : M.mem w_b p₂) (hCb : I.Codes w_b u y_b) : y_a = y_b := by
      have hKwa := (prep_kpair_iff_l hZF.1 I w_a u y_a).mp hCa
      have hKwb := (prep_kpair_iff_l hZF.1 I w_b u y_b).mp hCb
      obtain_dep ⟨ξ, γ, hKu, _, _, _⟩ := hCond₁.2.1 u y_a ⟨w_a, hCa, hwa⟩
      have hξS := hb₁_mem w_a u y_a ξ γ hwa hKwa hKu
      have hξδ₁ : M.mem ξ δ₁ ∨ ξ = δ₁ := (hb₁B ξ hξS).elim
        (fun h => hb₁δ₁.elim (fun h1 => Or.inl ((hRegη.isCardinal.1.mem hδ₁η).transitive b₁ h1 ξ h))
          (fun e => Or.inl (e ▸ h)))
        (fun e => e ▸ hb₁δ₁)
      have hξα₂ : M.mem ξ α₂ := hξδ₁.elim
        (fun h => (hRegη.isCardinal.1.mem hα₂η).transitive δ₂ hδ₂α₂ ξ
          ((hRegη.isCardinal.1.mem hδ₂η).transitive δ₁ hδ₁₂ ξ h))
        (fun e => (hRegη.isCardinal.1.mem hα₂η).transitive δ₂ hδ₂α₂ ξ (e ▸ hδ₁₂))
      have hwb_q₀ : M.mem w_b q₀ := (hq₂Spec w_b).mpr ⟨p₂, hα₂p₂, hwb, u, y_b, ξ, γ, hKwb, hKu, hξα₂⟩
      obtain_dep ⟨p₁', hα₁p₁', hwb_p₁', _⟩ := (hq₁Spec w_b).mp hwb_q₀
      have hp₁eq : p₁' = p₁ := by balance [hFinj.1.1.2]
      exact hCond₁.1.2 u y_a y_b ⟨w_a, hCa, hwa⟩ ⟨w_b, hCb, hp₁eq ▸ hwb_p₁'⟩
    rcases (hp₁₂ w₁).mp hw₁ with hw₁p₁ | hw₁p₂ <;> rcases (hp₁₂ w₂).mp hw₂ with hw₂p₁ | hw₂p₂
    · exact hCond₁.1.2 u y₁ y₂ ⟨w₁, hC₁, hw₁p₁⟩ ⟨w₂, hC₂, hw₂p₁⟩
    · exact hCross hw₁p₁ hC₁ hw₂p₂ hC₂
    · exact (hCross hw₂p₁ hC₂ hw₁p₂ hC₁).symm
    · exact hCond₂.1.2 u y₁ y₂ ⟨w₁, hC₁, hw₁p₂⟩ ⟨w₂, hC₂, hw₂p₂⟩
  have hCompat : Cmp_d M B_η R_η B_η p₁ p₂ :=
    ⟨p₁₂, ⟨hp₁₂B, fun he => KP.mem_irrefl_d hKP B_η (he ▸ hp₁₂B),
      (hColη.2.2 p₁₂ p₁).mpr ⟨hp₁₂B, hp₁B, fun x hx => (hp₁₂ x).mpr (Or.inl hx)⟩⟩,
      (hColη.2.2 p₁₂ p₂).mpr ⟨hp₁₂B, hp₂B, fun x hx => (hp₁₂ x).mpr (Or.inr hx)⟩⟩
  exact hp₁ne₂ (hAnti.2 p₁ p₂ hp₁A hp₂A hCompat)

end DeltaSystemCC

end YesMetaZFC.SetTheory.Pmax.Prep
