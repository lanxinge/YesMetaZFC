import YesMetaZFC.Model.Forcing.Truth.ClosedReading
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperBudgetCore
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperNice
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperFactor
import YesMetaZFC.SetTheory.Pmax.Prep.SemiproperStationary
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import YesMetaZFC.SetTheory.CumulativeClosure
import YesMetaZFC.Model.SetTheory.ProjectReflection
import YesMetaZFC.Model.SetTheory.Internal.Uniformization
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.Model.Forcing.TwoStep.Basic

/-! # §7.3e Woodin 半适当反射的坏壳句法与第二类预稠密预算

为 `PMAX_MAXIMALITY.md` §7.3 提供：
1. `Sp_bad_hull_d` / `sp_bad_hull_m` 与全编码坏壳平稳性 `sp_bad_hchi_forall_stationary_l`；
2. 序数在遗传载体内的上界 `h_ordinal_lt_of_mem_l` 与 `Lcoll` 名字条件的降层 `lcoll_nice_sub_drop_l`；
3. 第二类预稠密预算 `budget_predense_step_l`：对所有 `ξ ∈ η` 上的 `(n, p, σ)` 一致选择 `q ≤ p` 与 `β ∈ F₂(ξ)` 使 `σ ∩ τ_{n, β}` 被迫平稳；
4. `ns_predense_at_closed_inacc_l`：在同时关于 `F₀` 与 `F₂` 闭合的不可达 `δ ∈ η` 处，各初段族在 `Coll(ω₁, < δ)` 扩张中成为 `NS_{e(κ)}⁺` 预稠密族。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}}

section BadHullSyntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 坏壳谓词：`Z ⊆ H` 且 `|Z| ≤ ω`，对 `H` 的任意内部成员模型编码 `(cH, RH)` 都不存在保 `κ`-迹且捕获 `A` 的可数初等扩壳 `Y₀`。 -/
set_predicate Sp_bad_hull_d / sp_bad_hull_m (ω κ H A Z) in M using I :=
  ⟪Z ⊆ H ∧ Formula.satisfies_cardinalLessOrEqual_iff(Z, ω) ∧ ∀ cH RH, Smem_d(cH, H, RH) → ¬ (∃ Y₀, Sp_hull_ext_d(ω, κ, cH, H, RH, A, Z, Y₀))⟫

@[simp] theoremₛ sp_bad_hull_closed_l {d} (ω κ H A Z : Term d)
    (hω : ω.freeSupport = []) (hκ : κ.freeSupport = []) (hH : H.freeSupport = [])
    (hA : A.freeSupport = []) (hZ : Z.freeSupport = []) :
    (sp_bad_hull_m (𝒞 := 𝒞) ω κ H A Z).FreeClosed :=
  sp_bad_hull_m_freeClosed ω κ H A Z hω hκ hH hA hZ

/-- 若 `A ⊆ 𝒫(κ)` 在核心 `W = V_{κ+ω}` 上非半适当，则对任意包含 `W` 的正则 `H(χ)` 与其上 club `C_H`，
    `C_H` 中存在对 `H(χ)` 的任意内部模型编码 `(cH, RH)` 都无法保 `κ`-迹扩壳捕获 `A` 的坏壳 `Z`。 -/
theoremₛ sp_bad_hchi_forall_stationary_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ ℓ W χ H A C_H : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ) (hωκ : M.mem ω κ)
    (hAdd : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ℓ κ ω)
    (hW : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ℓ W)
    (hSubκ : ∀ B, M.mem B A → M.MemberSubset B κ)
    (hNegSp : ¬ Sp_semiproper_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ A)
    (hχ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
    (hωχ : M.mem ω χ)
    (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
    (hWH : M.mem W H)
    (hCH : Cc_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω H C_H) :
    ∃ Z, M.mem Z C_H ∧
      Sp_bad_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ H A Z := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨cH₀, RH₀, hMH₀⟩ := smdl_membership_l I hZF
    ⟨ω, ZF.h_ordinal_l I hZF hχ.isLimitOrdinal hH hωχ⟩
  obtain_dep ⟨Z, hZC, hNoY⟩ := sp_bad_hchi_stationary_l hZFC hω hκ hωκ hAdd hW hSubκ hNegSp hχ hωχ hH hMH₀ hWH hCH
  refine ⟨Z, hZC, (hCH.members Z hZC).1, (hCH.members Z hZC).2, fun cH RH hMH ⟨Y₀, hExt⟩ => ?_⟩
  obtain ⟨rfl, rfl⟩ := smem_unique_l I hZF.1 hMH hMH₀
  obtain_dep ⟨_, hYcnt, hZY, hTrace, ⟨dY, SY, hSub, hElem⟩, hCap⟩ := hExt
  exact hNoY ⟨Y₀, dY, SY, hSub, hElem, hZY, hYcnt, hTrace, hCap⟩

end BadHullSyntax

section HereditaryDropHelpers

/-- 若 `χ` 是内部基数且 `α` 是落入 `H(χ)` 中的序数，则必有 `α ∈ χ`。 -/
theoremₛ h_ordinal_lt_of_mem_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {χ H α : M.Domain}
    (hχ : M.IsCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ)
    (hH : H_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ H)
    (hα : M.IsOrdinal α) (hαH : M.mem α H) : M.mem α χ := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  obtain_dep ⟨T, μ, hT, hμ, gT, hgT⟩ := (hH α).mp hαH
  rcases KP.ordinal_trichotomy_l hKP hα hχ.1 with hEq | hαχ | hχα
  · subst α
    obtainₛ F, hF := ⟪χ ↪ T⟫ using I via (hT.1 χ hT.2.1)
    exact False.elim (ZF.cardinal_not_le_member_l I hZF hχ hμ (ZF.exists_compositionInjection hZF I hF hgT))
  · exact hαχ
  · obtainₛ F, hF := ⟪χ ↪ T⟫ using I via (fun x hx => hT.1 α hT.2.1 x (hα.transitive χ hχα x hx))
    exact False.elim (ZF.cardinal_not_le_member_l I hZF hχ hμ (ZF.exists_compositionInjection hZF I hF hgT))

/-- Kuratowski 配对成员均属于任一含其对元素的传递集。 -/
private theoremₛ kpair_coords_in_transitive_l {M : Structure.{u}} {T p a b : M.Domain}
    (hT : M.TransitiveSet T) (hpT : M.mem p T) (hKp : KPair_d M p a b) :
    M.mem a T ∧ M.mem b T := by
  obtain_dep ⟨s, t, hs, ht, hp⟩ := hKp
  exact ⟨hT s (hT p hpT s ((hp s).mpr (Or.inl rfl))) a ((hs a).mpr rfl),
    hT t (hT p hpT t ((hp t).mpr (Or.inr rfl))) b ((ht b).mpr (Or.inr rfl))⟩

/-- 序数集合内的两元最大元（按 `M.mem` 比较）。 -/
private theoremₛ bs_ord_max_l {M : Structure.{u}} (hKP : M.Models KP) {δ : M.Domain}
    (hOrd : M.IsOrdinal δ) {a b} (ha : M.mem a δ) (hb : M.mem b δ) :
    ∃ c, M.mem c δ ∧ (M.mem a c ∨ a = c) ∧ (M.mem b c ∨ b = c) := by
  rcases KP.ordinal_trichotomy_l hKP (hOrd.mem ha) (hOrd.mem hb) with rfl | hab | hba
  · exact ⟨a, ha, Or.inr rfl, Or.inr rfl⟩
  · exact ⟨b, hb, Or.inl hab, Or.inr rfl⟩
  · exact ⟨a, ha, Or.inr rfl, Or.inl hba⟩

/-- 在不可达基数 `δ > ω` 处，任意落入 `V_δ` 的条件 `p ∈ B_δ` 与 nice 名称 `σ ∈ V_δ` 均落入某个真初段 `ξ ∈ δ`。 -/
theoremₛ lcoll_nice_sub_drop_l {M} (hZFC)
    {ω κ δ V_δ B_δ R_δ e₀ σ p}
    (hω : M.IsOmega ω) (hωδ : M.mem ω δ)
    (hRegδ : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ)
    (hStrδ : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ)
    (hVδ : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ V_δ)
    (hColδ : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ δ B_δ R_δ)
    (hκη : M.mem κ δ)
    (hσV : M.mem σ V_δ) (hσNice : Lcoll_nice_sub_d M e₀ κ B_δ σ)
    (hpB : M.mem p B_δ) :
    ∃ ξ, M.mem ξ δ ∧ M.mem κ ξ ∧
      ∀ V_ξ B_ξ R_ξ,
        V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ξ V_ξ →
        Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ ξ B_ξ R_ξ →
        M.mem p B_ξ ∧ M.mem σ V_ξ ∧ Lcoll_nice_sub_d M e₀ κ B_ξ σ := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  have hOrdδ := hRegδ.isCardinal.1
  have hHδ := ZFC.inaccessible_hereditary_l I hZFC hω hωδ hRegδ hStrδ hVδ
  have hBVδ : M.MemberSubset B_δ V_δ :=
    (lcoll_on_inacc_v_mem_l hZFC hω hωδ hRegδ hStrδ hκη hVδ).1 δ B_δ R_δ (fun _ h => h) hColδ
  obtain_dep ⟨ξ₁, V₁, hξ₁δ, hV₁, hσV₁⟩ := (ZF.v_limit_mem_l I hZF hVδ hRegδ.isLimitOrdinal.2.2 σ).mp hσV
  obtain_dep ⟨ξₚ, Vₚ, hξₚδ, hVₚ, hpVₚ⟩ := (ZF.v_limit_mem_l I hZF hVδ hRegδ.isLimitOrdinal.2.2 p).mp (hBVδ p hpB)
  obtain_dep ⟨ξ₀, hξ₀δ, h1₀, hP₀⟩ := bs_ord_max_l hKP hOrdδ hξ₁δ hξₚδ
  obtain_dep ⟨ξ₀', hξ₀'δ, hξ₀ξ₀'⟩ := hRegδ.isLimitOrdinal.2.2 ξ₀ hξ₀δ
  obtain ⟨V₀, hV₀⟩ := ZF.v_exists_l I hZF (hOrdδ.mem hξ₀δ)
  obtain ⟨V₀', hV₀'⟩ := ZF.v_exists_l I hZF (hOrdδ.mem hξ₀'δ)
  letₛ P_pair := ⟪{p, σ}⟫
  have hInV₀ {ξₓ Vₓ x} (hξx : M.mem ξₓ ξ₀ ∨ ξₓ = ξ₀) (hVₓ : V_d I ξₓ Vₓ) (hx : M.mem x Vₓ) : M.mem x V₀ :=
    hξx.elim (fun h => ZF.v_mono_l I hZF hVₓ hV₀ ((hOrdδ.mem hξ₀δ).transitive.memberSubset h) x hx)
      (fun e => (ZF.v_unique_l I hZF hVₓ (e ▸ hV₀)) ▸ hx)
  have hPairV : M.mem P_pair V_δ := ZF.v_mono_l I hZF hV₀' hVδ (hOrdδ.transitive.memberSubset hξ₀'δ) P_pair
    ((ZF.v_unfold_l I hZF hV₀' P_pair).mpr ⟨ξ₀, V₀, hξ₀ξ₀', hV₀, fun z hz =>
      ((hP_pair z).mp hz).elim (fun e => e ▸ hInV₀ hP₀ hVₚ hpVₚ) (fun e => e ▸ hInV₀ h1₀ hV₁ hσV₁)⟩)
  obtain_dep ⟨T, μ, hT, hμ, gT, hgT⟩ := (hHδ P_pair).mp hPairV
  have hpT : M.mem p T := hT.1 P_pair hT.2.1 p ((hP_pair p).mpr (Or.inl rfl))
  have hσT : M.mem σ T := hT.1 P_pair hT.2.1 σ ((hP_pair σ).mpr (Or.inr rfl))
  letₛ A_ord := ⟪α ∈ δ | α ∈ T⟫
  letₛ F_AT := ⟪A_ord ↪ T⟫ using I via (fun α hα => ((hA_ord α).mp hα).2)
  obtain_dep ⟨ξ₂, hξ₂δ, hξ₂Bound⟩ := (ZF.small_subset_bounded_l I hZF hRegδ
    (fun α hα => ((hA_ord α).mp hα).1) hμ
    (ZF.exists_compositionInjection hZF I hF_AT hgT)).exists_bound
  obtain_dep ⟨ξ_a, hξ_aδ, h1a, h2a⟩ := bs_ord_max_l hKP hOrdδ hξ₁δ hξ₂δ
  obtain_dep ⟨ξ_b, hξ_bδ, hκb, h_ab⟩ := bs_ord_max_l hKP hOrdδ hκη hξ_aδ
  obtain_dep ⟨ξ, hξδ, hbξ⟩ := hRegδ.isLimitOrdinal.2.2 ξ_b hξ_bδ
  have hMemOfLe {a b : M.Domain} (hbt : M.mem b ξ) (hab : M.mem a b ∨ a = b) : M.mem a ξ :=
    hab.elim (fun h => (hOrdδ.mem hξδ).transitive b hbt a h) (fun e => e ▸ hbt)
  have h_aξ := hMemOfLe hbξ h_ab
  have hξ₁ξ := hMemOfLe h_aξ h1a
  have hξ₂ξ := hMemOfLe h_aξ h2a
  refine ⟨ξ, hξδ, hMemOfLe hbξ hκb, fun V_ξ B_ξ R_ξ hVξ hColξ => ?_⟩
  have hCondDrop (q : M.Domain) (hqδ : M.mem q B_δ) (hqT : M.mem q T) : M.mem q B_ξ := by
    obtain_dep ⟨hf, hdom, hcnt⟩ := (hColδ.1 q).mp hqδ
    refine (hColξ.1 q).mpr ⟨hf, fun u y ⟨r, hCode, hrq⟩ => ?_, hcnt⟩
    obtain_dep ⟨α, γ, hKu, hαδ, hγκ, hyα⟩ := hdom u y ⟨r, hCode, hrq⟩
    have huT := (kpair_coords_in_transitive_l hT.1 (hT.1 q hqT r hrq) ((prep_kpair_iff_l hZF.1 I r u y).mp hCode)).1
    have hαT := (kpair_coords_in_transitive_l hT.1 huT hKu).1
    have hαξ := hMemOfLe hξ₂ξ ((hξ₂Bound α ((hA_ord α).mpr ⟨hαδ, hαT⟩)).symm)
    balance via []
  refine ⟨hCondDrop p hpB hpT,
    ZF.v_mono_l I hZF hV₁ hVξ ((hOrdδ.mem hξδ).transitive.memberSubset hξ₁ξ) σ hσV₁,
    fun w hw => ?_⟩
  obtain_dep ⟨α, s, q, hα, hs, hqBδ, _, hKw⟩ := hσNice w hw
  have hqBξ := hCondDrop q hqBδ (kpair_coords_in_transitive_l hT.1 (hT.1 σ hσT w hw) hKw).2
  exact_pack ⟨α, s, q, hα, hs, hqBξ, fun hEq => KP.mem_irrefl_d hKP B_ξ (hEq ▸ hqBξ), hKw⟩

/-- 不可达基数 `η > ω` 下，单个条件 `p ∈ B_η` 必落入某个真初段 `γ ∈ η`。 -/
theoremₛ lcoll_drop_cond_l {M} (hZFC)
    {ω κ η V_η B_η R_η p}
    (hω) (hωη : M.mem ω η) (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hStrη : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (hpB : M.mem p B_η) :
    ∃ γ, M.mem γ η ∧ M.mem κ γ ∧
      ∀ B_γ R_γ,
        Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ γ B_γ R_γ →
        M.mem p B_γ := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨e₀, he₀, he₀ω⟩ := hω.1.1
  have he₀η : M.mem e₀ η := by balance [hRegη.isCardinal.1.transitive]
  have he₀V : M.mem e₀ V_η := by balance [ZF.v_ordinal_mem_l]
  obtain_dep ⟨γ, hγη, hκγ, hDrop⟩ := lcoll_nice_sub_drop_l hZFC hω hωη hRegη hStrη hVη hColη (e₀ := e₀) hκη
    he₀V (fun x hw => (he₀ x hw).elim) hpB
  refine ⟨γ, hγη, hκγ, fun B_γ R_γ hColγ => ?_⟩
  obtain ⟨V_γ, hVγ⟩ := ZF.v_exists_l I hZF (hRegη.isCardinal.1.mem hγη)
  exact (hDrop V_γ B_γ R_γ hVγ hColγ).1

end HereditaryDropHelpers

section PredenseBudget

/-- 平稳交存在性公式：`∃ Z, Oc_stationary_d c_κ Z ∧ Z ⊆ σ ∧ Z ⊆ τ`。 -/
set_predicate Ns_inter_stat_d / ns_inter_stat_m (c_κ σ τ) in M satisfies ns_inter_stat_shape_l :=
  ⟪∃ x3, Oc_stationary_d(c_κ, x3) ∧ x3 ⊆ σ ∧ x3 ⊆ τ⟫

@[simp] theoremₛ ns_inter_stat_closed_l {d} (c_κ σ τ : Term d)
    (hc : c_κ.freeSupport = []) (hσ : σ.freeSupport = []) (hτ : τ.freeSupport = []) :
    (ns_inter_stat_m c_κ σ τ).FreeClosed :=
  ns_inter_stat_m_freeClosed c_κ σ τ hc hσ hτ

theoremₛ ns_inter_stat_sat_l {M : Structure.{u}} {d} (ρ : Env M d) (c_κ σ τ) :
    Formula.satisfies ρ (ns_inter_stat_m c_κ σ τ) ↔
      ∃ Z, Oc_stationary_d (c_κ.eval ρ) Z ∧
        M.MemberSubset Z (σ.eval ρ) ∧ M.MemberSubset Z (τ.eval ρ) :=
  ns_inter_stat_shape_l ρ c_κ σ τ

/-- `B_ξ` 作为 `B_η` 在指标截断 `ξ` 下的子条件域刻画（便于在原始一阶公式内消去 `Lcoll_d`）。 -/
set_predicate Lcoll_sub_B_d / lcoll_sub_B_m (B_η ξ B_ξ) in M :=
  ⟪∀ p, p ∈ B_ξ ↔ p ∈ B_η ∧ ∀ w u z, w ∈ p → KPair_d(w, u, z) → ∃ α γ, KPair_d(u, α, γ) ∧ α ∈ ξ⟫

@[simp] theoremₛ lcoll_sub_B_closed_l {d} (B_η ξ B_ξ : Term d)
    (hB : B_η.freeSupport = []) (hξ : ξ.freeSupport = []) (hS : B_ξ.freeSupport = []) :
    (lcoll_sub_B_m B_η ξ B_ξ).FreeClosed :=
  lcoll_sub_B_m_freeClosed B_η ξ B_ξ hB hξ hS

/-- 若 `ξ ⊆ η`，则 `Lcoll_d I ω κ ξ B_ξ R_ξ` 满足 `Lcoll_sub_B_d B_η ξ B_ξ`。 -/
theoremₛ lcoll_sub_B_of_lcoll_l {M : Structure.{u}} (hZF : M.Models ZF)
    {ω κ ξ η B_ξ R_ξ B_η R_η : M.Domain}
    (hSub : M.MemberSubset ξ η)
    (hColξ : Lcoll_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ ξ B_ξ R_ξ)
    (hColη : Lcoll_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ η B_η R_η) :
    Lcoll_sub_B_d B_η ξ B_ξ := by
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  obtain_dep ⟨hBB, _, _, _, _⟩ := lcoll_on_sub_l hKP hSub hColξ hColη
  intro p
  constructor
  · intro hp
    refine ⟨hBB p hp, fun w u z hwp hKw => ?_⟩
    obtain_dep ⟨_, hdom, _⟩ := (hColξ.1 p).mp hp
    balance via [hdom u z ⟨w, (prep_kpair_iff_l hZF.1 I w u z).mpr hKw, hwp⟩]
  · rintro ⟨hpη, hAll⟩
    obtain_dep ⟨hf, hdom, hcnt⟩ := (hColη.1 p).mp hpη
    refine (hColξ.1 p).mpr ⟨hf, fun u z ⟨w, hCode, hwp⟩ => ?_, hcnt⟩
    obtain_dep ⟨α, γ, hKu, _, hγκ, hzα⟩ := hdom u z ⟨w, hCode, hwp⟩
    obtain_dep ⟨α', _, hKu', hα'ξ⟩ := hAll w u z hwp ((prep_kpair_iff_l hZF.1 I w u z).mp hCode)
    obtain ⟨rfl, _⟩ := kpair_injective_l M hKu hKu'
    balance via []

section
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)

private set_predicate Bp_single_hyp_d / bp_single_hyp_m
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10) bound in M using I, hE :=
  ⟪Formula.satisfies_isOmega_iff(v10) ∧ cond_order_sat_l(v6, v5, v6) ∧ (∀ x11, ¬ x11 ∈ v7) ∧ v7 ∈ v6 ∧
    (∀ x11 ∈ v6, entry_sat_l(x11, v7, v5)) ∧ check_sat_l(v7, v9, v4) ∧ v1 ∈ v6 ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(v1, v6) ∧
    lcoll_nice_sub_sat_l(v7, v9, v6, v0) ∧ ns_nice_fam_name_sat_l(v7, v8, v3, v2) ∧
    (∀ x11 x12, x11 ∈ v8 → entry_sat_l(x11, x12, v3) → lcoll_nice_sub_sat_l(v7, v9, v6, x12)) ∧
    force_closed_read_l[⟨(ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2), ns_predense_fam_m_freeClosed _ _ rfl rfl⟩]
      (consₛ(v4, constₛ(1, v2)), v6, v5, v6, v7, v6) ∧
    force_closed_read_l[⟨(oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2), oc_stationary_m_freeClosed _ _ rfl rfl⟩]
      (consₛ(v4, constₛ(1, v0)), v6, v5, v6, v1, v6)⟫

private set_predicate Bp_single_conc_d / bp_single_conc_m
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10) bound in M using I, hE :=
  ⟪∃ x0 x1 x2, x1 ∈ p8 ∧ Formula.satisfies_orderedPairMem_iff(x1, x2, p3) ∧ below_sat_l(p6, p5, p6, x0, p1) ∧
    force_closed_read_l[⟨(ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3), ns_inter_stat_closed_l _ _ _ rfl rfl rfl⟩]
      (consₛ(p4, consₛ(p0, constₛ(1, x2))), p6, p5, p6, x0, p6)⟫

private set_predicate Bp_step_d / bp_step_m
    (y ξ T_arr c_κ R_η B_η e₀ η κ ω) bound in M using I, hE :=
  ⟪ξ ∈ y ∧ κ ∈ y ∧ ∃ V_ξ B_ξ B_y,
    v_sat_l(ξ, V_ξ) ∧ lcoll_sub_B_sat_l(B_η, ξ, B_ξ) ∧ lcoll_sub_B_sat_l(B_η, y, B_y) ∧
    ∀ n F_n p σ, n ∈ ω → Formula.satisfies_orderedPairMem_iff(n, F_n, T_arr) →
      p ∈ B_ξ → σ ∈ V_ξ → lcoll_nice_sub_sat_l(e₀, κ, B_ξ, σ) →
      force_closed_read_l[⟨(oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2), oc_stationary_m_freeClosed _ _ rfl rfl⟩]
        (consₛ(c_κ, constₛ(1, σ)), B_η, R_η, B_η, p, B_η) →
      ∃ q β τ, β ∈ y ∧ Formula.satisfies_orderedPairMem_iff(β, τ, F_n) ∧ q ∈ B_y ∧
        below_sat_l(B_η, R_η, B_η, q, p) ∧
        force_closed_read_l[⟨(ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3), ns_inter_stat_closed_l _ _ _ rfl rfl rfl⟩]
          (consₛ(c_κ, consₛ(σ, constₛ(1, τ))), B_η, R_η, B_η, q, B_η)⟫

private set_predicate Bp_wit_d / bp_wit_m
    (α x B_ξ T_arr c_κ R_η B_η e₀ η κ ω) bound in M using I, hE :=
  ⟪∃ n ps p σ, KPair_d(x, n, ps) ∧ KPair_d(ps, p, σ) ∧
    ((∃ F_n, Formula.satisfies_orderedPairMem_iff(n, F_n, T_arr) ∧ lcoll_nice_sub_sat_l(e₀, κ, B_ξ, σ) ∧
      force_closed_read_l[⟨(oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2), oc_stationary_m_freeClosed _ _ rfl rfl⟩]
        (consₛ(c_κ, constₛ(1, σ)), B_η, R_η, B_η, p, B_η)) →
     ∃ F_n B_α q β τ, Formula.satisfies_orderedPairMem_iff(n, F_n, T_arr) ∧ lcoll_sub_B_sat_l(B_η, α, B_α) ∧
      β ∈ α ∧ Formula.satisfies_orderedPairMem_iff(β, τ, F_n) ∧ q ∈ B_α ∧
      below_sat_l(B_η, R_η, B_η, q, p) ∧
      force_closed_read_l[⟨(ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3), ns_inter_stat_closed_l _ _ _ rfl rfl rfl⟩]
        (consₛ(c_κ, consₛ(σ, constₛ(1, τ))), B_η, R_η, B_η, q, B_η))⟫

end

private noncomputable def bs_env2 {M : Structure.{u}} (a b : M.Domain) (f : Nat → M.Domain) : Env M 2 :=
  ⟨Fin.cases a (fun _ => b), f⟩

private noncomputable def bs_env3 {M : Structure.{u}} (a b c : M.Domain) (f : Nat → M.Domain) : Env M 3 :=
  ⟨Fin.cases a (Fin.cases b (fun _ => c)), f⟩

private theoremₛ bs_forces_sp2_l (hE : Extensional M)
    {B R z a b p : M.Domain} (φ : Formula 1 2) (hφ : φ.FreeClosed) :
    Forces_d M B R z φ ⟨Surface.sp_cons a (fun _ : Fin 1 => b), fun _ => B⟩ p ↔
      Forces_d M B R z φ (bs_env2 a b (fun _ => B)) p :=
  forces_env_l hE φ hφ _ _ (Fin.cases rfl (fun _ => rfl)) p

private theoremₛ bs_forces_sp3_l (hE : Extensional M)
    {B R z a b c p : M.Domain} :
    Forces_d M B R z (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2))
        ⟨Surface.sp_cons a (Surface.sp_cons b (fun _ : Fin 1 => c)), fun _ => B⟩ p ↔
      Forces_d M B R z (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2))
        (bs_env3 a b c (fun _ => B)) p :=
  forces_env_l hE _ (ns_inter_stat_closed_l _ _ _ rfl rfl rfl) _ _
    (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) p

private theorem bp_single_force2_truth_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    {B_η R_η c_κ a p : N.Domain} {G : N.Domain → Prop}
    (ON : Cond_order_d N B_η R_η B_η) (hG : Generic_d N B_η R_η B_η G)
    (φ : Formula 1 2) (hφ : φ.FreeClosed)
    {κ_E a_val : (extension_l N (ZFC.models_zf_l hNZ) B_η R_η B_η G).Domain}
    (hcκVal : Qval_d N B_η R_η B_η G c_κ κ_E) (haVal : Qval_d N B_η R_η B_η G a a_val)
    (hpG : G p) (hForceN : Forces_d N B_η R_η B_η φ (bs_env2 c_κ a (fun _ => B_η)) p) :
    Formula.satisfies (bs_env2 κ_E a_val (fun _ => κ_E)) φ := by
  let hNZF := ZFC.models_zf_l hNZ
  let ρM := bs_env2 c_κ a (fun _ => c_κ)
  have hForce' : Forces_d N B_η R_η B_η φ ρM p :=
    (forces_env_l (B := B_η) (R := R_η) (z := B_η) hNZ.1 φ hφ _ ρM
      (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl) p).mp hForceN
  have hEnv : Env_val_d hNZF ρM (bs_env2 κ_E a_val (fun _ => κ_E)) := fun t => by
    cases t with
    | free _ => exact hcκVal
    | bound i => exact Fin.cases hcκVal (fun _ => haVal) i
  exact (forcing_truth_l ON hNZF hG φ hφ ρM _ hEnv).mp ⟨p, hpG, hForce'⟩

private theorem bp_single_reflect_step_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    (enumN : Nat → N.Domain) (hEnumN : Function.Surjective enumN)
    {ω κ η e₀ B_η R_η c_κ F_n A_n p σ}
    (_hωN : N.IsOmega ω) (ON : Cond_order_d N B_η R_η B_η)
    (_he₀N : ∀ x, ¬ N.mem x e₀) (he₀BN : N.mem e₀ B_η)
    (hTopN : ∀ q, N.mem q B_η → Entry_d N q e₀ R_η)
    (hcκN : Check_d N e₀ κ c_κ)
    (hpBN : N.mem p B_η) (hpneN : p ≠ B_η)
    (hσNiceN : Lcoll_nice_sub_d N e₀ κ B_η σ)
    (hFamN : Ns_nice_fam_name_d N e₀ η F_n A_n)
    (hFnNiceN : ∀ ξ τ, N.mem ξ η → Entry_d N ξ τ F_n → Lcoll_nice_sub_d N e₀ κ B_η τ)
    (hRowFN : Forces_d N B_η R_η B_η (ns_predense_fam_m (.bound 0) (.bound 1)) (bs_env2 c_κ A_n (fun _ => B_η)) e₀)
    (hForceN : Forces_d N B_η R_η B_η (oc_stationary_m (.bound 0) (.bound 1)) (bs_env2 c_κ σ (fun _ => B_η)) p) :
    let hNZF := ZFC.models_zf_l hNZ
    let IN := kpair_interpretation_l N hNZ.1 (KP.exists_pair (ZF.modelsKP hNZF))
    ∃ q β τ, N.mem β η ∧ N.PairMember IN β τ F_n ∧
      Below_d N B_η R_η B_η q p ∧
      Forces_d N B_η R_η B_η (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2))
        (bs_env3 c_κ σ τ (fun _ => B_η)) q := by
  let hNZF := ZFC.models_zf_l hNZ
  let IN := kpair_interpretation_l N hNZ.1 (KP.exists_pair (ZF.modelsKP hNZF))
  obtain_dep ⟨G, hG, hpG, _, _, _⟩ := countable_extension_l hNZ ON enumN hEnumN hpBN hpneN
  have he₀G : G e₀ := by balance [hG.upward, hTopN]
  obtain_dep ⟨e, hv, _, _⟩ := check_map_l ON hNZF hG he₀G
  let E := extension_l N hNZF B_η R_η B_η G
  have hσNameN := lcoll_nice_sub_name_l hNZF he₀BN hσNiceN
  have hANameN := ns_nice_fam_name_name_l hNZF he₀BN hFnNiceN hFamN
  obtain ⟨σ_val, hσVal⟩ := name_value_l (R := R_η) (z := B_η) (U := G) hσNameN
  obtain_dep ⟨A_val, hAVal⟩ := name_value_l (R := R_η) (z := B_η) (U := G) hANameN
  have hcκVal := hv _ _ hcκN
  have hStatE : Oc_stationary_d (e κ) σ_val := (oc_stationary_sat_l _ (.bound 0) (.bound 1)).mp
    (bp_single_force2_truth_l hNZ ON hG _ (oc_stationary_m_freeClosed _ _ rfl rfl) hcκVal hσVal hpG hForceN)
  have hRowE : Ns_predense_fam_d (e κ) A_val := (ns_predense_fam_sat_l _ (.bound 0) (.bound 1)).mp
    (bp_single_force2_truth_l hNZ ON hG _ (ns_predense_fam_m_freeClosed _ _ rfl rfl) hcκVal hAVal he₀G hRowFN)
  obtain_dep ⟨B_mem, Z_E, hBA, hZstat, hZσ, hZB⟩ := hRowE.2 σ_val hStatE.1 hStatE
  obtain_dep ⟨β, τ, hβη, hβτ, hτVal⟩ := (ns_nice_fam_name_val_l ON hNZF hG he₀G hFamN hAVal B_mem).mp hBA
  have hτNameN := lcoll_nice_sub_name_l hNZF he₀BN (hFnNiceN β τ hβη hβτ)
  let φInterF : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  have hInterFree : φInterF.FreeClosed := ns_inter_stat_closed_l _ _ _ rfl rfl rfl
  let ρInterM := bs_env3 c_κ σ τ (fun _ => c_κ)
  let ηInterE : Env E 3 := bs_env3 (e κ) σ_val B_mem (fun _ => e κ)
  have hEnvInter : Env_val_d hNZF ρInterM ηInterE := fun t => by
    cases t with
    | free _ => exact hcκVal
    | bound i => exact Fin.cases hcκVal (Fin.cases hσVal (fun _ => hτVal)) i
  obtain_dep ⟨r, hrG, hrForce⟩ := (forcing_truth_l ON hNZF hG φInterF hInterFree ρInterM ηInterE hEnvInter).mpr
    ((ns_inter_stat_sat_l ηInterE (.bound 0) (.bound 1) (.bound 2)).mpr ⟨Z_E, hZstat, hZσ, hZB⟩)
  obtain_dep ⟨q, hqG, hqp, hqr⟩ := hG.directed p r hpG hrG
  have hqProp := hG.proper q hqG
  have hρInterNames : ∀ t : Term 3, Name_d N B_η (t.eval ρInterM) := fun t => by
    cases t with
    | free _ => exact qval_name_l hcκVal
    | bound i => exact Fin.cases (qval_name_l hcκVal) (Fin.cases hσNameN (fun _ => hτNameN)) i
  have hqForce0 := (forces_regular_l ON hNZF φInterF ρInterM hρInterNames).1 r q (hG.proper r hrG).1
    ⟨hqProp.1, hqProp.2, hqr⟩ hrForce
  have hqForce : Forces_d N B_η R_η B_η φInterF (bs_env3 c_κ σ τ (fun _ => B_η)) q :=
    (forces_env_l (B := B_η) (R := R_η) (z := B_η) hNZ.1 φInterF hInterFree ρInterM _
      (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) q).mp hqForce0
  exact_pack ⟨q, β, τ, hβη, (prep_pm_iff_l hNZ.1 IN F_n β τ).mpr hβτ, ⟨hqProp.1, hqProp.2, hqp⟩, hqForce⟩

/-- 从 `Lcoll` 条件 `p` 与同层名称参数，通过可数模型反射在 `B_η` 中找出命中第 `n` 行某个 `τ` 的下方加强见证。 -/
theoremₛ budget_predense_single_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η e₀ B_η R_η c_κ F_n A_n p σ}
    (hω : M.IsOmega ω)
    (O_η : Cond_order_d M B_η R_η B_η)
    (he₀ : ∀ x, ¬ M.mem x e₀) (he₀B : M.mem e₀ B_η)
    (hTopη : ∀ q, M.mem q B_η → Entry_d M q e₀ R_η)
    (hcκ : Check_d M e₀ κ c_κ)
    (hpB : M.mem p B_η) (hpne : p ≠ B_η)
    (hσNice : Lcoll_nice_sub_d M e₀ κ B_η σ)
    (hFam : Ns_nice_fam_name_d M e₀ η F_n A_n)
    (hFnNice : ∀ ξ τ, M.mem ξ η → Entry_d M ξ τ F_n → Lcoll_nice_sub_d M e₀ κ B_η τ)
    (hRowForce : Forces_d M B_η R_η B_η (ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2)
      ⟨Fin.cases c_κ (fun _ => A_n), fun _ => B_η⟩ e₀)
    (hForce : Forces_d M B_η R_η B_η (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
      ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_η⟩ p) :
    ∃ q β τ, M.mem β η ∧ M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) β τ F_n ∧
      Below_d M B_η R_η B_η q p ∧
      Forces_d M B_η R_η B_η (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
        ⟨Fin.cases c_κ (Fin.cases σ (fun _ => τ)), fun _ => B_η⟩ q := by
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))
  let ρ : Env M 11 :=
    (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push κ |>.push η |>.push e₀ |>.push B_η |>.push R_η |>.push c_κ |>.push F_n |>.push A_n |>.push p |>.push σ
  have hHypM : Formula.satisfies ρ bp_single_hyp_m := by
    rw [bp_single_hyp_sat_l hZFC.1 ρ]
    refine ⟨hω, O_η, he₀, he₀B, hTopη, hcκ, hpB, hpne, hσNice, hFam, hFnNice, ?_, ?_⟩
    · exact (bs_forces_sp2_l hZFC.1 _ (ns_predense_fam_m_freeClosed _ _ rfl rfl)).mpr hRowForce
    · exact (bs_forces_sp2_l hZFC.1 _ (oc_stationary_m_freeClosed _ _ rfl rfl)).mpr hForce
  have hConcM := FirstOrderSemantics.countable_consequence_l bp_single_hyp_m bp_single_conc_m
    bp_single_hyp_m_freeClosed bp_single_conc_m_freeClosed (fun K hKZ enumK hEnumK ηK hPhiK => by
      let IK := kpair_interpretation_l K hKZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hKZ)))
      obtain_dep ⟨hωK, OK, he₀K, he₀BK, hTopK, hcκK, hpBK, hpneK, hσNiceK, hFamK, hFnNiceK, hRowFK, hForceK⟩ :=
        (bp_single_hyp_sat_l hKZ.1 ηK).mp hPhiK
      obtain_dep ⟨q, β, τ, hβη, hβτ, hqp, hqForce⟩ :=
        bp_single_reflect_step_l hKZ enumK hEnumK hωK OK he₀K he₀BK hTopK hcκK hpBK hpneK
          hσNiceK hFamK hFnNiceK
          ((bs_forces_sp2_l hKZ.1 _ (ns_predense_fam_m_freeClosed _ _ rfl rfl)).mp hRowFK)
          ((bs_forces_sp2_l hKZ.1 _ (oc_stationary_m_freeClosed _ _ rfl rfl)).mp hForceK)
      exact (bp_single_conc_sat_l IK hKZ.1 ηK).mpr
        ⟨q, β, τ, hβη, hβτ, hqp, (bs_forces_sp3_l hKZ.1).mpr hqForce⟩)
    hZFC ρ hHypM
  obtain_dep ⟨q, β, τ, hβη, hβτ, hqp, hqForce⟩ := (bp_single_conc_sat_l I hZFC.1 ρ).mp hConcM
  exact ⟨q, β, τ, hβη, hβτ, hqp, (bs_forces_sp3_l hZFC.1).mp hqForce⟩

/-- 第二类预稠密预算函数 `F₂ : η → η`：对每段 `ξ ∈ η` 与每个满足 `p ⊩ σ 静止` 的 `(n, p, σ)`，
    给出落入 `F₂(ξ)` 层以下的加强条件 `q` 与下标 `β ∈ F₂(ξ)`。 -/
theoremₛ budget_predense_step_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η V_η e₀ B_η R_η T_arr c_κ : M.Domain}
    (hω : M.IsOmega ω) (hωη : M.mem ω η)
    (_hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hStrη : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (O_η : Cond_order_d M B_η R_η B_η)
    (he₀ : ∀ x, ¬ M.mem x e₀) (he₀B : M.mem e₀ B_η)
    (hTopη : ∀ p, M.mem p B_η → Entry_d M p e₀ R_η)
    (hcκ : Check_d M e₀ κ c_κ)
    (hArr : Ns_nice_array_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      ω κ η V_η e₀ B_η R_η T_arr) :
    let hZF := ZFC.models_zf_l hZFC
    let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP hZF))
    ∃ F₂, M.IsSetFunctionFromTo I F₂ η η ∧
      ∀ ξ y, M.PairMember I ξ y F₂ → M.mem ξ y ∧ M.mem κ y ∧
        ∀ V_ξ B_ξ R_ξ n F_n p σ,
          V_d I ξ V_ξ → Lcoll_d I ω κ ξ B_ξ R_ξ →
          M.mem n ω → M.PairMember I n F_n T_arr →
          M.mem p B_ξ → M.mem σ V_ξ → Lcoll_nice_sub_d M e₀ κ B_ξ σ →
          Forces_d M B_η R_η B_η (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
            ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_η⟩ p →
          ∃ q β τ B_y R_y,
            M.mem β y ∧ M.PairMember I β τ F_n ∧
            Lcoll_d I ω κ y B_y R_y ∧ M.mem q B_y ∧
            Below_d M B_η R_η B_η q p ∧
            Forces_d M B_η R_η B_η (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
              ⟨Fin.cases c_κ (Fin.cases σ (fun _ => τ)), fun _ => B_η⟩ q := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  have hOrdη := hRegη.isCardinal.1
  have hHη := ZFC.inaccessible_hereditary_l I hZFC hω hωη hRegη hStrη hVη
  let ρStep : Env M 8 :=
    ((((((((⟨Fin.elim0, fun _ => ω⟩ : Env M 0).push ω).push κ).push η).push e₀).push B_η).push R_η).push c_κ).push T_arr
  let φStep : BinarySchema 8 := { code := closedₛ bp_step_m }
  have hStepSat ξ y : φStep.denote ρStep ξ y ↔ Bp_step_d I y ξ T_arr c_κ R_η B_η e₀ η κ ω :=
    readₛ bp_step_sat_l I hZF.1 ((ρStep.push ξ).push y)
  have hStepTotal ξ (hξη : M.mem ξ η) : ∃ y, M.mem y η ∧ φStep.denote ρStep ξ y := by
    obtain ⟨V_ξ, hVξ⟩ := ZF.v_exists_l I hZF (hOrdη.mem hξη)
    obtain_dep ⟨B_ξ, R_ξ, hColξ⟩ := lcoll_on_exists_l hZF ω κ ξ
    have hSubξ : M.MemberSubset ξ η := hOrdη.transitive.memberSubset hξη
    have hSubBξ : Lcoll_sub_B_d B_η ξ B_ξ := lcoll_sub_B_of_lcoll_l hZF hSubξ hColξ hColη
    obtain ⟨hBξV, _⟩ := (lcoll_on_inacc_v_mem_l hZFC hω hωη hRegη hStrη hκη hVη).2 ξ ξ B_ξ R_ξ hξη (fun _ h => h) hColξ
    have hVξV : M.mem V_ξ V_η := by balance [ZF.v_mem_l]
    have hωV : M.mem ω V_η := by balance [ZF.v_ordinal_mem_l]
    letₛ Cand := ⟪ω × (B_ξ × V_ξ as BV)⟫ using I
    have hBV_V : M.mem BV V_η := by balance [ZFC.h_product_l]
    have hCandV : M.mem Cand V_η := by balance [ZFC.h_product_l]
    let ρW : Env M 9 := (ρStep.push B_ξ)
    let ψWit : BinarySchema 9 := { code := closedₛ bp_wit_m }
    have hWitSat x α : ψWit.denote ρW x α ↔ Bp_wit_d I α x B_ξ T_arr c_κ R_η B_η e₀ η κ ω :=
      readₛ bp_wit_sat_l I hZF.1 ((ρW.push x).push α)
    obtain_dep ⟨G_w, hGw, hGwSpec⟩ := ZFC.uniformize_formula_l I hZFC ψWit ρW (X := Cand) (Y := η) (fun x hx => by
      obtain_dep ⟨n, _, ps, hps, hKx⟩ := (hCand x).mp hx
      obtain_dep ⟨p, hp, σ, _, hKps⟩ := (hBV ps).mp hps
      have hKx' := (prep_kpair_iff_l hZF.1 I x n ps).mp hKx
      have hKps' := (prep_kpair_iff_l hZF.1 I ps p σ).mp hKps
      by_cases hPrem : ∃ F_n, M.PairMember I n F_n T_arr ∧ Lcoll_nice_sub_d M e₀ κ B_ξ σ ∧
          Forces_d M B_η R_η B_η (oc_stationary_m (.bound 0) (.bound 1)) (bs_env2 c_κ σ (fun _ => B_η)) p
      · obtain_dep ⟨F_n, hnFn, hσNiceξ, hForceP⟩ := hPrem
        have hBBη := (lcoll_on_sub_l hKP hSubξ hColξ hColη).1
        have hpBη := hBBη p hp
        have hσNiceη : Lcoll_nice_sub_d M e₀ κ B_η σ := by balance [lcoll_on_sub_nice_l]
        obtain_dep ⟨c_κ', A_n, hcκ', hFam, hRowForce⟩ := (hArr.2.2.2.2 n F_n hnFn).2.2.2
        have hcEq : c_κ' = c_κ := by balance [check_unique_l, check_ind_l, hZF.1]
        subst c_κ'
        have hFnNice : ∀ ξ' τ', M.mem ξ' η → Entry_d M ξ' τ' F_n → Lcoll_nice_sub_d M e₀ κ B_η τ' := fun ξ' τ' _ hEnt =>
          ((hArr.2.2.2.2 n F_n hnFn).2.2.1 ξ' τ' ((prep_pm_iff_l hZF.1 I F_n ξ' τ').mpr hEnt)).1
        obtain_dep ⟨q, β, τ, hβη, hβτ, hqp, hqForce⟩ := budget_predense_single_l hZFC hω O_η he₀ he₀B hTopη
          hcκ hpBη (fun hEq => KP.mem_irrefl_d hKP B_η (hEq ▸ hpBη)) hσNiceη hFam hFnNice hRowForce hForceP
        obtain_dep ⟨γ_q, hγqη, _, hqDrop⟩ := lcoll_drop_cond_l hZFC hω hωη hκη hRegη hStrη hVη hColη hqp.1
        obtain_dep ⟨α₀, hα₀η, hβα₀, hγα₀⟩ := bs_ord_max_l hKP hOrdη hβη hγqη
        obtain_dep ⟨α, hαη, hα₀α⟩ := hRegη.isLimitOrdinal.2.2 α₀ hα₀η
        obtain_dep ⟨B_α, R_α, hColα⟩ := lcoll_on_exists_l hZF ω κ α
        have hLeα {z} (hz : M.mem z α₀ ∨ z = α₀) : M.mem z α :=
          hz.elim (fun h => (hOrdη.mem hαη).transitive α₀ hα₀α z h) (fun e => e ▸ hα₀α)
        have hqBγ : M.mem q B_α :=
          (lcoll_on_sub_l hKP ((hOrdη.mem hαη).transitive.memberSubset (hLeα hγα₀))
            (lcoll_on_exists_l hZF ω κ γ_q).choose_spec.choose_spec hColα).1
            q (hqDrop _ _ (lcoll_on_exists_l hZF ω κ γ_q).choose_spec.choose_spec)
        exact ⟨α, hαη, (hWitSat x α).mpr ⟨n, ps, p, σ, hKx', hKps',
          fun _ => ⟨F_n, B_α, q, β, τ, hnFn, lcoll_sub_B_of_lcoll_l hZF (hOrdη.transitive.memberSubset hαη) hColα hColη,
            hLeα hβα₀, hβτ, hqBγ, hqp, (bs_forces_sp3_l hZF.1).mpr hqForce⟩⟩⟩
      · refine ⟨e₀, hRegη.isCardinal.1.transitive ω hωη e₀ ?_, (hWitSat x e₀).mpr ⟨n, ps, p, σ, hKx', hKps', fun h => ?_⟩⟩
        · obtain_dep ⟨z, hz, hzω⟩ := hω.1.1
          exact (hZF.1.eq_of_same_members z e₀ fun t => iff_of_false (hz t) (he₀ t)) ▸ hzω
        · obtain_dep ⟨F_n, hnFn, hσNiceξ, hForceP⟩ := h
          exact False.elim (hPrem ⟨F_n, hnFn, hσNiceξ,
            (bs_forces_sp2_l hZF.1 _ (oc_stationary_m_freeClosed _ _ rfl rfl)).mp hForceP⟩))
    letₛ Rg := ⟪ranₛ(G_w)⟫
    obtain_dep ⟨T_c, μ_c, hTc, hμc, gTc, hgTc⟩ := (hHη Cand).mp hCandV
    letₛ F_CT := ⟪Cand ↪ T_c⟫ using I via (hTc.1 Cand hTc.2.1)
    have hCandLe : M.CardinalLessOrEqual I Cand μ_c := by balance [ZF.exists_compositionInjection]
    have hGwRg : M.IsSetFunctionFromTo I G_w Cand Rg :=
      ⟨hGw.1, hGw.2.1, fun x hx => let ⟨α, _, hxα⟩ := hGw.2.2 x hx; ⟨α, (hRg α).mpr ⟨x, hxα⟩, hxα⟩⟩
    have hRgLe : M.CardinalLessOrEqual I Rg μ_c :=
      ZF.ordinal_image_bound_l I hZF (hOrdη.mem hμc) hCandLe hGwRg fun α hα =>
        let ⟨x, hx⟩ := (hRg α).mp hα; ⟨x, hGw.input_mem_of_pairMember hx, hx⟩
    obtain_dep ⟨α₀, hα₀η, hRgBound⟩ := (ZF.small_subset_bounded_l I hZF hRegη
      (fun α hα => let ⟨_, hx⟩ := (hRg α).mp hα; hGw.output_mem_of_pairMember hx) hμc hRgLe).exists_bound
    obtain_dep ⟨y₀, hy₀η, hξy₀, hαy₀⟩ := bs_ord_max_l hKP hOrdη hξη hα₀η
    obtain_dep ⟨y₁, hy₁η, hy₀y₁, hκy₁⟩ := bs_ord_max_l hKP hOrdη hy₀η hκη
    obtain_dep ⟨y, hyη, hy₁y⟩ := hRegη.isLimitOrdinal.2.2 y₁ hy₁η
    have hMemY {a b : M.Domain} (hby : M.mem b y) (hab : M.mem a b ∨ a = b) : M.mem a y :=
      hab.elim (fun h => (hOrdη.mem hyη).transitive b hby a h) (fun e => e ▸ hby)
    have hy₀y := hMemY hy₁y hy₀y₁
    have hξy := hMemY hy₀y hξy₀
    have hα₀y := hMemY hy₀y hαy₀
    obtain_dep ⟨B_y, R_y, hCol_y⟩ := lcoll_on_exists_l hZF ω κ y
    have hSubBy : Lcoll_sub_B_d B_η y B_y := lcoll_sub_B_of_lcoll_l hZF (hOrdη.transitive.memberSubset hyη) hCol_y hColη
    refine ⟨y, hyη, (hStepSat ξ y).mpr ⟨hξy, hMemY hy₁y hκy₁, V_ξ, B_ξ, B_y, hVξ, hSubBξ, hSubBy, ?_⟩⟩
    intro n F_n p σ hnω hnFn hpBξ hσVξ hσNice hForceP
    obtain_dep ⟨ps, hKps⟩ := I.total p σ
    obtain_dep ⟨x, hKx⟩ := I.total n ps
    have hxCand : M.mem x Cand := (hCand x).mpr ⟨n, hnω, ps, (hBV ps).mpr ⟨p, hpBξ, σ, hσVξ, hKps⟩, hKx⟩
    obtain_dep ⟨α, hαη, hxα⟩ := hGw.2.2 x hxCand
    obtain_dep ⟨n', ps', p', σ', hKx'', hKps'', hImpl⟩ := (hWitSat x α).mp (hGwSpec x α hxα)
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M ((prep_kpair_iff_l hZF.1 I x n ps).mp hKx) hKx''
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M ((prep_kpair_iff_l hZF.1 I ps p σ).mp hKps) hKps''
    obtain_dep ⟨F_n', B_α, q, β, τ, hnFn', hSubBα, hβα, hβτ, hqBα, hqp, hqForce⟩ :=
      hImpl ⟨F_n, hnFn, hσNice, (bs_forces_sp2_l hZF.1 _ (oc_stationary_m_freeClosed _ _ rfl rfl)).mpr hForceP⟩
    obtain rfl : F_n' = F_n := hArr.1.2 n F_n' F_n hnFn' hnFn
    have hαSubY : M.MemberSubset α y :=
      (hOrdη.mem hyη).transitive.memberSubset (hMemY hα₀y (hRgBound α ((hRg α).mpr ⟨x, hxα⟩)).symm)
    have hqBy : M.mem q B_y := (hSubBy q).mpr (by
      obtain ⟨hqη, hCoords⟩ := (hSubBα q).mp hqBα
      exact ⟨hqη, fun w u z hwp hKw => let ⟨a, c, hKu, haα⟩ := hCoords w u z hwp hKw; ⟨a, c, hKu, hαSubY a haα⟩⟩)
    exact_pack ⟨q, β, τ, hαSubY β hβα, hβτ, hqBy, hqp, hqForce⟩
  obtain_dep ⟨F₂, hF₂Fn, hF₂Spec⟩ := ZFC.uniformize_formula_l I hZFC φStep ρStep (X := η) (Y := η) hStepTotal
  refine ⟨F₂, hF₂Fn, fun ξ y hξy => ?_⟩
  obtain_dep ⟨hξyMem, hκyMem, V_ξ', B_ξ', B_y, hVξ', hSubBξ', hSubBy, hAll⟩ := (hStepSat ξ y).mp (hF₂Spec ξ y hξy)
  refine ⟨hξyMem, hκyMem, fun V_ξ B_ξ R_ξ n F_n p σ hVξ hColξ hnω hnFn hpB hσV hσNice hForceP => ?_⟩
  have hξη := hF₂Fn.input_mem_of_pairMember hξy
  have hyη := hF₂Fn.output_mem_of_pairMember hξy
  obtain rfl : V_ξ' = V_ξ := ZF.v_unique_l I hZF hVξ' hVξ
  have hSubBξ := lcoll_sub_B_of_lcoll_l hZF (hOrdη.transitive.memberSubset hξη) hColξ hColη
  have hEqB : B_ξ' = B_ξ := hZF.1.eq_of_same_members B_ξ' B_ξ fun q => (hSubBξ' q).trans (hSubBξ q).symm
  subst B_ξ'
  obtain_dep ⟨B_y', R_y', hColy'⟩ := lcoll_on_exists_l hZF ω κ y
  have hSubBy' := lcoll_sub_B_of_lcoll_l hZF (hOrdη.transitive.memberSubset hyη) hColy' hColη
  have hEqBy : B_y = B_y' := hZF.1.eq_of_same_members B_y B_y' fun q => (hSubBy q).trans (hSubBy' q).symm
  subst B_y'
  obtain_dep ⟨q, β, τ, hβy, hβτ, hqBy, hqp, hqForce⟩ :=
    hAll n F_n p σ hnω hnFn hpB hσV hσNice ((bs_forces_sp2_l hZF.1 _ (oc_stationary_m_freeClosed _ _ rfl rfl)).mpr hForceP)
  exact ⟨q, β, τ, B_y, R_y', hβy, hβτ, hColy', hqBy, hqp, (bs_forces_sp3_l hZFC.1).mp hqForce⟩

end PredenseBudget
