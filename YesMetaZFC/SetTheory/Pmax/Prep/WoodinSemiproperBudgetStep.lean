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

private theorem bs_fs_w1 {k} {t : Term k} (ht : t.freeSupport = []) : t.weaken.freeSupport = [] := by
  simp only [Definitional.Term.freeSupport_weaken, ht]

private theorem bs_eq_closed {k} {s t : Term k} (hs : s.freeSupport = []) (ht : t.freeSupport = []) :
    (Formula.extensionalEq s t).FreeClosed := fun i => by
  cases i using Fin.cases with
  | zero => exact hs
  | succ j => cases j using Fin.cases with | zero => exact ht | succ k => exact k.elim0

private theorem bs_subset_closed {k} {s t : Term k} (hs : s.freeSupport = []) (ht : t.freeSupport = []) :
    (Formula.subset s t).FreeClosed := fun i => by
  cases i using Fin.cases with
  | zero => exact hs
  | succ j => cases j using Fin.cases with | zero => exact ht | succ k => exact k.elim0

private theorem bs_eval_bound8_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 8)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 8) = Definitional.Term.eval ρ (.bound 7) := rfl
private theorem bs_eval_bound9_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 9)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 9) = Definitional.Term.eval ρ (.bound 8) := rfl
private theorem bs_eval_bound10_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 10)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 10) = Definitional.Term.eval ρ (.bound 9) := rfl
private theorem bs_eval_bound11_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 11)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 11) = Definitional.Term.eval ρ (.bound 10) := rfl
private theorem bs_eval_bound12_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 12)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 12) = Definitional.Term.eval ρ (.bound 11) := rfl
private theorem bs_eval_bound13_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 13)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 13) = Definitional.Term.eval ρ (.bound 12) := rfl
private theorem bs_eval_bound14_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 14)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 14) = Definitional.Term.eval ρ (.bound 13) := rfl
private theorem bs_eval_bound15_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 15)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 15) = Definitional.Term.eval ρ (.bound 14) := rfl
private theorem bs_eval_bound16_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 16)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 16) = Definitional.Term.eval ρ (.bound 15) := rfl

section BadHullSyntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 坏壳谓词：`Z ⊆ H` 且 `|Z| ≤ ω`，对 `H` 的任意内部成员模型编码 `(cH, RH)` 都不存在保 `κ`-迹且捕获 `A` 的可数初等扩壳 `Y₀`。 -/
set_predicate Sp_bad_hull_d / sp_bad_hull_m (ω κ H A Z) in M using I :=
  ⟪Z ⊆ H ∧ Formula.satisfies_cardinalLessOrEqual_iff(Z, ω) ∧ ∀ cH RH, Smem_d(cH, H, RH) → ¬ (∃ Y₀, Sp_hull_ext_d(ω, κ, cH, H, RH, A, Z, Y₀))⟫

@[simp] theorem sp_bad_hull_closed_l {d} (ω κ H A Z : Term d)
    (hω : ω.freeSupport = []) (hκ : κ.freeSupport = []) (hH : H.freeSupport = [])
    (hA : A.freeSupport = []) (hZ : Z.freeSupport = []) :
    (sp_bad_hull_m (𝒞 := 𝒞) ω κ H A Z).FreeClosed :=
  sp_bad_hull_m_freeClosed (𝒞 := 𝒞) ω κ H A Z hω hκ hH hA hZ

/-- 若 `A ⊆ 𝒫(κ)` 在核心 `W = V_{κ+ω}` 上非半适当，则对任意包含 `W` 的正则 `H(χ)` 与其上 club `C_H`，
    `C_H` 中存在对 `H(χ)` 的任意内部模型编码 `(cH, RH)` 都无法保 `κ`-迹扩壳捕获 `A` 的坏壳 `Z`。 -/
theorem sp_bad_hchi_forall_stationary_l {M : Structure.{u}} (hZFC : M.Models ZFC)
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
theorem h_ordinal_lt_of_mem_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {χ H α : M.Domain}
    (hχ : M.IsCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ)
    (hH : H_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ H)
    (hα : M.IsOrdinal α) (hαH : M.mem α H) : M.mem α χ := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  obtain_dep ⟨T, μ, hT, hμ, gT, hgT⟩ := (hH α).mp hαH
  rcases Structure.IsOrdinal.trichotomy hZF.1 hα hχ.1
      (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP α χ) with hEq | hαχ | hχα
  · have hαχ' : α = χ := hZF.1.eq_of_same_members α χ hEq
    subst α
    obtain_dep ⟨F, hF⟩ := ZF.exists_inclusionInjection hZF I (hT.1 χ hT.2.1)
    exact False.elim (ZF.cardinal_not_le_member_l I hZF hχ hμ
      (ZF.exists_compositionInjection hZF I hF hgT))
  · exact hαχ
  · obtain_dep ⟨F, hF⟩ := ZF.exists_inclusionInjection hZF I (fun x hx =>
      hT.1 α hT.2.1 x (hα.transitive χ hχα x hx))
    exact False.elim (ZF.cardinal_not_le_member_l I hZF hχ hμ
      (ZF.exists_compositionInjection hZF I hF hgT))

/-- Kuratowski 配对成员均属于任一含其对元素的传递集。 -/
private theorem kpair_coords_in_transitive_l {M : Structure.{u}} {T p a b : M.Domain}
    (hT : M.TransitiveSet T) (hpT : M.mem p T) (hKp : KPair_d M p a b) :
    M.mem a T ∧ M.mem b T := by
  obtain_dep ⟨s, t, hs, ht, hp⟩ := hKp
  have hsT : M.mem s T := hT p hpT s ((hp s).mpr (Or.inl rfl))
  have htT : M.mem t T := hT p hpT t ((hp t).mpr (Or.inr rfl))
  exact ⟨hT s hsT a ((hs a).mpr rfl), hT t htT b ((ht b).mpr (Or.inr rfl))⟩

/-- `I.Codes p a b` 与 `KPair_d M p a b` 等价。 -/
private theorem bs_kpair_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (p a b : M.Domain) :
    I.Codes p a b ↔ KPair_d M p a b := by
  let σ : Env M 3 := ((⟨fun _ => p, fun _ => p⟩ : Env M 1).push a).push b
  exact (I.satisfies_code_iff σ (.bound 2) (.bound 1) .newest).symm.trans
    (kpair_sat_l M hE σ (.bound 2) (.bound 1) .newest)

/-- 序数集合内的两元最大元（按 `M.mem` 比较）。 -/
private theorem bs_ord_max_l {M : Structure.{u}} (hE : Extensional M) {δ : M.Domain}
    (hOrd : M.IsOrdinal δ) {a b : M.Domain} (ha : M.mem a δ) (hb : M.mem b δ) :
    ∃ c, M.mem c δ ∧ (M.mem a c ∨ a = c) ∧ (M.mem b c ∨ b = c) := by
  rcases hOrd.wellOrder.linear.compare a ha b hb with hEq | hab | hba
  · exact ⟨b, hb, Or.inr (hE.eq_of_same_members a b hEq), Or.inr rfl⟩
  · exact ⟨b, hb, Or.inl hab, Or.inr rfl⟩
  · exact ⟨a, ha, Or.inr rfl, Or.inl hba⟩

/-- 在不可达基数 `δ > ω` 处，任意落入 `V_δ` 的条件 `p ∈ B_δ` 与 nice 名称 `σ ∈ V_δ` 均落入某个真初段 `ξ ∈ δ`。 -/
theorem lcoll_nice_sub_drop_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ δ V_δ B_δ R_δ e₀ σ p : M.Domain}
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
  obtain_dep ⟨ξ₀, hξ₀δ, h1₀, hP₀⟩ := bs_ord_max_l hZF.1 hOrdδ hξ₁δ hξₚδ
  obtain_dep ⟨ξ₀', hξ₀'δ, hξ₀ξ₀'⟩ := hRegδ.isLimitOrdinal.2.2 ξ₀ hξ₀δ
  obtain ⟨V₀, hV₀⟩ := ZF.v_exists_l I hZF (hOrdδ.mem hξ₀δ)
  obtain ⟨V₀', hV₀'⟩ := ZF.v_exists_l I hZF (hOrdδ.mem hξ₀'δ)
  obtain_dep ⟨P_pair, hP_pair⟩ := KP.exists_pair hKP p σ
  have hpV₀ : M.mem p V₀ := hP₀.elim
    (fun h => ZF.v_mono_l I hZF hVₚ hV₀ ((hOrdδ.mem hξ₀δ).transitive.memberSubset h) p hpVₚ)
    (fun e => (ZF.v_unique_l I hZF hVₚ (e ▸ hV₀)) ▸ hpVₚ)
  have hσV₀ : M.mem σ V₀ := h1₀.elim
    (fun h => ZF.v_mono_l I hZF hV₁ hV₀ ((hOrdδ.mem hξ₀δ).transitive.memberSubset h) σ hσV₁)
    (fun e => (ZF.v_unique_l I hZF hV₁ (e ▸ hV₀)) ▸ hσV₁)
  have hPairV : M.mem P_pair V_δ := ZF.v_mono_l I hZF hV₀' hVδ (hOrdδ.transitive.memberSubset hξ₀'δ) P_pair
    ((ZF.v_unfold_l I hZF hV₀' P_pair).mpr ⟨ξ₀, V₀, hξ₀ξ₀', hV₀, fun z hz =>
      ((hP_pair z).mp hz).elim (fun e => e ▸ hpV₀) (fun e => e ▸ hσV₀)⟩)
  obtain_dep ⟨T, μ, hT, hμ, gT, hgT⟩ := (hHδ P_pair).mp hPairV
  have hpT : M.mem p T := hT.1 P_pair hT.2.1 p ((hP_pair p).mpr (Or.inl rfl))
  have hσT : M.mem σ T := hT.1 P_pair hT.2.1 σ ((hP_pair σ).mpr (Or.inr rfl))
  let ρT : Env M 1 := ⟨fun _ => T, fun _ => T⟩
  let φT : UnarySchema 1 := { code := closedₛ[⟨rfl, rfl⟩] .mem .newest (.bound 1) }
  obtain_dep ⟨A_ord, hA⟩ := ZF.separation_exists_d hZF φT ρT δ
  have hAspec α : M.mem α A_ord ↔ M.mem α δ ∧ M.mem α T := hA α
  obtain_dep ⟨F_AT, hF_AT⟩ := ZF.exists_inclusionInjection hZF I (fun α hα => ((hAspec α).mp hα).2)
  obtain_dep ⟨ξ₂, hξ₂δ, hξ₂Bound⟩ := (ZF.small_subset_bounded_l I hZF hRegδ
    (fun α hα => ((hAspec α).mp hα).1) hμ
    (ZF.exists_compositionInjection hZF I hF_AT hgT)).exists_bound
  obtain_dep ⟨ξ_a, hξ_aδ, h1a, h2a⟩ := bs_ord_max_l hZF.1 hOrdδ hξ₁δ hξ₂δ
  obtain_dep ⟨ξ_b, hξ_bδ, hκb, h_ab⟩ := bs_ord_max_l hZF.1 hOrdδ hκη hξ_aδ
  obtain_dep ⟨ξ, hξδ, hbξ⟩ := hRegδ.isLimitOrdinal.2.2 ξ_b hξ_bδ
  have hMemOfLe {a b : M.Domain} (hbt : M.mem b ξ) (hab : M.mem a b ∨ a = b) : M.mem a ξ :=
    hab.elim (fun h => (hOrdδ.mem hξδ).transitive b hbt a h) (fun e => e ▸ hbt)
  have h_aξ : M.mem ξ_a ξ := hMemOfLe hbξ h_ab
  have hξ₁ξ : M.mem ξ₁ ξ := hMemOfLe h_aξ h1a
  have hξ₂ξ : M.mem ξ₂ ξ := hMemOfLe h_aξ h2a
  have hκξ : M.mem κ ξ := hMemOfLe hbξ hκb
  refine ⟨ξ, hξδ, hκξ, fun V_ξ B_ξ R_ξ hVξ hColξ => ?_⟩
  have hCondDrop (q : M.Domain) (hqδ : M.mem q B_δ) (hqT : M.mem q T) : M.mem q B_ξ := by
    obtain_dep ⟨hf, hdom, hcnt⟩ := (hColδ.1 q).mp hqδ
    refine (hColξ.1 q).mpr ⟨hf, fun u y ⟨r, hCode, hrq⟩ => ?_, hcnt⟩
    obtain_dep ⟨α, γ, hKu, hαδ, hγκ, hyα⟩ := hdom u y ⟨r, hCode, hrq⟩
    have hrT : M.mem r T := hT.1 q hqT r hrq
    have huT : M.mem u T := (kpair_coords_in_transitive_l hT.1 hrT
      ((bs_kpair_iff_l hZF.1 I r u y).mp hCode)).1
    have hαT : M.mem α T := (kpair_coords_in_transitive_l hT.1 huT hKu).1
    have hαξ : M.mem α ξ := hMemOfLe hξ₂ξ ((hξ₂Bound α ((hAspec α).mpr ⟨hαδ, hαT⟩)).symm)
    exact_pack ⟨α, γ, hKu, hαξ, hγκ, hyα⟩
  refine ⟨hCondDrop p hpB hpT,
    ZF.v_mono_l I hZF hV₁ hVξ ((hOrdδ.mem hξδ).transitive.memberSubset hξ₁ξ) σ hσV₁,
    fun w hw => ?_⟩
  obtain_dep ⟨α, s, q, hα, hs, hqBδ, _, hKw⟩ := hσNice w hw
  have hwT : M.mem w T := hT.1 σ hσT w hw
  have hqT : M.mem q T := (kpair_coords_in_transitive_l hT.1 hwT hKw).2
  have hqBξ : M.mem q B_ξ := hCondDrop q hqBδ hqT
  exact_pack ⟨α, s, q, hα, hs, hqBξ, fun hEq => KP.mem_irrefl_d hKP B_ξ (hEq ▸ hqBξ), hKw⟩

/-- 不可达基数 `η > ω` 下，单个条件 `p ∈ B_η` 必落入某个真初段 `γ ∈ η`。 -/
theorem lcoll_drop_cond_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η V_η B_η R_η p : M.Domain}
    (hω : M.IsOmega ω) (hωη : M.mem ω η) (hκη : M.mem κ η)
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
  have he₀η : M.mem e₀ η := hRegη.isCardinal.1.transitive ω hωη e₀ he₀ω
  have he₀V : M.mem e₀ V_η := ZF.v_ordinal_mem_l I hZF hVη he₀η
  obtain_dep ⟨γ, hγη, hκγ, hDrop⟩ := lcoll_nice_sub_drop_l hZFC hω hωη hRegη hStrη hVη hColη (e₀ := e₀) hκη
    he₀V (fun x hw => (he₀ x hw).elim) hpB
  refine ⟨γ, hγη, hκγ, fun B_γ R_γ hColγ => ?_⟩
  obtain ⟨V_γ, hVγ⟩ := ZF.v_exists_l I hZF (hRegη.isCardinal.1.mem hγη)
  exact (hDrop V_γ B_γ R_γ hVγ hColγ).1

end HereditaryDropHelpers

section PredenseBudget

/-- 平稳交存在性公式：`∃ Z, Oc_stationary_d c_κ Z ∧ Z ⊆ σ ∧ Z ⊆ τ`。 -/
set_predicate ns_inter_stat_native_d / ns_inter_stat_m (c_κ σ τ) in M satisfies ns_inter_stat_native_sat_l :=
  ⟪∃ x3, Oc_stationary_d(c_κ, x3) ∧ x3 ⊆ σ ∧ x3 ⊆ τ⟫

@[simp] theorem ns_inter_stat_closed_l {d} (c_κ σ τ : Term d)
    (hc : c_κ.freeSupport = []) (hσ : σ.freeSupport = []) (hτ : τ.freeSupport = []) :
    (ns_inter_stat_m c_κ σ τ).FreeClosed := by
  dsimp only [ns_inter_stat_m]
  exact ⟨oc_stationary_m_freeClosed _ _ (bs_fs_w1 hc) rfl,
    ⟨bs_subset_closed rfl (bs_fs_w1 hσ), bs_subset_closed rfl (bs_fs_w1 hτ)⟩⟩

theorem ns_inter_stat_sat_l {M : Structure.{u}} {d} (ρ : Env M d) (c_κ σ τ : Term d) :
    Formula.satisfies ρ (ns_inter_stat_m c_κ σ τ) ↔
      ∃ Z, Oc_stationary_d (c_κ.eval ρ) Z ∧
        M.MemberSubset Z (σ.eval ρ) ∧ M.MemberSubset Z (τ.eval ρ) := by
  simp only [ns_inter_stat_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    oc_stationary_sat_l, Formula.satisfies_subset_iff,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

/-- 由正则真值推出否定存在加强见证。 -/
private theorem forces_neg_witness_l {M : Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z)
    (hZFC : M.Models ZFC) {n : Nat} (φ : Formula 1 n) (ρ : Env M n)
    (hρ : ∀ t : Term n, Name_d M B (t.eval ρ))
    {p : M.Domain} (hpB : M.mem p B) (hpz : p ≠ z)
    (hNo : ¬ Forces_d M B R z φ ρ p) :
    ∃ r, Below_d M B R z r p ∧ Forces_d M B R z (.neg φ) ρ r := by
  classical
  have hReg := forces_regular_l O (ZFC.models_zf_l hZFC) φ ρ hρ
  apply Classical.byContradiction
  intro hNot
  apply hNo
  refine hReg.2 p hpB hpz fun q hqp => Classical.byContradiction fun hNoR => hNot ⟨q, hqp, ?_⟩
  rw [forces_neg_l hZFC.1]
  exact fun r hrq hr => hNoR ⟨r, hrq, hr⟩

section
variable {K : Structure.{u}} (hKZ : K.Models ZFC)

private set_predicate bp_single_p1_native_d / bp_single_p1_m (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10) bound in K using hKZ, hKZ.1 satisfies bp_single_p1_native_sat_l :=
  ⟪Formula.satisfies_isOmega_iff(v10) ∧ cond_order_sat_l(v6, v5, v6) ∧ (∀ x11, ¬ x11 ∈ v7) ∧ v7 ∈ v6⟫

end

private theorem bp_single_p1_sat_l {K : Structure.{u}} (hKZ : K.Models ZFC) (ηK : Env K 11) :
    Formula.satisfies ηK bp_single_p1_m ↔
      K.IsOmega (ηK.bound 10) ∧
      Cond_order_d K (ηK.bound 6) (ηK.bound 5) (ηK.bound 6) ∧
      (∀ x, ¬ K.mem x (ηK.bound 7)) ∧
      K.mem (ηK.bound 7) (ηK.bound 6) := by
  rw [bp_single_p1_m, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_conj_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · simp only [Formula.satisfies_isOmega_iff]
    rfl
  · rw [cond_order_sat_l hKZ.1]
    rfl
  · simp only [Formula.satisfies_forall_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_mem_iff, Definitional.Term.eval_newest]
    rfl
  · rw [Formula.satisfies_mem_iff]
    rfl

section
variable {K : Structure.{u}} (hKZ : K.Models ZFC)

private set_predicate bp_single_p2_native_d / bp_single_p2_m (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10) bound in K using hKZ, hKZ.1 satisfies bp_single_p2_native_sat_l :=
  ⟪(∀ x11 ∈ v6, entry_sat_l(x11, v7, v5)) ∧ check_sat_l(v7, v9, v4) ∧ v1 ∈ v6 ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(v1, v6)⟫

end

private theorem bp_single_p2_sat_l {K : Structure.{u}} (hKZ : K.Models ZFC) (ηK : Env K 11) :
    Formula.satisfies ηK bp_single_p2_m ↔
      (∀ q, K.mem q (ηK.bound 6) → Entry_d K q (ηK.bound 7) (ηK.bound 5)) ∧
      Check_d K (ηK.bound 7) (ηK.bound 9) (ηK.bound 4) ∧
      K.mem (ηK.bound 1) (ηK.bound 6) ∧
      ηK.bound 1 ≠ ηK.bound 6 := by
  rw [bp_single_p2_m, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_conj_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · simp only [Formula.satisfies_forallMem_iff, entry_sat_l K hKZ.1,
      Definitional.Term.eval_newest]
    rfl
  · rw [check_sat_l K hKZ.1]
    rfl
  · rw [Formula.satisfies_mem_iff]
    rfl
  · rw [Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hKZ.1]
    rfl

section
variable {K : Structure.{u}} (hKZ : K.Models ZFC)

private set_predicate bp_single_names_native_d / bp_single_names_m (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10) bound in K using hKZ, hKZ.1 satisfies bp_single_names_native_sat_l :=
  ⟪Lcoll_nice_sub_d(v7, v9, v6, v0) ∧ ns_nice_fam_name_sat_l(v7, v8, v3, v2) ∧ ∀ x11 x12, x11 ∈ v8 →
    entry_sat_l(x11, x12, v3) → Lcoll_nice_sub_d(v7, v9, v6, x12)⟫

end

private theorem bp_single_names_sat_l {K : Structure.{u}} (hKZ : K.Models ZFC) (ηK : Env K 11) :
    Formula.satisfies ηK bp_single_names_m ↔
      Lcoll_nice_sub_d K (ηK.bound 7) (ηK.bound 9) (ηK.bound 6) (ηK.bound 0) ∧
      Ns_nice_fam_name_d K (ηK.bound 7) (ηK.bound 8) (ηK.bound 3) (ηK.bound 2) ∧
      (∀ ξ τ, K.mem ξ (ηK.bound 8) → Entry_d K ξ τ (ηK.bound 3) →
        Lcoll_nice_sub_d K (ηK.bound 7) (ηK.bound 9) (ηK.bound 6) τ) := by
  rw [bp_single_names_m, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [lcoll_nice_sub_sat_l hKZ.1]
    rfl
  · rw [ns_nice_fam_name_sat_l hKZ.1]
    rfl
  · rw [Formula.satisfies_forall_iff]
    refine forall_congr' fun ξ => ?_
    rw [Formula.satisfies_forall_iff]
    refine forall_congr' fun τ => ?_
    simp only [Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, entry_sat_l K hKZ.1,
      lcoll_nice_sub_sat_l hKZ.1, Definitional.Term.eval_newest]
    rfl

section
variable {M : Structure.{u}}

private set_predicate bp_single_force_native_d / bp_single_force_m (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10) bound in M satisfies bp_single_force_shape_l :=
  ⟪force_closed_read_l[⟨(ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2), ns_predense_fam_m_freeClosed _ _ rfl rfl⟩] (consₛ(p4, constₛ(1, p2)),
    p6, p5, p6, p7, p4) ∧ force_closed_read_l[⟨(oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2), oc_stationary_m_freeClosed _ _ rfl rfl⟩]
    (consₛ(p4, constₛ(1, p0)), p6, p5, p6, p1, p4)⟫

end

private theorem bp_single_force_sat_l {K : Structure.{u}} (hKZ : K.Models ZFC) (ηK : Env K 11) :
    Formula.satisfies ηK bp_single_force_m ↔
      Forces_d K (ηK.bound 6) (ηK.bound 5) (ηK.bound 6) (ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2)
        ⟨Fin.cases (ηK.bound 4) (fun _ => ηK.bound 2), fun _ => ηK.bound 6⟩ (ηK.bound 7) ∧
      Forces_d K (ηK.bound 6) (ηK.bound 5) (ηK.bound 6) (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
        ⟨Fin.cases (ηK.bound 4) (fun _ => ηK.bound 0), fun _ => ηK.bound 6⟩ (ηK.bound 1) := by
  rw [bp_single_force_m, Formula.satisfies_conj_iff, force_at_sat_l, force_at_sat_l]
  refine and_congr ?_ ?_
  · exact forces_env_l hKZ.1 (ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2)
      (ns_predense_fam_m_freeClosed _ _ rfl rfl) _ _ (Fin.cases rfl (fun _ => rfl)) _
  · exact forces_env_l hKZ.1 (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
      (oc_stationary_m_freeClosed _ _ rfl rfl) _ _ (Fin.cases rfl (fun _ => rfl)) _

section
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

private set_predicate bp_single_conc_native_d / bp_single_conc_m (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10) bound in M using I satisfies bp_single_conc_shape_l :=
  ⟪∃ x0 x1 x2, x1 ∈ p8 ∧ Formula.satisfies_orderedPairMem_iff(x1, x2, p3) ∧ below_sat_l(p6, p5, p6, x0, p1) ∧
    force_closed_read_l[⟨(ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3), ns_inter_stat_m_freeClosed _ _ _ rfl rfl rfl⟩] (consₛ(p4,
    consₛ(p0, constₛ(1, x2))), p6, p5, p6, x0, p4)⟫

end

private theorem bp_single_conc_sat_l {K : Structure.{u}} (hKZ : K.Models ZFC) (ηK : Env K 11) :
    Formula.satisfies ηK bp_single_conc_m ↔
      let IK := kpair_interpretation_l K hKZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hKZ)))
      ∃ q β τ, K.mem β (ηK.bound 8) ∧ K.PairMember IK β τ (ηK.bound 3) ∧
        Below_d K (ηK.bound 6) (ηK.bound 5) (ηK.bound 6) q (ηK.bound 1) ∧
        Forces_d K (ηK.bound 6) (ηK.bound 5) (ηK.bound 6) (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
          ⟨Fin.cases (ηK.bound 4) (Fin.cases (ηK.bound 0) (fun _ => τ)), fun _ => ηK.bound 6⟩ q := by
  let IK := kpair_interpretation_l K hKZ.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hKZ)))
  rw [bp_single_conc_m]
  dsimp only []
  simp only [Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_orderedPairMem_iff IK, below_sat_l K hKZ.1, force_at_sat_l,
    Definitional.Term.eval_newest]
  refine exists_congr fun q => exists_congr fun β => exists_congr fun τ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  refine forces_env_l hKZ.1 (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
    (ns_inter_stat_closed_l _ _ _ rfl rfl rfl) _ _ ?_ q
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases with | zero => rfl | succ k => rfl

private noncomputable def bs_env2 {M : Structure.{u}} (a b : M.Domain) (f : Nat → M.Domain) : Env M 2 :=
  ⟨fun i => match i.1 with | 0 => a | _ => b, f⟩

private noncomputable def bs_env3 {M : Structure.{u}} (a b c : M.Domain) (f : Nat → M.Domain) : Env M 3 :=
  ⟨fun i => match i.1 with | 0 => a | 1 => b | _ => c, f⟩

private theorem bp_single_stat_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    {B_η R_η c_κ σ p : N.Domain} {G : N.Domain → Prop}
    (ON : Cond_order_d N B_η R_η B_η) (hG : Generic_d N B_η R_η B_η G)
    {κ_E σ_val : (extension_l N (ZFC.models_zf_l hNZ) B_η R_η B_η G).Domain}
    (hcκVal : Qval_d N B_η R_η B_η G c_κ κ_E) (hσVal : Qval_d N B_η R_η B_η G σ σ_val)
    (hpG : G p)
    (hForceN : Forces_d N B_η R_η B_η (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
      ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_η⟩ p) :
    Oc_stationary_d κ_E σ_val := by
  let hNZF := ZFC.models_zf_l hNZ
  let E := extension_l N hNZF B_η R_η B_η G
  let φStatF : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
  have hStatFree : φStatF.FreeClosed := oc_stationary_m_freeClosed _ _ rfl rfl
  let ρStatM : Env N 2 := bs_env2 c_κ σ (fun _ => c_κ)
  let ηStatE : Env E 2 := bs_env2 κ_E σ_val (fun _ => κ_E)
  have hForceN' : Forces_d N B_η R_η B_η φStatF ρStatM p :=
    (forces_env_l (B := B_η) (R := R_η) (z := B_η) hNZ.1 φStatF hStatFree
      ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_η⟩ ρStatM
      (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl) p).mp hForceN
  have hEnvStat : Env_val_d hNZF ρStatM ηStatE := by
    intro t
    cases t with
    | free _ => exact hcκVal
    | bound i => match i with | ⟨0, _⟩ => exact hcκVal | ⟨1, _⟩ => exact hσVal
  exact (oc_stationary_sat_l ηStatE (.bound 0) (.bound 1)).mp
    ((forcing_truth_l ON hNZF hG φStatF hStatFree ρStatM ηStatE hEnvStat).mp ⟨p, hpG, hForceN'⟩)

private theorem bp_single_row_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    {B_η R_η e₀ c_κ A_n : N.Domain} {G : N.Domain → Prop}
    (ON : Cond_order_d N B_η R_η B_η) (hG : Generic_d N B_η R_η B_η G)
    {κ_E A_val : (extension_l N (ZFC.models_zf_l hNZ) B_η R_η B_η G).Domain}
    (hcκVal : Qval_d N B_η R_η B_η G c_κ κ_E) (hAVal : Qval_d N B_η R_η B_η G A_n A_val)
    (he₀G : G e₀)
    (hRowFN : Forces_d N B_η R_η B_η (ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2)
      ⟨Fin.cases c_κ (fun _ => A_n), fun _ => B_η⟩ e₀) :
    Ns_predense_fam_d κ_E A_val := by
  let hNZF := ZFC.models_zf_l hNZ
  let E := extension_l N hNZF B_η R_η B_η G
  let φRowF : Formula 1 2 := ns_predense_fam_m (.bound 0) (.bound 1)
  have hRowFree : φRowF.FreeClosed := ns_predense_fam_m_freeClosed _ _ rfl rfl
  let ρRowM : Env N 2 := bs_env2 c_κ A_n (fun _ => c_κ)
  let ηRowE : Env E 2 := bs_env2 κ_E A_val (fun _ => κ_E)
  have hRowN'' : Forces_d N B_η R_η B_η φRowF ρRowM e₀ :=
    (forces_env_l (B := B_η) (R := R_η) (z := B_η) hNZ.1 φRowF hRowFree
      ⟨Fin.cases c_κ (fun _ => A_n), fun _ => B_η⟩ ρRowM
      (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl) e₀).mp hRowFN
  have hEnvRow : Env_val_d hNZF ρRowM ηRowE := by
    intro t
    cases t with
    | free _ => exact hcκVal
    | bound i => match i with | ⟨0, _⟩ => exact hcκVal | ⟨1, _⟩ => exact hAVal
  exact (ns_predense_fam_sat_l ηRowE (.bound 0) (.bound 1)).mp
    ((forcing_truth_l ON hNZF hG φRowF hRowFree ρRowM ηRowE hEnvRow).mp ⟨e₀, he₀G, hRowN''⟩)

private theorem bp_single_inter_truth_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    {B_η R_η c_κ σ τ : N.Domain} {G : N.Domain → Prop}
    (ON : Cond_order_d N B_η R_η B_η) (hG : Generic_d N B_η R_η B_η G)
    {κ_E σ_val B_mem Z_E : (extension_l N (ZFC.models_zf_l hNZ) B_η R_η B_η G).Domain}
    (hcκVal : Qval_d N B_η R_η B_η G c_κ κ_E) (hσVal : Qval_d N B_η R_η B_η G σ σ_val)
    (hτVal : Qval_d N B_η R_η B_η G τ B_mem)
    (hZstat : Oc_stationary_d κ_E Z_E)
    (hZσ : (extension_l N (ZFC.models_zf_l hNZ) B_η R_η B_η G).MemberSubset Z_E σ_val)
    (hZB : (extension_l N (ZFC.models_zf_l hNZ) B_η R_η B_η G).MemberSubset Z_E B_mem) :
    ∃ r, G r ∧ Forces_d N B_η R_η B_η (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      (bs_env3 c_κ σ τ (fun _ => c_κ)) r := by
  let hNZF := ZFC.models_zf_l hNZ
  let E := extension_l N hNZF B_η R_η B_η G
  let φInterF : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  have hInterFree : φInterF.FreeClosed := ns_inter_stat_closed_l _ _ _ rfl rfl rfl
  let ρInterM : Env N 3 := bs_env3 c_κ σ τ (fun _ => c_κ)
  let ηInterE : Env E 3 := bs_env3 κ_E σ_val B_mem (fun _ => κ_E)
  have hEnvInter : Env_val_d hNZF ρInterM ηInterE := by
    intro t
    cases t with
    | free _ => exact hcκVal
    | bound i => match i with | ⟨0, _⟩ => exact hcκVal | ⟨1, _⟩ => exact hσVal | ⟨2, _⟩ => exact hτVal
  have hSatInterE : Formula.satisfies ηInterE φInterF :=
    (ns_inter_stat_sat_l ηInterE (.bound 0) (.bound 1) (.bound 2)).mpr ⟨Z_E, hZstat, hZσ, hZB⟩
  exact (forcing_truth_l ON hNZF hG φInterF hInterFree ρInterM ηInterE hEnvInter).mpr hSatInterE

private theorem bp_single_inter_extend_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    {B_η R_η c_κ σ τ r q : N.Domain}
    (ON : Cond_order_d N B_η R_η B_η)
    (hcκName : Name_d N B_η c_κ) (hσName : Name_d N B_η σ) (hτName : Name_d N B_η τ)
    (hrProp : N.mem r B_η) (hqProp : Below_d N B_η R_η B_η q r)
    (hrForce : Forces_d N B_η R_η B_η (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      (bs_env3 c_κ σ τ (fun _ => c_κ)) r) :
    Forces_d N B_η R_η B_η (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      ⟨Fin.cases c_κ (Fin.cases σ (fun _ => τ)), fun _ => B_η⟩ q := by
  let hNZF := ZFC.models_zf_l hNZ
  let φInterF : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  have hInterFree : φInterF.FreeClosed := ns_inter_stat_closed_l _ _ _ rfl rfl rfl
  let ρInterM : Env N 3 := bs_env3 c_κ σ τ (fun _ => c_κ)
  have hρInterNames : ∀ t : Term 3, Name_d N B_η (t.eval ρInterM) := fun t => by
    cases t with
    | free _ => exact hcκName
    | bound i => match i with | ⟨0, _⟩ => exact hcκName | ⟨1, _⟩ => exact hσName | ⟨2, _⟩ => exact hτName
  have hqForce0 := (forces_regular_l ON hNZF φInterF ρInterM hρInterNames).1 r q hrProp hqProp hrForce
  exact (forces_env_l (B := B_η) (R := R_η) (z := B_η) hNZ.1 φInterF hInterFree ρInterM
    ⟨Fin.cases c_κ (Fin.cases σ (fun _ => τ)), fun _ => B_η⟩
    (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl | 2 => rfl) q).mp hqForce0

private theorem bp_single_reflect_step_l {N : Structure.{u}} (hNZ : N.Models ZFC)
    (enumN : Nat → N.Domain) (hEnumN : Function.Surjective enumN)
    {ω κ η e₀ B_η R_η c_κ F_n A_n p σ : N.Domain}
    (_hωN : N.IsOmega ω)
    (ON : Cond_order_d N B_η R_η B_η)
    (_he₀N : ∀ x, ¬ N.mem x e₀) (he₀BN : N.mem e₀ B_η)
    (hTopN : ∀ q, N.mem q B_η → Entry_d N q e₀ R_η)
    (hcκN : Check_d N e₀ κ c_κ)
    (hpBN : N.mem p B_η) (hpneN : p ≠ B_η)
    (hσNiceN : Lcoll_nice_sub_d N e₀ κ B_η σ)
    (hFamN : Ns_nice_fam_name_d N e₀ η F_n A_n)
    (hFnNiceN : ∀ ξ τ, N.mem ξ η → Entry_d N ξ τ F_n → Lcoll_nice_sub_d N e₀ κ B_η τ)
    (hRowFN : Forces_d N B_η R_η B_η (ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2)
      ⟨Fin.cases c_κ (fun _ => A_n), fun _ => B_η⟩ e₀)
    (hForceN : Forces_d N B_η R_η B_η (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
      ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_η⟩ p) :
    let hNZF := ZFC.models_zf_l hNZ
    let IN := kpair_interpretation_l N hNZ.1 (KP.exists_pair (ZF.modelsKP hNZF))
    ∃ q β τ, N.mem β η ∧ N.PairMember IN β τ F_n ∧
      Below_d N B_η R_η B_η q p ∧
      Forces_d N B_η R_η B_η (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
        ⟨Fin.cases c_κ (Fin.cases σ (fun _ => τ)), fun _ => B_η⟩ q := by
  let hNZF := ZFC.models_zf_l hNZ
  let IN := kpair_interpretation_l N hNZ.1 (KP.exists_pair (ZF.modelsKP hNZF))
  obtain_dep ⟨G, hG, hpG, _, _, _⟩ := countable_extension_l hNZ ON enumN hEnumN hpBN hpneN
  have he₀G : G e₀ := hG.upward p e₀ hpG he₀BN (hTopN p hpBN)
  obtain_dep ⟨e, hv, _, _⟩ := check_map_l ON hNZF hG he₀G
  let E := extension_l N hNZF B_η R_η B_η G
  have hσNameN := lcoll_nice_sub_name_l hNZF he₀BN hσNiceN
  have hANameN := ns_nice_fam_name_name_l hNZF he₀BN hFnNiceN hFamN
  obtain ⟨σ_val, hσVal⟩ := name_value_l (R := R_η) (z := B_η) (U := G) hσNameN
  obtain_dep ⟨A_val, hAVal⟩ := name_value_l (R := R_η) (z := B_η) (U := G) hANameN
  have hcκVal := hv _ _ hcκN
  have hStatE : Oc_stationary_d (e κ) σ_val :=
    bp_single_stat_l hNZ ON hG hcκVal hσVal hpG hForceN
  have hRowE : Ns_predense_fam_d (e κ) A_val :=
    bp_single_row_l hNZ ON hG hcκVal hAVal he₀G hRowFN
  have hσSubE : E.MemberSubset σ_val (e κ) := hStatE.1
  obtain_dep ⟨B_mem, Z_E, hBA, hZstat, hZσ, hZB⟩ := hRowE.2 σ_val hσSubE hStatE
  obtain_dep ⟨β, τ, hβη, hβτ, hτVal⟩ := (ns_nice_fam_name_val_l ON hNZF hG he₀G hFamN hAVal B_mem).mp hBA
  have hτNameN := lcoll_nice_sub_name_l hNZF he₀BN (hFnNiceN β τ hβη hβτ)
  obtain_dep ⟨r, hrG, hrForce⟩ :=
    bp_single_inter_truth_l hNZ ON hG hcκVal hσVal hτVal hZstat hZσ hZB
  obtain_dep ⟨q, hqG, hqp, hqr⟩ := hG.directed p r hpG hrG
  have hqProp := hG.proper q hqG
  have hrProp := hG.proper r hrG
  have hqForce := bp_single_inter_extend_l hNZ ON (qval_name_l hcκVal) hσNameN hτNameN
    hrProp.1 ⟨hqProp.1, hqProp.2, hqr⟩ hrForce
  obtain_dep ⟨uτ, hKuτ, huτFn⟩ := hβτ
  have hβτ_pm : N.PairMember IN β τ F_n :=
    ⟨uτ, (bs_kpair_iff_l hNZ.1 IN uτ β τ).mpr hKuτ, huτFn⟩
  exact_pack ⟨q, β, τ, hβη, hβτ_pm, ⟨hqProp.1, hqProp.2, hqp⟩, hqForce⟩

/-- 从 `Lcoll` 条件 `p` 与同层名称参数，通过可数模型反射在 `B_η` 中找出命中第 `n` 行某个 `τ` 的下方加强见证。 -/
theorem budget_predense_single_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η e₀ B_η R_η c_κ F_n A_n p σ : M.Domain}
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
  let ρ : Env M 11 :=
    (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push κ |>.push η |>.push e₀ |>.push B_η |>.push R_η |>.push c_κ |>.push F_n |>.push A_n |>.push p |>.push σ
  -- 编码所需 11 个参数：ω(10) κ(9) η(8) e₀(7) B_η(6) R_η(5) c_κ(4) F_n(3) A_n(2) p(1) σ(0)
  let φ : Formula 1 11 := .conj bp_single_p1_m (.conj bp_single_p2_m (.conj bp_single_names_m bp_single_force_m))
  let ψ : Formula 1 11 := bp_single_conc_m
  have hφ : φ.FreeClosed :=
    ⟨bp_single_p1_m_freeClosed, bp_single_p2_m_freeClosed, bp_single_names_m_freeClosed, bp_single_force_m_freeClosed⟩
  have hψ : ψ.FreeClosed := bp_single_conc_m_freeClosed
  have hSatPhi (K : Structure.{u}) (hKZ : K.Models ZFC) (ηK : Env K 11) :
      Formula.satisfies ηK φ ↔
        K.IsOmega (ηK.bound 10) ∧
        Cond_order_d K (ηK.bound 6) (ηK.bound 5) (ηK.bound 6) ∧
        (∀ x, ¬ K.mem x (ηK.bound 7)) ∧ K.mem (ηK.bound 7) (ηK.bound 6) ∧
        (∀ q, K.mem q (ηK.bound 6) → Entry_d K q (ηK.bound 7) (ηK.bound 5)) ∧
        Check_d K (ηK.bound 7) (ηK.bound 9) (ηK.bound 4) ∧
        K.mem (ηK.bound 1) (ηK.bound 6) ∧ ηK.bound 1 ≠ ηK.bound 6 ∧
        Lcoll_nice_sub_d K (ηK.bound 7) (ηK.bound 9) (ηK.bound 6) (ηK.bound 0) ∧
        Ns_nice_fam_name_d K (ηK.bound 7) (ηK.bound 8) (ηK.bound 3) (ηK.bound 2) ∧
        (∀ ξ τ, K.mem ξ (ηK.bound 8) → Entry_d K ξ τ (ηK.bound 3) →
          Lcoll_nice_sub_d K (ηK.bound 7) (ηK.bound 9) (ηK.bound 6) τ) ∧
        Forces_d K (ηK.bound 6) (ηK.bound 5) (ηK.bound 6) (ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2)
          ⟨Fin.cases (ηK.bound 4) (fun _ => ηK.bound 2), fun _ => ηK.bound 6⟩ (ηK.bound 7) ∧
        Forces_d K (ηK.bound 6) (ηK.bound 5) (ηK.bound 6) (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
          ⟨Fin.cases (ηK.bound 4) (fun _ => ηK.bound 0), fun _ => ηK.bound 6⟩ (ηK.bound 1) := by
    rw [show φ = .conj bp_single_p1_m (.conj bp_single_p2_m (.conj bp_single_names_m bp_single_force_m)) from rfl]
    rw [Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff,
      bp_single_p1_sat_l hKZ ηK, bp_single_p2_sat_l hKZ ηK,
      bp_single_names_sat_l hKZ ηK, bp_single_force_sat_l hKZ ηK]
    exact ⟨fun ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, d1, d2⟩ =>
        ⟨a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, d1, d2⟩,
      fun ⟨a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, d1, d2⟩ =>
        ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, d1, d2⟩⟩
  refine (bp_single_conc_sat_l hZFC ρ).mp (FirstOrderSemantics.countable_consequence_l φ ψ hφ hψ ?_ hZFC ρ
    ((hSatPhi M hZFC ρ).mpr ⟨hω, O_η, he₀, he₀B, hTopη, hcκ, hpB, hpne, hσNice, hFam,
      hFnNice, hRowForce, hForce⟩))
  intro N hNZ enumN hEnumN ηN hPhiN
  obtain_dep ⟨hωN, ON, he₀N, he₀BN, hTopN, hcκN, hpBN, hpneN, hσNiceN, hFamN,
    hFnNiceN, hRowFN, hForceN⟩ := (hSatPhi N hNZ ηN).mp hPhiN
  exact (bp_single_conc_sat_l hNZ ηN).mpr
    (bp_single_reflect_step_l hNZ enumN hEnumN hωN ON he₀N he₀BN hTopN hcκN hpBN hpneN
      hσNiceN hFamN hFnNiceN hRowFN hForceN)

/-- `B_ξ` 作为 `B_η` 在指标截断 `ξ` 下的子条件域刻画（便于在原始一阶公式内消去 `Lcoll_d`）。 -/
set_predicate Lcoll_sub_B_d / lcoll_sub_B_m (B_η ξ B_ξ) in M :=
  ⟪∀ p, p ∈ B_ξ ↔ p ∈ B_η ∧ ∀ w u z, w ∈ p → KPair_d(w, u, z) → ∃ α γ, KPair_d(u, α, γ) ∧ α ∈ ξ⟫

@[simp] theorem lcoll_sub_B_closed_l {d} (B_η ξ B_ξ : Term d)
    (hB : B_η.freeSupport = []) (hξ : ξ.freeSupport = []) (hS : B_ξ.freeSupport = []) :
    (lcoll_sub_B_m B_η ξ B_ξ).FreeClosed := by
  have hw6 : ξ.weaken.weaken.weaken.weaken.weaken.weaken.freeSupport = [] :=
    bs_fs_w1 (bs_fs_w1 (bs_fs_w1 (bs_fs_w1 (bs_fs_w1 (bs_fs_w1 hξ)))))
  dsimp only [lcoll_sub_B_m]
  exact ⟨⟨rfl, bs_fs_w1 hS⟩, ⟨rfl, bs_fs_w1 hB⟩, ⟨rfl, rfl⟩,
    kpair_m_freeClosed _ _ _ rfl rfl rfl,
    ⟨kpair_m_freeClosed _ _ _ rfl rfl rfl, ⟨rfl, hw6⟩⟩⟩

/-- 若 `ξ ⊆ η`，则 `Lcoll_d I ω κ ξ B_ξ R_ξ` 满足 `Lcoll_sub_B_d B_η ξ B_ξ`。 -/
theorem lcoll_sub_B_of_lcoll_l {M : Structure.{u}} (hZF : M.Models ZF)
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
    obtain_dep ⟨α, γ, hKu, hαξ, _, _⟩ := hdom u z ⟨w, (bs_kpair_iff_l hZF.1 I w u z).mpr hKw, hwp⟩
    exact ⟨α, γ, hKu, hαξ⟩
  · rintro ⟨hpη, hAll⟩
    obtain_dep ⟨hf, hdom, hcnt⟩ := (hColη.1 p).mp hpη
    refine (hColξ.1 p).mpr ⟨hf, fun u z ⟨w, hCode, hwp⟩ => ?_, hcnt⟩
    obtain_dep ⟨α, γ, hKu, _, hγκ, hzα⟩ := hdom u z ⟨w, hCode, hwp⟩
    obtain_dep ⟨α', _, hKu', hα'ξ⟩ := hAll w u z hwp ((bs_kpair_iff_l hZF.1 I w u z).mp hCode)
    obtain ⟨rfl, _⟩ := kpair_injective_l M hKu hKu'
    exact_pack ⟨α, γ, hKu, hα'ξ, hγκ, hzα⟩

/-- 第二类预稠密预算函数 `F₂ : η → η`：对每段 `ξ ∈ η` 与每个满足 `p ⊩ σ 静止` 的 `(n, p, σ)`，
    给出落入 `F₂(ξ)` 层以下的加强条件 `q` 与下标 `β ∈ F₂(ξ)`。 -/
theorem budget_predense_step_l {M : Structure.{u}} (hZFC : M.Models ZFC)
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
    (((((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push κ).push η).push e₀).push B_η).push R_η).push c_κ).push T_arr
  let eStatS : Fin 2 → Term 17 := Fin.cases (.bound 10) (fun _ => .newest)
  let φStatS : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
  let φInterS : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  let eInterS : Fin 3 → Term 20 := Fin.cases (.bound 13) (Fin.cases (.bound 3) (fun _ => .newest))
  let heStatS : ∀ i, (eStatS i).freeSupport = [] := Fin.cases rfl (fun _ => rfl)
  let heInterS : ∀ i, (eInterS i).freeSupport = [] := Fin.cases rfl (Fin.cases rfl (fun _ => rfl))
  let stepWit : Formula 1 17 :=
    .existsE (.existsE (.existsE
      (.conj (.mem (.bound 1) (.bound 10))
      (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 5))
      (.conj (.mem (.bound 2) (.bound 7))
      (.conj (below_m (.bound 15) (.bound 14) (.bound 15) (.bound 2) (.bound 4))
        (force_at_m φInterS eInterS (.bound 15) (.bound 14) (.bound 15) (.bound 2))))))))
  let stepUniv : Formula 1 13 :=
    .forallE (.forallE (.forallE (.forallE
      (.imp (.mem (.bound 3) (.bound 16))
      (.imp (Formula.orderedPairMem kpair_convention_l (.bound 3) (.bound 2) (.bound 9))
      (.imp (.mem (.bound 1) (.bound 5))
      (.imp (.mem .newest (.bound 6))
      (.imp (lcoll_nice_sub_m (.bound 13) (.bound 15) (.bound 5) .newest)
      (.imp (force_at_m φStatS eStatS (.bound 12) (.bound 11) (.bound 12) (.bound 1))
        stepWit)))))))))
  let φStep : BinarySchema 8 := {
    code := closedₛ[by
      dsimp only [stepUniv, stepWit]
      refine_pack ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
        v_m_freeClosed _ _ _ rfl rfl,
        lcoll_sub_B_closed_l _ _ _ rfl rfl rfl,
        lcoll_sub_B_closed_l _ _ _ rfl rfl rfl,
        ⟨rfl, rfl⟩, Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl,
        ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, lcoll_nice_sub_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
        force_at_closed_l _ _ _ _ _ _ (oc_stationary_m_freeClosed _ _ rfl rfl) heStatS rfl rfl rfl rfl,
        ⟨rfl, rfl⟩, Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl,
        ⟨rfl, rfl⟩, below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
        force_at_closed_l _ _ _ _ _ _ (ns_inter_stat_closed_l _ _ _ rfl rfl rfl) heInterS rfl rfl rfl rfl⟩] .conj (.mem (.bound 1) .newest)
      (.conj (.mem (.bound 8) .newest)
      (.existsE (.existsE (.existsE
        (.conj (v_m kpair_convention_l (.bound 4) (.bound 2))
        (.conj (lcoll_sub_B_m (.bound 8) (.bound 4) (.bound 1))
        (.conj (lcoll_sub_B_m (.bound 8) (.bound 3) .newest) stepUniv))))))) }
  have hStepSat ξ y : φStep.denote ρStep ξ y ↔
      M.mem ξ y ∧ M.mem κ y ∧
      ∃ V_ξ B_ξ B_y, V_d I ξ V_ξ ∧ Lcoll_sub_B_d B_η ξ B_ξ ∧ Lcoll_sub_B_d B_η y B_y ∧
        ∀ n F_n p σ, M.mem n ω → M.PairMember I n F_n T_arr →
          M.mem p B_ξ → M.mem σ V_ξ → Lcoll_nice_sub_d M e₀ κ B_ξ σ →
          Forces_d M B_η R_η B_η φStatS ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_η⟩ p →
          ∃ q β τ, M.mem β y ∧ M.PairMember I β τ F_n ∧ M.mem q B_y ∧
            Below_d M B_η R_η B_η q p ∧
            Forces_d M B_η R_η B_η φInterS ⟨Fin.cases c_κ (Fin.cases σ (fun _ => τ)), fun _ => B_η⟩ q := by
    simp only [schema_eval, φStep, stepUniv, stepWit, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_exists_iff, v_sat_l I hZF.1, lcoll_sub_B_sat_l hZF.1,
      Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I, lcoll_nice_sub_sat_l hZF.1,
      force_at_sat_l, below_sat_l M hZF.1, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
      Term.eval_bound_six_push, Term.eval_bound_seven_push, bs_eval_bound8_push,
      bs_eval_bound9_push, bs_eval_bound10_push, bs_eval_bound11_push,
      bs_eval_bound12_push, bs_eval_bound13_push, bs_eval_bound14_push,
      bs_eval_bound15_push, bs_eval_bound16_push]
    refine and_congr Iff.rfl <| and_congr Iff.rfl <| exists_congr fun V_ξ => exists_congr fun B_ξ =>
      exists_congr fun B_y => and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
        forall_congr' fun n => forall_congr' fun F_n => forall_congr' fun p => forall_congr' fun σ =>
          imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
          imp_congr_right fun _ => imp_congr_right fun _ => imp_congr ?_ ?_
    · exact forces_env_l hZF.1 φStatS (oc_stationary_m_freeClosed _ _ rfl rfl) _ _ (Fin.cases rfl (fun _ => rfl)) p
    · refine exists_congr fun q => exists_congr fun β => exists_congr fun τ =>
        and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl ?_
      exact forces_env_l hZF.1 φInterS (ns_inter_stat_closed_l _ _ _ rfl rfl rfl) _ _
        (fun i => by cases i using Fin.cases with | zero => rfl | succ j => cases j using Fin.cases with | zero => rfl | succ k => rfl) q
  have hStepTotal ξ (hξη : M.mem ξ η) : ∃ y, M.mem y η ∧ φStep.denote ρStep ξ y := by
    obtain ⟨V_ξ, hVξ⟩ := ZF.v_exists_l I hZF (hOrdη.mem hξη)
    obtain_dep ⟨B_ξ, R_ξ, hColξ⟩ := lcoll_on_exists_l hZF ω κ ξ
    have hSubξ : M.MemberSubset ξ η := hOrdη.transitive.memberSubset hξη
    have hSubBξ : Lcoll_sub_B_d B_η ξ B_ξ := lcoll_sub_B_of_lcoll_l hZF hSubξ hColξ hColη
    obtain ⟨hBξV, _⟩ := (lcoll_on_inacc_v_mem_l hZFC hω hωη hRegη hStrη hκη hVη).2 ξ ξ B_ξ R_ξ hξη (fun _ h => h) hColξ
    have hVξV : M.mem V_ξ V_η := ZF.v_mem_l I hZF hVξ hVη hξη
    have hωV : M.mem ω V_η := ZF.v_ordinal_mem_l I hZF hVη hωη
    obtain_dep ⟨BV, hBV⟩ := ZF.exists_cartesianProduct hZF I B_ξ V_ξ
    have hBV_V : M.mem BV V_η := ZFC.h_product_l hZFC hω hRegη hωη hHη hBξV hVξV hBV
    obtain_dep ⟨Cand, hCand⟩ := ZF.exists_cartesianProduct hZF I ω BV
    have hCandV : M.mem Cand V_η := ZFC.h_product_l hZFC hω hRegη hωη hHη hωV hBV_V hCand
    let ρW : Env M 10 := (ρStep.push B_ξ).push V_ξ
    let eStatW : Fin 2 → Term 17 := Fin.cases (.bound 10) (fun _ => .bound 1)
    let eInterW : Fin 3 → Term 21 := Fin.cases (.bound 14) (Fin.cases (.bound 5) (fun _ => .newest))
    let heStatW : ∀ i, (eStatW i).freeSupport = [] := Fin.cases rfl (fun _ => rfl)
    let heInterW : ∀ i, (eInterW i).freeSupport = [] := Fin.cases rfl (Fin.cases rfl (fun _ => rfl))
    let witConc : Formula 1 16 :=
      .existsE (.existsE (.existsE (.existsE (.existsE
        (.conj (Formula.orderedPairMem kpair_convention_l (.bound 8) (.bound 4) (.bound 13))
        (.conj (lcoll_sub_B_m (.bound 16) (.bound 9) (.bound 3))
        (.conj (.mem (.bound 1) (.bound 9))
        (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 4))
        (.conj (.mem (.bound 2) (.bound 3))
        (.conj (below_m (.bound 16) (.bound 15) (.bound 16) (.bound 2) (.bound 6))
          (force_at_m φInterS eInterW (.bound 16) (.bound 15) (.bound 16) (.bound 2))))))))))))
    let ψWit : BinarySchema 10 := {
      code := closedₛ[by
        dsimp only [witConc]
        refine ⟨kpair_m_freeClosed _ _ _ rfl rfl rfl,
          kpair_m_freeClosed _ _ _ rfl rfl rfl,
          ⟨⟨Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl,
            lcoll_nice_sub_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
            force_at_closed_l _ _ _ _ _ _ (oc_stationary_m_freeClosed _ _ rfl rfl) heStatW rfl rfl rfl rfl⟩,
          Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl,
          lcoll_sub_B_closed_l _ _ _ rfl rfl rfl,
          ⟨rfl, rfl⟩, Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl,
          ⟨rfl, rfl⟩, below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
          force_at_closed_l _ _ _ _ _ _ (ns_inter_stat_closed_l _ _ _ rfl rfl rfl) heInterW rfl rfl rfl rfl⟩⟩] .existsE (.existsE (.existsE (.existsE
        (.conj (kpair_m (.bound 5) (.bound 3) (.bound 2))
        (.conj (kpair_m (.bound 2) (.bound 1) .newest)
        (.imp (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 4) .newest (.bound 9))
          (.conj (lcoll_nice_sub_m (.bound 13) (.bound 15) (.bound 8) (.bound 1))
            (force_at_m φStatS eStatW (.bound 12) (.bound 11) (.bound 12) (.bound 2)))))
          witConc)))))) }
    have hWitSat x α : ψWit.denote ρW x α ↔
        ∃ n ps p σ, KPair_d M x n ps ∧ KPair_d M ps p σ ∧
          ((∃ F_n, M.PairMember I n F_n T_arr ∧ Lcoll_nice_sub_d M e₀ κ B_ξ σ ∧
            Forces_d M B_η R_η B_η φStatS ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_η⟩ p) →
          ∃ F_n B_α q β τ, M.PairMember I n F_n T_arr ∧ Lcoll_sub_B_d B_η α B_α ∧
            M.mem β α ∧ M.PairMember I β τ F_n ∧ M.mem q B_α ∧
            Below_d M B_η R_η B_η q p ∧
            Forces_d M B_η R_η B_η φInterS ⟨Fin.cases c_κ (Fin.cases σ (fun _ => τ)), fun _ => B_η⟩ q) := by
      simp only [schema_eval, ψWit, witConc, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        kpair_sat_l M hZF.1, Formula.satisfies_imp_iff, Formula.satisfies_orderedPairMem_iff I,
        lcoll_nice_sub_sat_l hZF.1, force_at_sat_l, lcoll_sub_B_sat_l hZF.1,
        Formula.satisfies_mem_iff, below_sat_l M hZF.1, Definitional.Term.eval_newest,
        Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
        Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
        Term.eval_bound_six_push, Term.eval_bound_seven_push, bs_eval_bound8_push,
        bs_eval_bound9_push, bs_eval_bound10_push, bs_eval_bound11_push,
        bs_eval_bound12_push, bs_eval_bound13_push, bs_eval_bound14_push,
        bs_eval_bound15_push, bs_eval_bound16_push]
      refine exists_congr fun n => exists_congr fun ps => exists_congr fun p => exists_congr fun σ =>
        and_congr Iff.rfl (and_congr Iff.rfl (imp_congr ?_ ?_))
      · exact exists_congr fun F_n => and_congr Iff.rfl (and_congr Iff.rfl
          (forces_env_l hZF.1 φStatS (oc_stationary_m_freeClosed _ _ rfl rfl) _ _ (Fin.cases rfl (fun _ => rfl)) p))
      · refine exists_congr fun F_n => exists_congr fun B_α => exists_congr fun q => exists_congr fun β => exists_congr fun τ =>
          and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))))
        exact forces_env_l hZF.1 φInterS (ns_inter_stat_closed_l _ _ _ rfl rfl rfl) _ _
          (fun i => by cases i using Fin.cases with | zero => rfl | succ j => cases j using Fin.cases with | zero => rfl | succ k => rfl) q
    obtain_dep ⟨G_w, hGw, hGwSpec⟩ := ZFC.uniformize_formula_l I hZFC ψWit ρW (X := Cand) (Y := η) (by
      intro x hx
      obtain_dep ⟨n, hn, ps, hps, hKx⟩ := (hCand x).mp hx
      obtain_dep ⟨p, hp, σ, hσ, hKps⟩ := (hBV ps).mp hps
      have hKx' : KPair_d M x n ps := (bs_kpair_iff_l hZF.1 I x n ps).mp hKx
      have hKps' : KPair_d M ps p σ := (bs_kpair_iff_l hZF.1 I ps p σ).mp hKps
      by_cases hPrem : ∃ F_n, M.PairMember I n F_n T_arr ∧ Lcoll_nice_sub_d M e₀ κ B_ξ σ ∧
          Forces_d M B_η R_η B_η φStatS ⟨Fin.cases c_κ (fun _ => σ), fun _ => B_η⟩ p
      · obtain_dep ⟨F_n, hnFn, hσNiceξ, hForceP⟩ := hPrem
        have hBBη : M.MemberSubset B_ξ B_η := (lcoll_on_sub_l hKP hSubξ hColξ hColη).1
        have hpBη : M.mem p B_η := hBBη p hp
        have hpne : p ≠ B_η := fun hEq => KP.mem_irrefl_d hKP B_η (hEq ▸ hpBη)
        have hσNiceη : Lcoll_nice_sub_d M e₀ κ B_η σ := lcoll_on_sub_nice_l hKP hBBη hσNiceξ
        obtain_dep ⟨c_κ', A_n, hcκ', hFam, hRowForce⟩ := (hArr.2.2.2.2 n F_n hnFn).2.2.2
        have hcEq : c_κ' = c_κ := check_unique_l M hZF.1 (check_ind_l M hZF) e₀ κ c_κ' c_κ hcκ' hcκ
        subst c_κ'
        have hFnNice : ∀ ξ' τ', M.mem ξ' η → Entry_d M ξ' τ' F_n → Lcoll_nice_sub_d M e₀ κ B_η τ' := fun ξ' τ' _ ⟨w, hKw, hwFn⟩ =>
          ((hArr.2.2.2.2 n F_n hnFn).2.2.1 ξ' τ' ⟨w, (bs_kpair_iff_l hZF.1 I w ξ' τ').mpr hKw, hwFn⟩).1
        obtain_dep ⟨q, β, τ, hβη, hβτ, hqp, hqForce⟩ := budget_predense_single_l hZFC hω O_η he₀ he₀B hTopη
          hcκ hpBη hpne hσNiceη hFam hFnNice hRowForce hForceP
        obtain_dep ⟨γ_q, hγqη, _, hqDrop⟩ := lcoll_drop_cond_l hZFC hω hωη hκη hRegη hStrη hVη hColη hqp.1
        obtain_dep ⟨α₀, hα₀η, hβα₀, hγα₀⟩ := bs_ord_max_l hZF.1 hOrdη hβη hγqη
        obtain_dep ⟨α, hαη, hα₀α⟩ := hRegη.isLimitOrdinal.2.2 α₀ hα₀η
        obtain_dep ⟨B_α, R_α, hColα⟩ := lcoll_on_exists_l hZF ω κ α
        have hSubα : M.MemberSubset α η := hOrdη.transitive.memberSubset hαη
        have hβα : M.mem β α := hβα₀.elim (fun h => (hOrdη.mem hαη).transitive α₀ hα₀α β h) (fun e => e ▸ hα₀α)
        have hγα : M.mem γ_q α := hγα₀.elim (fun h => (hOrdη.mem hαη).transitive α₀ hα₀α γ_q h) (fun e => e ▸ hα₀α)
        have hqBγ : M.mem q B_α :=
          (lcoll_on_sub_l hKP ((hOrdη.mem hαη).transitive.memberSubset hγα) (lcoll_on_exists_l hZF ω κ γ_q).choose_spec.choose_spec hColα).1
            q (hqDrop _ _ (lcoll_on_exists_l hZF ω κ γ_q).choose_spec.choose_spec)
        exact ⟨α, hαη, (hWitSat x α).mpr ⟨n, ps, p, σ, hKx', hKps',
          fun _ => ⟨F_n, B_α, q, β, τ, hnFn, lcoll_sub_B_of_lcoll_l hZF hSubα hColα hColη,
            hβα, hβτ, hqBγ, hqp, hqForce⟩⟩⟩
      · exact ⟨e₀, hRegη.isCardinal.1.transitive ω hωη e₀ (by
            obtain_dep ⟨z, hz, hzω⟩ := hω.1.1
            have : z = e₀ := hZF.1.eq_of_same_members z e₀ fun t => iff_of_false (hz t) (he₀ t)
            exact this ▸ hzω),
          (hWitSat x e₀).mpr ⟨n, ps, p, σ, hKx', hKps', fun h => False.elim (hPrem h)⟩⟩)
    obtain_dep ⟨Rg, hRg⟩ := ZF.exists_range_of_setFunction hZF I hGw.1 hGw.2.1
    obtain_dep ⟨T_c, μ_c, hTc, hμc, gTc, hgTc⟩ := (hHη Cand).mp hCandV
    obtain_dep ⟨F_CT, hFCT⟩ := ZF.exists_inclusionInjection hZF I (hTc.1 Cand hTc.2.1)
    have hCandLe : M.CardinalLessOrEqual I Cand μ_c := ZF.exists_compositionInjection hZF I hFCT hgTc
    have hGwRg : M.IsSetFunctionFromTo I G_w Cand Rg :=
      ⟨hGw.1, hGw.2.1, fun x hx => let ⟨α, _, hxα⟩ := hGw.2.2 x hx; ⟨α, (hRg α).mpr ⟨x, hxα⟩, hxα⟩⟩
    have hRgLe : M.CardinalLessOrEqual I Rg μ_c :=
      ZF.ordinal_image_bound_l I hZF (hOrdη.mem hμc) hCandLe hGwRg fun α hα =>
        let ⟨x, hx⟩ := (hRg α).mp hα; ⟨x, hGw.input_mem_of_pairMember hx, hx⟩
    have hRgSub : M.MemberSubset Rg η := fun α hα =>
      let ⟨x, hx⟩ := (hRg α).mp hα
      hGw.output_mem_of_pairMember hx
    obtain_dep ⟨α₀, hα₀η, hRgBound⟩ := (ZF.small_subset_bounded_l I hZF hRegη
      hRgSub hμc hRgLe).exists_bound
    obtain_dep ⟨y₀, hy₀η, hξy₀, hαy₀⟩ := bs_ord_max_l hZF.1 hOrdη hξη hα₀η
    obtain_dep ⟨y₁, hy₁η, hy₀y₁, hκy₁⟩ := bs_ord_max_l hZF.1 hOrdη hy₀η hκη
    obtain_dep ⟨y, hyη, hy₁y⟩ := hRegη.isLimitOrdinal.2.2 y₁ hy₁η
    have hMemY {a b : M.Domain} (hby : M.mem b y) (hab : M.mem a b ∨ a = b) : M.mem a y :=
      hab.elim (fun h => (hOrdη.mem hyη).transitive b hby a h) (fun e => e ▸ hby)
    have hy₀y : M.mem y₀ y := hMemY hy₁y hy₀y₁
    have hξy : M.mem ξ y := hMemY hy₀y hξy₀
    have hα₀y : M.mem α₀ y := hMemY hy₀y hαy₀
    have hκy : M.mem κ y := hMemY hy₁y hκy₁
    obtain_dep ⟨B_y, R_y, hCol_y⟩ := lcoll_on_exists_l hZF ω κ y
    have hSub_y : M.MemberSubset y η := hOrdη.transitive.memberSubset hyη
    have hSubBy : Lcoll_sub_B_d B_η y B_y := lcoll_sub_B_of_lcoll_l hZF hSub_y hCol_y hColη
    refine ⟨y, hyη, (hStepSat ξ y).mpr ⟨hξy, hκy, V_ξ, B_ξ, B_y, hVξ, hSubBξ, hSubBy, ?_⟩⟩
    intro n F_n p σ hnω hnFn hpBξ hσVξ hσNice hForceP
    obtain_dep ⟨ps, hKps⟩ := I.total p σ
    obtain_dep ⟨x, hKx⟩ := I.total n ps
    have hKx' : KPair_d M x n ps := (bs_kpair_iff_l hZF.1 I x n ps).mp hKx
    have hKps' : KPair_d M ps p σ := (bs_kpair_iff_l hZF.1 I ps p σ).mp hKps
    have hxCand : M.mem x Cand := (hCand x).mpr ⟨n, hnω, ps, (hBV ps).mpr ⟨p, hpBξ, σ, hσVξ, hKps⟩, hKx⟩
    obtain_dep ⟨α, hαη, hxα⟩ := hGw.2.2 x hxCand
    obtain_dep ⟨n', ps', p', σ', hKx'', hKps'', hImpl⟩ := (hWitSat x α).mp (hGwSpec x α hxα)
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKx' hKx''
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKps' hKps''
    obtain_dep ⟨F_n', B_α, q, β, τ, hnFn', hSubBα, hβα, hβτ, hqBα, hqp, hqForce⟩ :=
      hImpl ⟨F_n, hnFn, hσNice, hForceP⟩
    have hEqF : F_n' = F_n := hArr.1.2 n F_n' F_n hnFn' hnFn
    subst F_n'
    have hαBound : M.mem α α₀ ∨ α = α₀ := (hRgBound α ((hRg α).mpr ⟨x, hxα⟩)).symm
    have hαSubY : M.MemberSubset α y := (hOrdη.mem hyη).transitive.memberSubset (hMemY hα₀y hαBound)
    have hqBy : M.mem q B_y := (hSubBy q).mpr (by
      obtain ⟨hqη, hCoords⟩ := (hSubBα q).mp hqBα
      exact ⟨hqη, fun w u z hwp hKw => let ⟨a, c, hKu, haα⟩ := hCoords w u z hwp hKw; ⟨a, c, hKu, hαSubY a haα⟩⟩)
    exact_pack ⟨q, β, τ, hαSubY β hβα, hβτ, hqBy, hqp, hqForce⟩
  obtain_dep ⟨F₂, hF₂Fn, hF₂Spec⟩ := ZFC.uniformize_formula_l I hZFC φStep ρStep (X := η) (Y := η) hStepTotal
  refine ⟨F₂, hF₂Fn, fun ξ y hξy => ?_⟩
  obtain_dep ⟨hξyMem, hκyMem, V_ξ', B_ξ', B_y, hVξ', hSubBξ', hSubBy, hAll⟩ := (hStepSat ξ y).mp (hF₂Spec ξ y hξy)
  refine ⟨hξyMem, hκyMem, fun V_ξ B_ξ R_ξ n F_n p σ hVξ hColξ hnω hnFn hpB hσV hσNice hForceP => ?_⟩
  have hξη : M.mem ξ η := hF₂Fn.input_mem_of_pairMember hξy
  have hyη : M.mem y η := hF₂Fn.output_mem_of_pairMember hξy
  have hEqV : V_ξ' = V_ξ := ZF.v_unique_l I hZF hVξ' hVξ
  subst V_ξ'
  have hSubBξ : Lcoll_sub_B_d B_η ξ B_ξ := lcoll_sub_B_of_lcoll_l hZF (hOrdη.transitive.memberSubset hξη) hColξ hColη
  have hEqB : B_ξ' = B_ξ := hZF.1.eq_of_same_members B_ξ' B_ξ fun q => (hSubBξ' q).trans (hSubBξ q).symm
  subst B_ξ'
  obtain_dep ⟨B_y', R_y', hColy'⟩ := lcoll_on_exists_l hZF ω κ y
  have hSubBy' : Lcoll_sub_B_d B_η y B_y' := lcoll_sub_B_of_lcoll_l hZF (hOrdη.transitive.memberSubset hyη) hColy' hColη
  have hEqBy : B_y = B_y' := hZF.1.eq_of_same_members B_y B_y' fun q => (hSubBy q).trans (hSubBy' q).symm
  subst B_y'
  obtain_dep ⟨q, β, τ, hβy, hβτ, hqBy, hqp, hqForce⟩ := hAll n F_n p σ hnω hnFn hpB hσV hσNice hForceP
  exact_pack ⟨q, β, τ, B_y, R_y', hβy, hβτ, hColy', hqBy, hqp, hqForce⟩

end PredenseBudget
