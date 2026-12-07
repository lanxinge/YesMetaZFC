import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperClub
import YesMetaZFC.Model.Forcing.Check.SupportBound
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import YesMetaZFC.SetTheory.CumulativeClosure
import YesMetaZFC.SetTheory.HereditaryAlgebra

/-! # Lévy 坍缩的阶段单调性、`V_δ` 封闭性与名字分解一致性

为 §7.3 预算与反射准备 Lévy 坍缩偏序的核心性质：
1. `lcoll_on_unique_l` / `lcoll_unique_l`：`Coll(ω₁, J)` 的外延唯一性；
2. `lcoll_on_sub_l` / `lcoll_on_sub_nice_l`：沿指标含入 `J₁ ⊆ J₂` 对条件、名字、支撑与 nice 子集名字的单调提升；
3. `lcoll_on_inacc_v_mem_l`：对不可达 `δ > κ > ω`，有 `B_δ ⊆ V_δ` 且任意 `α ∈ δ` 的截断 `(B_α, R_α)` 均属于 `V_δ`；
4. `lcoll_factor_name_l`：利用扩张模型内部的条目归纳（`entry_ind_l`），证明对任意 `B_α`-名字 `σ` 有 `φ([σ]_{G_δ}) = e_T([σ]_{G_α})`；
5. `lcoll_factor_nice_family_l`：从 `Ns_nice_array_d` 提取初段族名字 `σ_{n, α}` 并同步各成员取值。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.LargeCardinal
universe u

section UniquenessAndSub

/-- `kpair_interpretation_l` 下 `I.Codes` 与 `KPair_d` 等价。 -/
private theorem fac_kpair_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (p a b : M.Domain) :
    I.Codes p a b ↔ KPair_d M p a b := by
  let σ : Env M 3 := ((⟨fun _ => p, fun _ => p⟩ : Env M 1).push a).push b
  exact (I.satisfies_code_iff σ (.bound 2) (.bound 1) .newest).symm.trans
    (kpair_sat_l M hE σ (.bound 2) (.bound 1) .newest)

/-- 任意两个定义在相同参数 `(ω, κ, J)` 上的 Lévy 坍缩偏序必外延相等。 -/
theorem lcoll_on_unique_l {M : Structure.{u}} (hZF : M.Models ZF)
    {ω κ J B₁ R₁ B₂ R₂ : M.Domain}
    (h1 : Lcoll_on_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ J B₁ R₁)
    (h2 : Lcoll_on_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ J B₂ R₂) :
    B₁ = B₂ ∧ R₁ = R₂ := by
  have hB : B₁ = B₂ := hZF.1.eq_of_same_members B₁ B₂ fun p => (h1.1 p).trans (h2.1 p).symm
  subst B₂
  refine ⟨rfl, hZF.1.eq_of_same_members R₁ R₂ fun v => ?_⟩
  constructor
  · intro hv
    obtain_dep ⟨p, q, hKv⟩ := h1.2.1 v hv
    obtain_dep ⟨hp, hq, hqp⟩ := (h1.2.2 p q).mp ⟨v, hKv, hv⟩
    obtain_dep ⟨v', hKv', hv'R₂⟩ := (h2.2.2 p q).mpr ⟨hp, hq, hqp⟩
    exact (kpair_unique_l M hZF.1 hKv hKv') ▸ hv'R₂
  · intro hv
    obtain_dep ⟨p, q, hKv⟩ := h2.2.1 v hv
    obtain_dep ⟨hp, hq, hqp⟩ := (h2.2.2 p q).mp ⟨v, hKv, hv⟩
    obtain_dep ⟨v', hKv', hv'R₁⟩ := (h1.2.2 p q).mpr ⟨hp, hq, hqp⟩
    exact (kpair_unique_l M hZF.1 hKv hKv') ▸ hv'R₁

/-- 截断 Lévy 坍缩偏序 `Coll(ω₁, < α)` 的外延唯一性。 -/
theorem lcoll_unique_l {M : Structure.{u}} (hZF : M.Models ZF)
    {ω κ α B₁ R₁ B₂ R₂ : M.Domain}
    (h1 : Lcoll_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ α B₁ R₁)
    (h2 : Lcoll_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ α B₂ R₂) :
    B₁ = B₂ ∧ R₁ = R₂ :=
  lcoll_on_unique_l hZF h1 h2

/-- 指标含入 `J₁ ⊆ J₂` 诱导 Lévy 坍缩偏序及其序关系、下界、支撑与名字的全面单调提升。 -/
theorem lcoll_on_sub_l {M : Structure.{u}} (hKP : M.Models KP)
    {I : kpair_convention_l.Interpretation M} {ω κ J₁ J₂ B₁ R₁ B₂ R₂ : M.Domain}
    (hSub : M.MemberSubset J₁ J₂)
    (h1 : Lcoll_on_d I ω κ J₁ B₁ R₁) (h2 : Lcoll_on_d I ω κ J₂ B₂ R₂) :
    M.MemberSubset B₁ B₂ ∧
    (∀ p q, Entry_d M p q R₁ ↔ M.mem p B₁ ∧ M.mem q B₁ ∧ Entry_d M p q R₂) ∧
    (∀ p q, Below_d M B₁ R₁ B₁ q p → Below_d M B₂ R₂ B₂ q p) ∧
    (∀ S, Supp_d M B₁ S → Supp_d M B₂ S) ∧
    (∀ σ, Name_d M B₁ σ → Name_d M B₂ σ) := by
  have hBB : M.MemberSubset B₁ B₂ := fun p hp => by
    obtain_dep ⟨hf, hdom, hcnt⟩ := (h1.1 p).mp hp
    refine (h2.1 p).mpr ⟨hf, fun u y huy => ?_, hcnt⟩
    obtain_dep ⟨ξ, γ, hKu, hξ, hγ, hy⟩ := hdom u y huy
    exact_pack ⟨ξ, γ, hKu, hSub ξ hξ, hγ, hy⟩
  have hER : ∀ p q, Entry_d M p q R₁ ↔ M.mem p B₁ ∧ M.mem q B₁ ∧ Entry_d M p q R₂ := fun p q =>
    ⟨fun h => let ⟨hp, hq, hqp⟩ := (h1.2.2 p q).mp h; ⟨hp, hq, (h2.2.2 p q).mpr ⟨hBB p hp, hBB q hq, hqp⟩⟩,
     fun ⟨hp, hq, h⟩ => (h1.2.2 p q).mpr ⟨hp, hq, ((h2.2.2 p q).mp h).2.2⟩⟩
  have hBel : ∀ p q, Below_d M B₁ R₁ B₁ q p → Below_d M B₂ R₂ B₂ q p := fun p q ⟨hq, _, hEnt⟩ =>
    ⟨hBB q hq, fun hEq => KP.mem_irrefl_d hKP B₂ (hEq ▸ hBB q hq), ((hER q p).mp hEnt).2.2⟩
  have hSup : ∀ S, Supp_d M B₁ S → Supp_d M B₂ S := fun S hS t ht p hp => by
    obtain_dep ⟨s, b, hKp, hs, hb⟩ := hS t ht p hp
    exact ⟨s, b, hKp, hs, hBB b hb⟩
  have hNm : ∀ σ, Name_d M B₁ σ → Name_d M B₂ σ := fun σ ⟨S, hσS, hS⟩ =>
    ⟨S, hσS, hSup S hS⟩
  exact ⟨hBB, hER, hBel, hSup, hNm⟩

/-- `Lcoll_nice_sub_d` 随条件集包含关系 `B₁ ⊆ B₂` 单调保持。 -/
theorem lcoll_on_sub_nice_l {M : Structure.{u}} (hKP : M.Models KP)
    {e₀ κ B₁ B₂ τ : M.Domain} (hSubB : M.MemberSubset B₁ B₂)
    (hNice : Lcoll_nice_sub_d M e₀ κ B₁ τ) :
    Lcoll_nice_sub_d M e₀ κ B₂ τ := fun w hw => by
  obtain_dep ⟨α, s, q, hα, hs, hqB₁, _, hKp⟩ := hNice w hw
  have hqB₂ := hSubB q hqB₁
  exact_pack ⟨α, s, q, hα, hs, hqB₂, fun hEq => KP.mem_irrefl_d hKP B₂ (hEq ▸ hqB₂), hKp⟩

end UniquenessAndSub

section InaccMembership

/-- 不可达基数 `δ > κ > ω` 的累积层 `V_δ` 包含任意 `J ⊆ δ` 的坍缩条件本身，且任意真初段
    `J ⊆ α ∈ δ` 上的完整偏序 `(B_J, R_J)` 均作为集合元素落入 `V_δ`。 -/
theorem lcoll_on_inacc_v_mem_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ δ V_δ : M.Domain}
    (hω : M.IsOmega ω) (hωδ : M.mem ω δ)
    (hReg : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ)
    (hStr : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ)
    (hκδ : M.mem κ δ)
    (hVδ : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ V_δ) :
    (∀ J B_J R_J, M.MemberSubset J δ →
      Lcoll_on_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ J B_J R_J →
      M.MemberSubset B_J V_δ) ∧
    (∀ α J B_J R_J, M.mem α δ → M.MemberSubset J α →
      Lcoll_on_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ J B_J R_J →
      M.mem B_J V_δ ∧ M.mem R_J V_δ) := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  have hHδ := ZFC.inaccessible_hereditary_l I hZFC hω hωδ hReg hStr hVδ
  have hPart1 : ∀ J B_J R_J, M.MemberSubset J δ → Lcoll_on_d I ω κ J B_J R_J →
      M.MemberSubset B_J V_δ := by
    intro J B_J _ hJδ hCol p hp
    obtain_dep ⟨hf, hdom, hcnt⟩ := (hCol.1 p).mp hp
    refine ZFC.h_small_closed_l I hZFC hω hReg hωδ hHδ (fun w hw => ?_) hωδ hcnt
    obtain_dep ⟨u, y, hCode⟩ := hf.1 w hw
    have hKw := (fac_kpair_iff_l hZF.1 I w u y).mp hCode
    obtain_dep ⟨ξ, γ, hKu, hξ, hγ, hy⟩ := hdom u y ⟨w, hCode, hw⟩
    have hξδ : M.mem ξ δ := hJδ ξ hξ
    have hγδ : M.mem γ δ := hReg.isCardinal.1.transitive κ hκδ γ hγ
    have hyδ : M.mem y δ := hReg.isCardinal.1.transitive ξ hξδ y hy
    have hξV : M.mem ξ V_δ := ZF.v_ordinal_mem_l I hZF hVδ hξδ
    have hγV : M.mem γ V_δ := ZF.v_ordinal_mem_l I hZF hVδ hγδ
    have hyV : M.mem y V_δ := ZF.v_ordinal_mem_l I hZF hVδ hyδ
    have huV : M.mem u V_δ := ZFC.h_kpair_l hZFC hω hReg hωδ hHδ hKu hξV hγV
    exact ZFC.h_kpair_l hZFC hω hReg hωδ hHδ hKw huV hyV
  refine ⟨hPart1, fun α J B_J R_J hαδ hJα hCol => ?_⟩
  have hαV : M.mem α V_δ := ZF.v_ordinal_mem_l I hZF hVδ hαδ
  have hκV : M.mem κ V_δ := ZF.v_ordinal_mem_l I hZF hVδ hκδ
  obtain ⟨U_α, hUα⟩ := KP.exists_union hKP α
  have hUα_sub : M.MemberSubset U_α α := fun y hy => by
    obtain_dep ⟨ξ, hξα, hyξ⟩ := (hUα y).mp hy
    exact (hReg.isCardinal.1.mem hαδ).transitive ξ hξα y hyξ
  have hUαV : M.mem U_α V_δ := v_subset_mem_l I hVδ hαV hUα_sub
  obtain_dep ⟨AxK, hAxK⟩ := ZF.exists_cartesianProduct hZF I α κ
  have hAxKV : M.mem AxK V_δ := ZFC.h_product_l hZFC hω hReg hωδ hHδ hαV hκV hAxK
  obtain_dep ⟨Prod, hProd⟩ := ZF.exists_cartesianProduct hZF I AxK U_α
  have hProdV : M.mem Prod V_δ := ZFC.h_product_l hZFC hω hReg hωδ hHδ hAxKV hUαV hProd
  obtain_dep ⟨P_prod, hPprod⟩ := ZF.exists_powerSet hZF Prod
  have hPprodV : M.mem P_prod V_δ := v_power_mem_l I hVδ hReg.isLimitOrdinal hProdV hPprod
  have hBV : M.mem B_J V_δ := v_subset_mem_l I hVδ hPprodV fun p hp => (hPprod p).mpr fun w hw => by
    obtain_dep ⟨hf, hdom, _⟩ := (hCol.1 p).mp hp
    obtain_dep ⟨u, y, hCode⟩ := hf.1 w hw
    have hKw := (fac_kpair_iff_l hZF.1 I w u y).mp hCode
    obtain_dep ⟨ξ, γ, hKu, hξJ, hγ, hy⟩ := hdom u y ⟨w, hCode, hw⟩
    have hξα : M.mem ξ α := hJα ξ hξJ
    have huAxK : M.mem u AxK := (hAxK u).mpr ⟨ξ, hξα, γ, hγ, (fac_kpair_iff_l hZF.1 I u ξ γ).mpr hKu⟩
    have hyU : M.mem y U_α := (hUα y).mpr ⟨ξ, hξα, hy⟩
    exact (hProd w).mpr ⟨u, huAxK, y, hyU, (fac_kpair_iff_l hZF.1 I w u y).mpr hKw⟩
  obtain_dep ⟨BxB, hBxB⟩ := ZF.exists_cartesianProduct hZF I B_J B_J
  have hBxBV : M.mem BxB V_δ := ZFC.h_product_l hZFC hω hReg hωδ hHδ hBV hBV hBxB
  have hRV : M.mem R_J V_δ := v_subset_mem_l I hVδ hBxBV fun v hv => by
    obtain_dep ⟨p, q, hKv⟩ := hCol.2.1 v hv
    obtain_dep ⟨hp, hq, _⟩ := (hCol.2.2 p q).mp ⟨v, hKv, hv⟩
    exact (hBxB v).mpr ⟨p, hp, q, hq, (fac_kpair_iff_l hZF.1 I v p q).mpr hKv⟩
  exact ⟨hBV, hRV⟩

end InaccMembership

section FactorNameAgreement

private theorem fac_kpair_map_l {M₁ M₂ : Structure.{u}}
    (f : M₁.Domain → M₂.Domain)
    (hf : ∀ a y, M₂.mem y (f a) ↔ ∃ x, M₁.mem x a ∧ f x = y)
    {p x y : M₁.Domain} (hKp : KPair_d M₁ p x y) :
    KPair_d M₂ (f p) (f x) (f y) := by
  obtain_dep ⟨s, t, hs, ht, hp⟩ := hKp
  refine ⟨f s, f t, fun u => (hf s u).trans ?_, fun u => (hf t u).trans ?_, fun u => (hf p u).trans ?_⟩
  · exact ⟨fun ⟨a, ha, hau⟩ => hau ▸ congrArg f ((hs a).mp ha),
      fun h => ⟨x, (hs x).mpr rfl, h.symm⟩⟩
  · exact ⟨fun ⟨a, ha, hau⟩ => ((ht a).mp ha).elim
        (fun e => Or.inl (hau ▸ congrArg f e)) (fun e => Or.inr (hau ▸ congrArg f e)),
      fun h => h.elim (fun e => ⟨x, (ht x).mpr (Or.inl rfl), e.symm⟩)
        (fun e => ⟨y, (ht y).mpr (Or.inr rfl), e.symm⟩)⟩
  · exact ⟨fun ⟨a, ha, hau⟩ => ((hp a).mp ha).elim
        (fun e => Or.inl (hau ▸ congrArg f e)) (fun e => Or.inr (hau ▸ congrArg f e)),
      fun h => h.elim (fun e => ⟨s, (hp s).mpr (Or.inl rfl), e.symm⟩)
        (fun e => ⟨t, (hp t).mpr (Or.inr rfl), e.symm⟩)⟩

private theorem fac_entry_map_l {M₁ M₂ : Structure.{u}}
    (f : M₁.Domain → M₂.Domain)
    (hf : ∀ a y, M₂.mem y (f a) ↔ ∃ x, M₁.mem x a ∧ f x = y)
    {a b F : M₁.Domain} (hEnt : Entry_d M₁ a b F) :
    Entry_d M₂ (f a) (f b) (f F) := by
  obtain_dep ⟨p, hKp, hpF⟩ := hEnt
  exact ⟨f p, fac_kpair_map_l f hf hKp, (hf F (f p)).mpr ⟨p, hpF, rfl⟩⟩

private theorem fac_kpair_iso_iff_l {E₁ E₂ : Structure.{u}}
    (φ : E₁.Domain → E₂.Domain)
    (hMem : ∀ x y, E₁.mem x y ↔ E₂.mem (φ x) (φ y))
    (hInj : Function.Injective φ) (hSurj : Function.Surjective φ)
    {p x y : E₁.Domain} :
    KPair_d E₁ p x y ↔ KPair_d E₂ (φ p) (φ x) (φ y) := by
  have hIsoMem a w : E₂.mem w (φ a) ↔ ∃ u, E₁.mem u a ∧ φ u = w :=
    ⟨fun hw => let ⟨u, hu⟩ := hSurj w; ⟨u, (hMem u a).mpr (hu ▸ hw), hu⟩,
     fun ⟨u, hu, huw⟩ => huw ▸ (hMem u a).mp hu⟩
  constructor
  · exact fac_kpair_map_l φ hIsoMem
  · intro ⟨s₂, t₂, hs₂, ht₂, hp₂⟩
    obtain ⟨s₁, rfl⟩ := hSurj s₂
    obtain ⟨t₁, rfl⟩ := hSurj t₂
    refine ⟨s₁, t₁, fun u => (hMem u s₁).trans ((hs₂ (φ u)).trans hInj.eq_iff),
      fun u => (hMem u t₁).trans ((ht₂ (φ u)).trans (or_congr hInj.eq_iff hInj.eq_iff)),
      fun u => (hMem u p).trans ((hp₂ (φ u)).trans (or_congr hInj.eq_iff hInj.eq_iff))⟩

private theorem fac_entry_iso_iff_l {E₁ E₂ : Structure.{u}}
    (φ : E₁.Domain → E₂.Domain)
    (hMem : ∀ x y, E₁.mem x y ↔ E₂.mem (φ x) (φ y))
    (hInj : Function.Injective φ) (hSurj : Function.Surjective φ)
    {a b F : E₁.Domain} :
    Entry_d E₁ a b F ↔ Entry_d E₂ (φ a) (φ b) (φ F) :=
  ⟨fun ⟨p, hKp, hpF⟩ => ⟨φ p, (fac_kpair_iso_iff_l φ hMem hInj hSurj).mp hKp, (hMem p F).mp hpF⟩,
   fun ⟨p₂, hKp₂, hp₂F⟩ => by
     obtain ⟨p, rfl⟩ := hSurj p₂
     exact ⟨p, (fac_kpair_iso_iff_l φ hMem hInj hSurj).mpr hKp₂, (hMem p F).mpr hp₂F⟩⟩

/-- 在 `Coll(ω₁, < δ)` 按 `α ⊆ δ` 分解的扩张中，任何 `B_α`-名字 `σ` 的大扩张求值
    经同构 `φ` 后与中间扩张求值再嵌入 `e_T` 完全重合：`φ([σ]_{G_δ}) = e_T([σ]_{G_α})`。 -/
theorem lcoll_factor_name_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ α δ B_δ R_δ B_α R_α : M.Domain}
    (hSub : M.MemberSubset α δ)
    (hColδ : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ δ B_δ R_δ)
    (hColα : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ α B_α R_α)
    {G_δ G_α : M.Domain → Prop}
    (hGδ : Generic_d M B_δ R_δ B_δ G_δ) (hGα : Generic_d M B_α R_α B_α G_α)
    (hAgree : ∀ q, M.mem q B_α → (G_α q ↔ G_δ q))
    {b_δ : M.Domain} (hbδ : G_δ b_δ)
    (e_δ : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).Domain)
    (hv_δ : ∀ a s, Check_d M b_δ a s → Qval_d M B_δ R_δ B_δ G_δ s (e_δ a))
    {b_α : M.Domain} (hbα : G_α b_α)
    (e_α : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).Domain)
    (hi_α : Function.Injective e_α)
    (he_α : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).mem y (e_α a) ↔ ∃ x, M.mem x a ∧ e_α x = y)
    (hv_α : ∀ a s, Check_d M b_α a s → Qval_d M B_α R_α B_α G_α s (e_α a))
    {E_T : Structure.{u}} (hET_ZF : E_T.Models ZF)
    (φ : (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).Domain → E_T.Domain)
    (hφMem : ∀ x y, (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).mem x y ↔ E_T.mem (φ x) (φ y))
    (hφInj : Function.Injective φ) (hφSurj : Function.Surjective φ)
    (e_T : (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).Domain → E_T.Domain)
    (hi_T : Function.Injective e_T)
    (he_T : ∀ a y, E_T.mem y (e_T a) ↔ ∃ x, (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).mem x a ∧ e_T x = y)
    (hGrd : ∀ a, φ (e_δ a) = e_T (e_α a))
    {σ : M.Domain} (hσ : Name_d M B_α σ)
    {y_δ : (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).Domain}
    {y_α : (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).Domain}
    (hyδ : Qval_d M B_δ R_δ B_δ G_δ σ y_δ)
    (hyα : Qval_d M B_α R_α B_α G_α σ y_α) :
    φ y_δ = e_T y_α := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let E_δ := extension_l M hZF B_δ R_δ B_δ G_δ
  let E_α := extension_l M hZF B_α R_α B_α G_α
  have O_δ := (lcoll_on_order_l hZF hColδ).1
  have O_α := (lcoll_on_order_l hZF hColα).1
  have hbδB : M.mem b_δ B_δ := (hGδ.proper b_δ hbδ).1
  have hbαB : M.mem b_α B_α := (hGα.proper b_α hbα).1
  obtain_dep ⟨_, _, _, hSubSup, hSubNm⟩ := lcoll_on_sub_l hKP hSub hColα hColδ
  obtain_dep ⟨S, hσS, hS⟩ := hσ
  have hSδ : Supp_d M B_δ S := hSubSup S hS
  obtain_dep ⟨V_δ, _, hVδ_spec⟩ := support_values_l (O := O_δ) hZF hGδ hbδB hSδ e_δ hv_δ
  obtain_dep ⟨V_α, hPairs_α, hVα_spec⟩ := support_values_l (O := O_α) hZF hGα hbαB hS e_α hv_α
  let W₁ : E_T.Domain := φ V_δ
  let W₂ : E_T.Domain := e_T V_α
  let e_comb : M.Domain → E_T.Domain := fun x => e_T (e_α x)
  have hi_comb : Function.Injective e_comb := fun x₁ x₂ h => hi_α (hi_T h)
  have he_comb : ∀ a y, E_T.mem y (e_comb a) ↔ ∃ x, M.mem x a ∧ e_comb x = y := fun a y =>
    (he_T (e_α a) y).trans ⟨fun ⟨w, hw, hwy⟩ => by
        obtain ⟨x, hx, rfl⟩ := (he_α a w).mp hw
        exact ⟨x, hx, hwy⟩,
      fun ⟨x, hx, hxy⟩ => ⟨e_α x, (he_α a (e_α x)).mpr ⟨x, hx, rfl⟩, hxy⟩⟩
  have hW₁_of t (ht : M.mem t S) {u} (hu : Qval_d M B_δ R_δ B_δ G_δ t u) :
      Entry_d E_T (e_comb t) (φ u) W₁ := by
    dsimp only [e_comb]
    rw [← hGrd t]
    exact (fac_entry_iso_iff_l φ hφMem hφInj hφSurj).mp ((hVδ_spec (e_δ t) u).mpr ⟨t, ht, rfl, hu⟩)
  have hW₁_to t (ht : M.mem t S) {u₁} (hu₁ : Entry_d E_T (e_comb t) u₁ W₁) :
      ∃ y₁, Qval_d M B_δ R_δ B_δ G_δ t y₁ ∧ φ y₁ = u₁ := by
    obtain ⟨u₀, rfl⟩ := hφSurj u₁
    have hEntδ : Entry_d E_δ (e_δ t) u₀ V_δ :=
      (fac_entry_iso_iff_l φ hφMem hφInj hφSurj).mpr ((hGrd t).symm ▸ hu₁)
    obtain_dep ⟨s, _, hsEq, hqs⟩ := (hVδ_spec (e_δ t) u₀).mp hEntδ
    have hs_eq : s = t := hi_comb ((hGrd s).symm.trans (congrArg φ hsEq |>.trans (hGrd t)))
    exact ⟨u₀, hs_eq ▸ hqs, rfl⟩
  have hW₂_of t (ht : M.mem t S) {u} (hu : Qval_d M B_α R_α B_α G_α t u) :
      Entry_d E_T (e_comb t) (e_T u) W₂ :=
    fac_entry_map_l e_T he_T ((hVα_spec (e_α t) u).mpr ⟨t, ht, rfl, hu⟩)
  have hW₂_to t (_ : M.mem t S) {u₂} (hu₂ : Entry_d E_T (e_comb t) u₂ W₂) :
      ∃ y₂, Qval_d M B_α R_α B_α G_α t y₂ ∧ e_T y₂ = u₂ := by
    obtain_dep ⟨q, hKq, hqW₂⟩ := hu₂
    obtain ⟨q₀, hq₀V, rfl⟩ := (he_T V_α q).mp hqW₂
    obtain_dep ⟨a, b, hKq₀⟩ := hPairs_α q₀ hq₀V
    have hKe : KPair_d E_T (e_T q₀) (e_T a) (e_T b) := fac_kpair_map_l e_T he_T hKq₀
    obtain_dep ⟨hEa, hEb⟩ := kpair_injective_l E_T hKq hKe
    have ha : e_α t = a := hi_T hEa
    subst a
    obtain_dep ⟨s, _, hsEq, hqs⟩ := (hVα_spec (e_α t) b).mp ⟨q₀, hKq₀, hq₀V⟩
    exact ⟨b, (hi_α hsEq) ▸ hqs, hEb.symm⟩
  let ρInd : Env E_T 3 := ((⟨Fin.elim0, fun _ => e_comb S⟩ : Env E_T 0).push (e_comb S)).push W₁ |>.push W₂
  let φInd : UnarySchema 3 := {
    code := closedₛ .imp (.mem .newest (.bound 3)) (.forallE (.forallE
      (.imp (.conj (entry_m (.bound 2) (.bound 1) (.bound 4)) (entry_m (.bound 2) .newest (.bound 3)))
        (Definitional.Project.Formula.extensionalEq (.bound 1) .newest)))) }
  have hInd_sat z : φInd.denote ρInd z ↔
      (E_T.mem z (e_comb S) → ∀ u₁ u₂, Entry_d E_T z u₁ W₁ → Entry_d E_T z u₂ W₂ → u₁ = u₂) := by
    simp only [schema_eval, φInd, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_forall_iff, Formula.satisfies_conj_iff, entry_sat_l E_T hET_ZF.1,
      Formula.satisfies_extensionalEq_iff_eq hET_ZF.1, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push]
    exact imp_congr_right fun _ => forall₂_congr fun _ _ => and_imp
  have hET_ind : Mem_ind_d E_T := ZF.mem_ind_l E_T hET_ZF (kpair_interpretation_l E_T hET_ZF.1 (KP.exists_pair (ZF.modelsKP hET_ZF)))
  have hAll := entry_ind_l hET_ind φInd ρInd (fun z ih => (hInd_sat z).mpr (fun hzS u₁ u₂ hEnt₁ hEnt₂ => by
    obtain ⟨t, htS, rfl⟩ := (he_comb S z).mp hzS
    obtain ⟨y₁, hy₁, rfl⟩ := hW₁_to t htS hEnt₁
    obtain ⟨y₂, hy₂, rfl⟩ := hW₂_to t htS hEnt₂
    refine hET_ZF.1.eq_of_same_members (φ y₁) (e_T y₂) fun w => ⟨fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨w₀, rfl⟩ := hφSurj w
      have hw₀y₁ : E_δ.mem w₀ y₁ := (hφMem w₀ y₁).mpr hw
      obtain_dep ⟨s, p, hEnt_spt, hpGδ, hsw₀⟩ := (qval_mem_l O_δ hZF hGδ hy₁).mp hw₀y₁
      obtain ⟨hsS, hpBα⟩ := supp_entry_l M hS htS hEnt_spt
      have hpGα : G_α p := (hAgree p hpBα).mpr hpGδ
      obtain_dep ⟨s_val, hs_val⟩ := name_value_l (R := R_α) (z := B_α) (U := G_α) (⟨S, hsS, hS⟩ : Name_d M B_α s)
      have hSubEnt := fac_entry_map_l e_comb he_comb hEnt_spt
      have hSubEq := (hInd_sat (e_comb s)).mp (ih (e_comb s) (e_comb p) hSubEnt)
        ((he_comb S (e_comb s)).mpr ⟨s, hsS, rfl⟩) (φ w₀) (e_T s_val)
        (hW₁_of s hsS hsw₀) (hW₂_of s hsS hs_val)
      have hs_in_y₂ : E_α.mem s_val y₂ :=
        (qval_mem_l O_α hZF hGα hy₂).mpr ⟨s, p, hEnt_spt, hpGα, hs_val⟩
      exact hSubEq ▸ (he_T y₂ (e_T s_val)).mpr ⟨s_val, hs_in_y₂, rfl⟩
    · obtain ⟨w₀, hw₀y₂, rfl⟩ := (he_T y₂ w).mp hw
      obtain_dep ⟨s, p, hEnt_spt, hpGα, hsw₀⟩ := (qval_mem_l O_α hZF hGα hy₂).mp hw₀y₂
      obtain ⟨hsS, hpBα⟩ := supp_entry_l M hS htS hEnt_spt
      have hpGδ : G_δ p := (hAgree p hpBα).mp hpGα
      obtain_dep ⟨s_val, hs_val⟩ := name_value_l (R := R_δ) (z := B_δ) (U := G_δ)
        (hSubNm s ⟨S, hsS, hS⟩ : Name_d M B_δ s)
      have hSubEnt := fac_entry_map_l e_comb he_comb hEnt_spt
      have hSubEq := (hInd_sat (e_comb s)).mp (ih (e_comb s) (e_comb p) hSubEnt)
        ((he_comb S (e_comb s)).mpr ⟨s, hsS, rfl⟩) (φ s_val) (e_T w₀)
        (hW₁_of s hsS hs_val) (hW₂_of s hsS hsw₀)
      have hs_in_y₁ : E_δ.mem s_val y₁ :=
        (qval_mem_l O_δ hZF hGδ hy₁).mpr ⟨s, p, hEnt_spt, hpGδ, hs_val⟩
      exact hSubEq ▸ (hφMem s_val y₁).mp hs_in_y₁))
  exact (hInd_sat (e_comb σ)).mp (hAll (e_comb σ)) ((he_comb S (e_comb σ)).mpr ⟨σ, hσS, rfl⟩)
    (φ y_δ) (e_T y_α) (hW₁_of σ hσS hyδ) (hW₂_of σ hσS hyα)

/-- 对 `Ns_nice_array_d` 中按初段 `α ⊆ δ` 全部落入 `B_α`-名称层的第 `n` 行 `F_n`，
    构造其初段族的规范 `B_α`-名字 `A_α`，并保证在任意 `G_δ` 向 `G_α` 的分解下与大扩张中各成员完全同构对齐。 -/
theorem lcoll_factor_nice_family_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ α δ e₀ B_α R_α B_δ R_δ F_row : M.Domain}
    (hSub : M.MemberSubset α δ)
    (hColδ : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ δ B_δ R_δ)
    (hColα : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ α B_α R_α)
    (he₀Bα : M.mem e₀ B_α)
    (hNice : ∀ ξ τ, M.mem ξ α → Entry_d M ξ τ F_row → Lcoll_nice_sub_d M e₀ κ B_α τ) :
    ∃ A_α, Ns_nice_fam_name_d M e₀ α F_row A_α ∧ Name_d M B_α A_α ∧
      (∀ (G_δ G_α : M.Domain → Prop),
        Generic_d M B_δ R_δ B_δ G_δ → Generic_d M B_α R_α B_α G_α →
        (∀ q, M.mem q B_α → (G_α q ↔ G_δ q)) → G_α e₀ →
        ∀ {b_δ : M.Domain}, G_δ b_δ →
        ∀ (e_δ : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).Domain),
        (∀ a s, Check_d M b_δ a s → Qval_d M B_δ R_δ B_δ G_δ s (e_δ a)) →
        ∀ {b_α : M.Domain}, G_α b_α →
        ∀ (e_α : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).Domain),
        Function.Injective e_α →
        (∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).mem y (e_α a) ↔ ∃ x, M.mem x a ∧ e_α x = y) →
        (∀ a s, Check_d M b_α a s → Qval_d M B_α R_α B_α G_α s (e_α a)) →
        ∀ {E_T : Structure.{u}}, E_T.Models ZF →
          ∀ (φ : (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).Domain → E_T.Domain),
        (∀ x y, (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).mem x y ↔ E_T.mem (φ x) (φ y)) →
        Function.Injective φ → Function.Surjective φ →
        ∀ (e_T : (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).Domain → E_T.Domain),
        Function.Injective e_T →
        (∀ a y, E_T.mem y (e_T a) ↔ ∃ x, (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).mem x a ∧ e_T x = y) →
        (∀ a, φ (e_δ a) = e_T (e_α a)) →
        ∀ ξ τ y_δ y_α, M.mem ξ α → Entry_d M ξ τ F_row →
          Qval_d M B_δ R_δ B_δ G_δ τ y_δ → Qval_d M B_α R_α B_α G_α τ y_α →
          φ y_δ = e_T y_α ∧
          ∀ η, M.mem η κ →
            ((extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).mem (e_α η) y_α ↔
             (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).mem (e_δ η) y_δ)) := by
  let hZF := ZFC.models_zf_l hZFC
  obtain ⟨A_α, hFam⟩ := ns_nice_fam_name_exists_l hZF e₀ α F_row
  refine ⟨A_α, hFam, ns_nice_fam_name_name_l hZF he₀Bα hNice hFam, ?_⟩
  intro G_δ G_α hGδ hGα hAgree _ b_δ hbδ e_δ hv_δ b_α hbα e_α hi_α he_α hv_α E_T hET φ hφMem hφInj hφSurj
    e_T hi_T he_T hGrd ξ τ y_δ y_α hξ hEnt hyδ hyα
  have hτName := lcoll_nice_sub_name_l hZF he₀Bα (hNice ξ τ hξ hEnt)
  have hEq : φ y_δ = e_T y_α :=
    lcoll_factor_name_l hZFC hSub hColδ hColα hGδ hGα hAgree hbδ e_δ hv_δ
      hbα e_α hi_α he_α hv_α hET φ hφMem hφInj hφSurj e_T hi_T he_T hGrd hτName hyδ hyα
  refine ⟨hEq, fun η _ => ?_⟩
  constructor
  · intro hη
    exact (hφMem (e_δ η) y_δ).mpr (hEq ▸ hGrd η ▸ (he_T y_α (e_T (e_α η))).mpr ⟨e_α η, hη, rfl⟩)
  · intro hη
    have hηT : E_T.mem (e_T (e_α η)) (e_T y_α) := hEq ▸ (hGrd η) ▸ (hφMem (e_δ η) y_δ).mp hη
    obtain_dep ⟨w, hw, hwe⟩ := (he_T y_α (e_T (e_α η))).mp hηT
    exact (hi_T hwe) ▸ hw

end FactorNameAgreement

end YesMetaZFC.SetTheory.Pmax.Prep