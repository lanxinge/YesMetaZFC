import YesMetaZFC.SetTheory.Card.Properties.Regularity
import YesMetaZFC.SetTheory.Card.Aleph.Multiplication
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 内部后继基数的正则性

若 μ⁺ 有长度不超过 μ 的共尾序列，其值域由不超过 μ 个大小不超过 μ 的序数
组成；内部选择和 μ×μ≈μ 会把 μ⁺ 单射回 μ，与 Hartogs 性矛盾。
-/

namespace YesMetaZFC.SetTheory.ZFC
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem hartogs_regular_l (hZFC : M.Models ZFC) {ω μ κ} (hω : M.IsOmega ω)
    (hμ : M.IsInfiniteCardinal I ω μ) (hκ : M.IsHartogsNumber I κ μ) : M.IsRegularCardinal I κ := by
  have hZF := models_zf_l hZFC
  have hw := ZF.omega_cardinal_l I hZF hω
  have hk := hκ.isCardinal hZF I
  obtain ⟨J, hJ⟩ := ZF.exists_identityBijection hZF I μ
  have hμκ := (hκ.2 μ hμ.1.1).mpr ⟨J, hJ.1⟩
  obtain ⟨K, hK⟩ := ZF.exists_inclusionInjection hZF I (hk.1.transitive.memberSubset hμκ)
  obtain ⟨W, hW⟩ := hμ.2
  have hlim := ZF.infiniteCardinal_isLimitOrdinal hZF I hω hw
    ⟨hk, ZF.exists_compositionInjection hZF I hW hK⟩
  refine ⟨hk, hlim.hasCofinalOrdinalSequence_self hZF I, fun δ ⟨F, hF⟩ => ?_⟩
  have hδ := hF.isIncreasing.1.1.1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) hk.1 hδ with he | hκδ | hδκ
  · exact Or.inl he
  · exact Or.inr hκδ
  · apply False.elim
    apply hκ.not_cardinalLessOrEqual (ZF.modelsKP hZF)
    obtain_dep ⟨A, hA, hU⟩ := hF.isLimit.2.2
    have hf := hF.isSetFunctionFromTo
    have hfA : M.IsSetFunctionFromTo I F δ A := ⟨hf.1, hf.2.1, fun i hi => by
      obtain_dep ⟨α, _, hiα⟩ := hf.2.2 i hi
      exact ⟨α, (hA α).mpr ⟨i, hiα⟩, hiα⟩⟩
    have hAμ := ZF.ordinal_image_bound_l I hZF hμ.1.1 ((hκ.2 δ hδ).mp hδκ) hfA
      (fun α hα => (hA α).mp hα |>.elim fun i hi => ⟨i, hf.input_mem_of_pairMember hi, hi⟩)
    obtain ⟨P, hP⟩ := ZF.exists_cartesianProduct hZF I μ μ
    obtain ⟨G, hG⟩ := union_bound_l I hZFC hAμ hU (fun α hα => by
      obtain ⟨i, hi⟩ := (hA α).mp hα
      have hακ := hf.output_mem_of_pairMember hi
      exact (hκ.2 α (hk.1.mem hακ)).mp hακ) hP
    obtain ⟨H, hH⟩ := ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication hZF I
      ⟨hμ.1, J, hJ⟩ hP (ZF.infiniteCardinal_selfMultiplication hZF I hω hw hμ)
    balance [ZF.exists_compositionInjection]

/-- 无限基数的基数后继正则。 -/
theorem cardinal_succ_regular_l (Z : M.Models ZFC) {ω μ κ} (hw : M.IsOmega ω)
    (mi : M.IsInfiniteCardinal I ω μ) (sc : M.IsCardinalSuccessor I κ μ) : M.IsRegularCardinal I κ := by
  let h := ZFC.models_zf_l Z
  exact hartogs_regular_l I Z hw mi ⟨sc.1.1, fun a ao =>
    ⟨ZF.cardinal_succ_bound_l I h sc, ZF.cardinal_succ_mem_l I h sc ao⟩⟩

end YesMetaZFC.SetTheory.ZFC
