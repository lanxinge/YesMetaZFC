import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.HomogeneityIteration

/-! # 正规测度对任意内部有限元数的齐化

先实际生成全部内部有限列及其幂集，再读取规范 ω 齐化表。
输入着色 R 只在有限列池上取迹；齐化结论仍针对原 R，不额外要求调用者
提供有限列池、齐化表或元数的外部标准性。有限元齐化本身只用 ZF。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

/-- 任意内部 n∈ω 和实际二色集合 R 都有同一测度中的齐性集。 -/
theorem mh_finite_l (hZF : M.Models ZF) {ω κ U n : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (normal : Nm_normal_d κ U) (hn : M.mem n ω) (R : M.Domain) :
    ∃ H, M.mem H U ∧ Mh_hom_d (kp_pair_l (ZF.modelsKP hZF)) n H R := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨S, hS⟩ := ZF.fseq_space_exists_l I hZF hω κ
  obtain ⟨P, hP⟩ := ZF.exists_powerSet hZF S
  obtain ⟨R', hR'⟩ := KP.intersection_exists_d (ZF.modelsKP hZF) R S
  have hrP := (hP R').mpr (fun s hs => ((hR' s).mp hs).2)
  obtain_dep ⟨V, Q, _, hQ, tables⟩ := mh_iteration_l hZF hω hκ hU normal hS hP
  obtain_dep ⟨F, _, hnF⟩ := hQ.2.1 n hn
  have table := tables n F hnF
  obtain_dep ⟨H, hHU, hrH⟩ := table.1.2.1 R' hrP
  refine ⟨H, hHU, ?_⟩
  rcases table.2 R' H hrH with pos | neg
  · exact Or.inl fun s hs hi => ((hR' s).mp (pos s hs hi)).1
  · refine Or.inr fun s hs hi hRs => neg s hs hi ((hR' s).mpr ⟨hRs, ?_⟩)
    exact (hS s).mpr ⟨n, hn,
      fn0_function_l (ZF.modelsKP hZF) (hs.mono_target_l (hU.1.1 H hHU))⟩

/-- 原有可测见证自动给正规测度及指定元数的实际齐性集。 -/
theorem measurable_finite_homogeneous_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hM : M.Models ZFDC) {ω κ n : M.Domain} (hω : M.IsOmega ω)
    (hm : Measurable_d I κ) (hn : M.mem n ω) (R : M.Domain) :
    ∃ U H, FilterZF.Maximal_d (ℳ := M) κ U ∧ Ed_nonprincipal_d U ∧
      Ed_complete_d κ κ U ∧ Nm_normal_d κ U ∧ M.mem H U ∧
        Mh_hom_d (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))) n H R := by
  obtain_dep ⟨U, hU, nonprincipal, complete, normal⟩ := measurable_normal_l I hM hm
  obtain_dep ⟨H, hH, homogeneous⟩ := mh_finite_l (ZFDC.models_zf_l hM) hω hm.1.1 hU normal hn R
  exact_pack ⟨U, H, hU, nonprincipal, complete, normal, hH, homogeneous⟩

end YesMetaZFC.SetTheory.LargeCardinal
