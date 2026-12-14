import YesMetaZFC.SetTheory.Hereditary
import YesMetaZFC.SetTheory.Card.SmallUnion

/-! # 正则 H(χ) 的小集合闭性

对小族统一收集成员的传递闭包。正则性控制其实际并，追加原小族后得到一个
小传递容器，从而证明该小族本身属于 H(χ)。
-/

namespace YesMetaZFC.SetTheory.ZFC
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ h_small_closed_l (hZFC : M.Models ZFC) {ω χ H A μ} (hω : M.IsOmega ω)
    (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (hA : M.MemberSubset A H) (hμ : M.mem μ χ) (ha : M.CardinalLessOrEqual I A μ) : M.mem A H := by
  have hZF := models_zf_l hZFC
  have total x : ∃ T, Tc_d (M := M) x T := (ZF.tc_exists_l I hZF x).elim fun T hT => ⟨T, hT⟩
  obtainₛ C, hC, F, hF, hf := ⟪x ∈ A ↦ T | tc_sat_l(x, T)⟫ using I
  case unique => exact fun x _ S T hS hT => tc_unique_l hZF.1 hS hT
  have hCμ := ZF.ordinal_image_bound_l I hZF (hχ.isCardinal.1.mem hμ) ha hF (fun T hT => by
    obtain_dep ⟨x, hx, ht⟩ := (hC T).mp hT
    exact ⟨x, hx, (hf x T).mpr ⟨hx, ht⟩⟩)
  obtainₛ U, hU := ⟪⋃C⟫
  have hCt T (hT : M.mem T C) : M.TransitiveSet T := by
    obtain_dep ⟨x, _, hx⟩ := (hC T).mp hT
    exact hx.1
  have hUt : M.TransitiveSet U := by
    intro x hx y hy
    obtain_dep ⟨T, hTC, hxT⟩ := (hU x).mp hx
    exact (hU y).mpr ⟨T, hTC, by balance [hCt]⟩
  obtain_dep ⟨ν, hν, hu⟩ := small_union_l I hZFC hω hχ hωχ hμ hCμ hU (fun T hTC => by
    obtain_dep ⟨x, hxA, hxT⟩ := (hC T).mp hTC
    obtain_dep ⟨S, ν, hS, hν, hs⟩ := (hH x).mp (hA x hxA)
    have he := tc_unique_l hZF.1 hxT hS
    exact ⟨ν, hν, he.symm ▸ hs⟩)
  apply (hH A).mpr
  refine_balance [ZF.hmem_of_subset_l, hχ.isLimitOrdinal]
  intro x hx
  obtain ⟨T, hxT⟩ := total x
  exact (hU x).mpr ⟨T, (hC T).mpr ⟨x, hx, hxT⟩, hxT.2.1⟩

end YesMetaZFC.SetTheory.ZFC
