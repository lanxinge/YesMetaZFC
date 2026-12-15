import YesMetaZFC.SetTheory.Ord.Code.Pair
import YesMetaZFC.SetTheory.Card.Omega
import YesMetaZFC.SetTheory.Card.Aleph.Multiplication
import YesMetaZFC.Tactic.Witness.Let

/-! # 规范序数配对在内部自然数上的封闭性

自然数对的全部前驱落在某个内部有限方块；前驱序型因而仍属于 ω。
不把模型内部有限性替换为外部自然数归纳。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ oc_pair_natural_l (hZF : M.Models ZF) {ω a b c} (hω : M.IsOmega ω)
    (ha : M.mem a ω) (hb : M.mem b ω) (h : Oc_pair_d I a b c) : M.mem c ω := by
  let kp := ZF.modelsKP hZF
  let ow := hω.isOrdinal kp
  obtain_dep ⟨t, p, hp, hc⟩ := h
  letₛ X := ⟪ω × ω⟫ using I
  obtain_dep ⟨R, hr, ho⟩ := ZF.exists_canonicalOrdinalPairWellOrder hZF I ow hX
  have hpX := (hX p).mpr ⟨a, ha, b, hb, hp⟩
  have hv := oc_at_value_l I hZF ow hr hpX hc
  obtain_dep ⟨P, hP, he⟩ := hv.predecessorSet_equinumerous hZF I ho
  obtain_dep ⟨x, y, m, s, W, _, hx, hy, hm, hs, hW, hPW⟩ :=
    hr.predecessorSet_boundedByMaximumSquare hZF ow hpX hP
  obtain_dep ⟨s', hs', hsω⟩ := hω.1.2 m (hm.mem hx hy)
  have eq := Structure.SuccessorOf.eq hZF.1 hs hs'; subst s'
  obtain_dep ⟨n, hn, J, hJ⟩ := ZF.cartesianSquare_bounded_in_omega hZF I hω hsω hW
  obtain_dep ⟨F, hF⟩ := he.symm hZF I
  letₛ G := ⟪P ↪ W⟫ using I via hPW
  obtain_dep ⟨H, hH⟩ := ZF.exists_compositionInjection hZF I hG hJ
  obtain_dep ⟨K, hK⟩ := ZF.exists_compositionInjection hZF I hF.1 hH
  have hcO := oc_at_ordinal_l I hZF hc
  rcases KP.ordinal_trichotomy_l kp hcO ow with rfl | hcω | hωc
  · exact (ZF.omega_not_le_finite_l I hZF hω n hn ⟨K, hK⟩).elim
  · exact hcω
  · letₛ L := ⟪ω ↪ c⟫ using I via (hcO.transitive ω hωc)
    exact (ZF.omega_not_le_finite_l I hZF hω n hn (ZF.exists_compositionInjection hZF I hL hK)).elim

end YesMetaZFC.SetTheory
