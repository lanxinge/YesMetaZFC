import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.Tactic.ObtainDep

/-! # 强极限基数以下的实际幂集大小界 -/
namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 严格小于一个序数的可良序集合，已有一个严格较小的序数单射界。 -/
theoremₛ ordinal_small_bound_l (hZF : M.Models ZF) {X κ} (hκ : M.IsOrdinal κ)
    (h : M.CardinalLess I X κ) : ∃ μ, M.mem μ κ ∧ M.CardinalLessOrEqual I X μ := by
  obtain ⟨F, hf⟩ := h.1
  obtainₛ S, hs := ⟪ranₛ(F)⟫
  have sub : M.MemberSubset S κ := fun y hy => ((hs y).mp hy).elim fun _ hx => hf.1.output_mem_of_pairMember hx
  have bij : M.IsSetBijectionFromTo I F X S := ⟨⟨⟨hf.1.1, hf.1.2.1, fun x hx =>
    (hf.1.2.2 x hx).imp fun y hy => ⟨(hs y).mpr ⟨x, hy.2⟩, hy.2⟩⟩, hf.2⟩,
      fun y hy => ((hs y).mp hy).imp fun x hx => ⟨hf.1.input_mem_of_pairMember hx, hx⟩⟩
  obtain_dep ⟨R, μ, _, ho, ht⟩ := exists_membershipWellOrderType_of_subsetOrdinal hZF I hκ sub
  have hm := ht.isOrdinal hZF I ho
  have eq := (show M.Equinumerous I X S from ⟨F, bij⟩).trans hZF I (ht.equinumerous hZF I ho)
  rcases KP.ordinal_trichotomy_l (modelsKP hZF) hm hκ with same | hμκ | hκμ
  · exact (h.2 (same ▸ eq)).elim
  · exact ⟨μ, hμκ, eq.elim fun g hg => ⟨g, hg.1⟩⟩
  · obtainₛ g, hg := ⟪κ ↪ μ⟫ using I via (hm.transitive κ hκμ)
    obtain ⟨k, hk⟩ := eq.symm hZF I
    exact (h.2 (equinumerous_of_cardinalLessOrEqual hZF I h.1 (exists_compositionInjection hZF I hg hk.1))).elim

/-- 单射沿直接像诱导幂集间的单射；空集情形不需另选基点。 -/
theoremₛ power_injection_l (hZF) {X Y P Q F}
    (hP : M.IsPowerSetOf P X) (hQ : M.IsPowerSetOf Q Y) (hf : M.IsSetInjectionFromTo I F X Y) :
    M.CardinalLessOrEqual I P Q := by
  obtainₛ G, fn, edge := ⟪A ∈ P ↦ B ∈ Q | ∀ y, y ∈ B ↔ ∃ x ∈ A, ⟨x, y⟩[_] ∈ F⟫ using I
  case total =>
    intro A _
    obtainₛ B, hb := ⟪y ∈ Y | ∃ x ∈ A, ⟨x, y⟩[_] ∈ F⟫
    exact ⟨B, fun y => (hb y).trans
      ⟨And.right, fun h => ⟨h.elim fun _ hx => hf.1.output_mem_of_pairMember hx.2, h⟩⟩⟩
  case unique => exact fun _ _ B C hb hc => hZF.1.eq_of_same_members B C fun y => (hb y).trans (hc y).symm
  case bound => exact fun _ B _ hb => (hQ B).mpr fun y hy =>
    ((hb y).mp hy).elim fun _ hx => hf.1.output_mem_of_pairMember hx.2
  refine ⟨G, fn, ?_⟩
  intro A B C ca cb
  obtain ⟨ha, hA⟩ := (edge A C).mp ca
  obtain ⟨hb, hB⟩ := (edge B C).mp cb
  have sub D E (hD : M.MemberSubset D X)
      (d : ∀ y, M.mem y C ↔ ∃ x, M.mem x D ∧ M.PairMember I x y F)
      (e : ∀ y, M.mem y C ↔ ∃ x, M.mem x E ∧ M.PairMember I x y F) : M.MemberSubset D E := by
    intro x hx
    obtain_dep ⟨y, _, hxy⟩ := hf.1.2.2 x (hD x hx)
    obtain_dep ⟨z, hz, hzy⟩ := (e y).mp ((d y).mpr ⟨x, hx, hxy⟩)
    exact hf.2 z x y hzy hxy ▸ hz
  exact hZF.1.eq_of_same_members A B fun x =>
    ⟨sub A B ((hP A).mp ha) hA hB x, sub B A ((hP B).mp hb) hB hA x⟩

theoremₛ strong_power_bound_l (hZF) {κ X μ P}
    (hκ : M.IsStrongLimitCardinal I κ) (hμ : M.mem μ κ) (hX : M.CardinalLessOrEqual I X μ)
    (hP) : ∃ ν, M.mem ν κ ∧ M.CardinalLessOrEqual I P ν := by
  obtainₛ Q, hQ := ⟪𝒫(μ)⟫
  obtain_dep ⟨ν, hν, g, hg⟩ := ordinal_small_bound_l I hZF hκ.1.1 (hκ.2 μ hμ Q hQ)
  obtain ⟨f, hf⟩ := hX
  obtain ⟨k, hk⟩ := power_injection_l I hZF hP hQ hf
  exact ⟨ν, hν, exists_compositionInjection hZF I hk hg⟩

end YesMetaZFC.SetTheory.ZF
