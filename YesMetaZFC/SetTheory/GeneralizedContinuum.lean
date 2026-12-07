import YesMetaZFC.SetTheory.Continuum
import YesMetaZFC.SetTheory.Card.Aleph.Basic
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 原对象语言的广义连续统假设

以 P(κ) 与 κ 的 Hartogs 数等势表达 2^κ=κ⁺。幂集的 Hartogs 上界已经足够：
该上界使幂集可良序，Cantor 排除更小序型，故从上界到等势只需 ZF。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u

section
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate GCH_d / gch_m[𝒞] () bound in M using I :=
  ⟪∀ ω κ P θ, Formula.satisfies_isOmega_iff(ω) → Formula.satisfies_isInfiniteCardinal_iff(ω, κ) →
    Formula.satisfies_isPowerSet_iff(P, κ) → Hartogs_d(θ, κ) → Formula.satisfies_equinumerous_iff(P, θ)⟫

end

noncomputable def gch_sentence_l (𝒞 : OrderedPairConvention) : Sentence := ⟨gch_m 𝒞, gch_m_freeClosed 𝒞⟩
noncomputable def ZFC_GCH (𝒞 : OrderedPairConvention) : Theory := fun s => ZFC s ∨ s = gch_sentence_l 𝒞

/-- 幂集可嵌入源集的 Hartogs 数时，二者等势；无须选择公理。 -/
theorem ZF.hartogs_power_eq_l {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZF : M.Models ZF) {X P θ} (hP : M.IsPowerSetOf P X) (hθ : M.IsHartogsNumber I θ X)
    (hb : M.CardinalLessOrEqual I P θ) : M.Equinumerous I P θ := by
  obtain ⟨F, hF⟩ := hb
  obtain ⟨S, hS⟩ := ZF.exists_range_of_setFunction hZF I hF.1.1 hF.1.2.1
  have hs : M.MemberSubset S θ := fun y hy => (hS y).mp hy |>.elim fun _ hx => hF.1.output_mem_of_pairMember hx
  have hf : M.IsSetBijectionFromTo I F P S := by
    refine ⟨⟨⟨hF.1.1, hF.1.2.1, fun x hx => ?_⟩, hF.2⟩, fun y hy => ?_⟩
    · obtain_dep ⟨y, _, hxy⟩ := hF.1.2.2 x hx
      exact ⟨y, (hS y).mpr ⟨x, hxy⟩, hxy⟩
    · obtain ⟨x, hxy⟩ := (hS y).mp hy
      exact ⟨x, hF.1.input_mem_of_pairMember hxy, hxy⟩
  obtain_dep ⟨R, a, _, ho, ht⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal hZF I hθ.1 hs
  have ha := ht.isOrdinal hZF I ho
  have eq : M.Equinumerous I P a := (show M.Equinumerous I P S from ⟨F, hf⟩).trans hZF I (ht.equinumerous hZF I ho)
  rcases ha.trichotomy hZF.1 hθ.1 (KP.difference_exists_d (ZF.modelsKP hZF))
      (KP.intersection_exists_d (ZF.modelsKP hZF) a θ) with same | hal | hla
  · exact hZF.1.eq_of_same_members a θ same ▸ eq
  · obtain ⟨G, hG⟩ := eq
    obtain ⟨H, hH⟩ := (hθ.2 a ha).mp hal
    have hc := ZF.cardinalLess_powerSet hZF I hP
    exact (hc.2 (ZF.equinumerous_of_cardinalLessOrEqual hZF I hc.1
      (ZF.exists_compositionInjection hZF I hG.1 hH))).elim
  · obtain ⟨G, hG⟩ := ZF.exists_inclusionInjection hZF I (ha.transitive θ hla)
    obtain ⟨H, hH⟩ := eq.symm hZF I
    exact ZF.equinumerous_of_cardinalLessOrEqual hZF I ⟨F, hF⟩
      (ZF.exists_compositionInjection hZF I hG hH.1)

/-- 从 GCH 实例直接取得内部幂集、后继基数及二者间的双射图。 -/
theorem ZF.gch_power_l {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZF : M.Models ZF) (hg : GCH_d I) {ω κ} (hω : M.IsOmega ω) (hκ : M.IsInfiniteCardinal I ω κ) :
    ∃ P θ F, M.IsPowerSetOf P κ ∧ M.IsHartogsNumber I θ κ ∧ M.IsSetBijectionFromTo I F P θ := by
  obtain ⟨P, hP⟩ := ZF.exists_powerSet hZF κ
  obtain ⟨θ, hθ⟩ := ZF.exists_hartogsNumber hZF I κ
  obtain ⟨F, hF⟩ := hg ω κ P θ hω hκ hP hθ
  exact_pack ⟨P, θ, F, hP, hθ, hF⟩

end YesMetaZFC.SetTheory
