import YesMetaZFC.SetTheory.Stationary.CountableSyntax
import YesMetaZFC.SetTheory.Stationary.FullProjection

/-! # 可数平稳集的上投影 -/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 全部内部可数子集构成的族平稳。 -/
theorem cs_all_exists_l (hZFC : M.Models ZFC) {ω : M.Domain} (hω : M.IsOmega ω) (X : M.Domain) :
    ∃ S Q, (∀ a, M.mem a Q ↔ M.MemberSubset a X ∧ M.CardinalLessOrEqual I a ω) ∧
      Cs_stationary_d I ω X S Q := by
  let hZF := ZFC.models_zf_l hZFC
  obtain ⟨S, hS⟩ := ZF.fseq_space_exists_l I hZF hω X
  obtain_dep ⟨Q, hQ, read⟩ := ZFC.cc_all_l I hZFC hω X
  obtain_dep ⟨o, ho, _⟩ := hω.1.1
  have empty {Y : M.Domain} : M.MemberSubset o Y := fun x hx => (ho x hx).elim
  have hoc : M.CardinalLessOrEqual I o ω := ZF.exists_inclusionInjection hZF I empty
  refine ⟨S, Q, read, ⟨hS, fun a ha => (hQ.members a ha).1, ⟨o, (read o).mpr ⟨empty, hoc⟩⟩, ?_⟩,
    fun a ha => (hQ.members a ha).2⟩
  intro F hF
  obtain_dep ⟨L, D, K, hL, hD, hK, closed⟩ := fs_label_l I hZF hω hF
  obtain_dep ⟨N, hN, _, hc⟩ := ZFC.fc_club_hull_l I hZFC hω hS hD hK hL hQ empty hoc
  exact ⟨N, hN, (closed N).mpr hc⟩

/-- 在全部可数子集上取交迹逆像，所得条件保持可数平稳性。 -/
theorem cs_lift_stationary_l (hZFC : M.Models ZFC) {ω X Y S T A B Q : M.Domain}
    (hω : M.IsOmega ω) (hA : Cs_stationary_d I ω X S A) (sub : M.MemberSubset X Y)
    (hT : Fseq_space_d I ω Y T)
    (hQ : ∀ z, M.mem z Q ↔ M.MemberSubset z Y ∧ M.CardinalLessOrEqual I z ω)
    (lift : Sp_lift_d X Q A B) : Cs_stationary_d I ω Y T B := by
  obtain ⟨a₀, ha₀⟩ := hA.1.2.2.1
  have haX := hA.1.2.1 a₀ ha₀
  have hB : M.mem a₀ B := (lift a₀).mpr ⟨(hQ a₀).mpr ⟨fun x hx => sub x (haX x hx), hA.2 a₀ ha₀⟩,
    a₀, ha₀, fun x => ⟨fun hx => ⟨hx, haX x hx⟩, And.left⟩⟩
  have member {z} (hz : M.mem z B) := (hQ z).mp ((lift z).mp hz).1
  refine ⟨⟨hT, fun _ hz => (member hz).1, ⟨a₀, hB⟩, fun F hF => ?_⟩, fun _ hz => (member hz).2⟩
  obtain_dep ⟨a, N, ha, cap, hNY, hc, count⟩ := fs_lift_closed_l I hZFC hω hA.1 sub hT hF
  exact ⟨N, (lift N).mpr ⟨(hQ N).mpr ⟨hNY, count (hA.2 a ha)⟩, a, ha, cap⟩, hc⟩

/-- 有限列空间、可数子集族及上投影条件均在地模型中构造。 -/
theorem cs_lift_exists_l (hZFC : M.Models ZFC) {ω X Y S A : M.Domain}
    (hω : M.IsOmega ω) (hA : Cs_stationary_d I ω X S A) (sub : M.MemberSubset X Y) :
    ∃ T Q B, (∀ z, M.mem z Q ↔ M.MemberSubset z Y ∧ M.CardinalLessOrEqual I z ω) ∧
      Sp_lift_d X Q A B ∧ Cs_stationary_d I ω Y T B := by
  let hZF := ZFC.models_zf_l hZFC
  obtain ⟨T, hT⟩ := ZF.fseq_space_exists_l I hZF hω Y
  obtain_dep ⟨Q, _, hQ⟩ := ZFC.cc_all_l I hZFC hω Y
  obtain ⟨B, lift⟩ := sp_lift_exists_l hZF X Q A
  exact_pack ⟨T, Q, B, hQ, lift, cs_lift_stationary_l I hZFC hω hA sub hT hQ lift⟩

end YesMetaZFC.SetTheory.Stationary
