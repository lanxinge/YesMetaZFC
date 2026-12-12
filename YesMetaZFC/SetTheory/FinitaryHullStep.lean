import YesMetaZFC.SetTheory.FinitaryHullSyntax
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! # 有限元闭包的一步构造及无限基数界

一步取旧集合与全部运算值的并。参数列空间的 κ 小性由实际内部编号给出，
运算图限制到规则与参数的积后，其值域仍为 κ 小。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem ZF.fc_step_exists_l (hZF : M.Models ZF) {ω X T D K A}
    (hK : M.IsSetFunctionFromTo I K D X) (hA : M.MemberSubset A X) :
    ∃ B, Fc_step_d I ω T K A B ∧ M.MemberSubset B X := by
  let ρ : Env M 4 := (((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push T).push K).push A
  let φ : UnarySchema 4 := {
    code := closedₛ .disj (.mem .newest (.bound 1)) (fc_value_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have hφ x : φ.denote ρ x ↔ M.mem x A ∨ Fc_value_d I ω T K A x := by
    simp only [schema_eval, φ, Formula.satisfies_disj_iff, Formula.satisfies_mem_iff, fc_value_sat_l I hZF.1]
    rfl
  obtain ⟨B, hB⟩ := ZF.separation_exists_d hZF φ ρ X
  refine ⟨B, fun x => (hB x).trans ?_, fun x hx => ((hB x).mp hx).1⟩
  rw [hφ x]
  exact ⟨And.right, fun h => ⟨h.elim (hA x)
    (fun ⟨_, _, _, _, _, _, _, _, hx⟩ => hK.output_mem_of_pairMember hx), h⟩⟩

/-- 规则图可为偏函数，只对定义域内的输入取值。 -/
theorem ZF.fc_step_partial_bound_l (hZF : M.Models ZF) {ω κ X T D K A B} (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal I ω κ)
    (hK : M.IsSetFunctionFromTo I K D X) (hT : M.CardinalLessOrEqual I T κ)
    (ha : M.CardinalLessOrEqual I A κ) (hB : Fc_step_d I ω T K A B) :
    M.CardinalLessOrEqual I B κ := by
  obtain ⟨L, hL⟩ := ZF.fseq_space_exists_l I hZF hω A
  have hl := ZF.fseq_bound_l I hZF hω hκ ha hL
  obtain ⟨W, hW⟩ := ZF.exists_cartesianProduct hZF I T L
  have hw := ZF.infinite_product_l I hZF hω hκ hT hl hW
  obtain_dep ⟨E, hE⟩ := KP.intersection_exists_d (ZF.modelsKP hZF) W D
  obtain_dep ⟨i, hi⟩ := ZF.exists_inclusionInjection hZF I (fun p hp => ((hE p).mp hp).1)
  obtain_dep ⟨j, hj⟩ := hw
  have he := ZF.exists_compositionInjection hZF I hi hj
  obtain ⟨G, hG⟩ := ZF.exists_restriction hZF I K E
  have hg := hG.isSetFunctionFromTo hK (fun p hp => ((hE p).mp hp).2)
  obtain ⟨Y, hY⟩ := ZF.exists_range_of_setFunction hZF I hg.1 hg.2.1
  have hgY : M.IsSetFunctionFromTo I G E Y := ⟨hg.1, hg.2.1, fun p hp => by
    obtain_dep ⟨x, _, hx⟩ := hg.2.2 p hp
    exact ⟨x, (hY x).mpr ⟨p, hx⟩, hx⟩⟩
  have hy := ZF.ordinal_image_bound_l I hZF hκ.1.1 he hgY (fun x hx => by
    obtain ⟨p, hp⟩ := (hY x).mp hx
    exact ⟨p, hg.input_mem_of_pairMember hp, hp⟩)
  have values x : Fc_value_d I ω T K A x ↔ M.mem x Y := by
    constructor
    · rintro ⟨n, s, t, p, hn, hs, ht, hp, hx⟩
      have pW := (hW p).mpr ⟨t, ht, s, (hL s).mpr ⟨n, hn, hs⟩, hp⟩
      exact (hY x).mpr ⟨p, (hG.2 p x).mpr ⟨(hE p).mpr ⟨pW, hK.input_mem_of_pairMember hx⟩, hx⟩⟩
    · intro hx
      obtain ⟨p, hp⟩ := (hY x).mp hx
      obtain ⟨hpW, hx⟩ := (hG.2 p x).mp hp
      obtain_dep ⟨t, ht, s, hs, hc⟩ := (hW p).mp ((hE p).mp hpW).1
      obtain_dep ⟨n, hn, hs⟩ := (hL s).mp hs
      exact_pack ⟨n, s, t, p, hn, hs, ht, hc, hx⟩
  exact ZF.infinite_union_two_l I hZF hω hκ ha hy (fun x => (hB x).trans (or_congr Iff.rfl (values x)))

theorem ZF.fc_step_bound_l (hZF : M.Models ZF) {ω κ X S T D K A B} (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal I ω κ)
    (_hS : Fseq_space_d I ω X S) (_hD : M.IsCartesianProduct I D T S)
    (hK : M.IsSetFunctionFromTo I K D X) (hT : M.CardinalLessOrEqual I T κ)
    (_hA : M.MemberSubset A X) (ha : M.CardinalLessOrEqual I A κ) (hB : Fc_step_d I ω T K A B) :
    M.CardinalLessOrEqual I B κ := by balance [ZF.fc_step_partial_bound_l]

/-- 可数规则与可数参数的单步闭包，是一般无限基数界的实例。 -/
theorem ZF.fc_step_countable_l (hZF : M.Models ZF) {ω X S T D K A B} (hω : M.IsOmega ω)
    (hS : Fseq_space_d I ω X S) (hD : M.IsCartesianProduct I D T S)
    (hK : M.IsSetFunctionFromTo I K D X) (hT : M.CardinalLessOrEqual I T ω)
    (hA : M.MemberSubset A X) (ha : M.CardinalLessOrEqual I A ω) (hB : Fc_step_d I ω T K A B) :
    M.CardinalLessOrEqual I B ω := by
  obtain ⟨F, hF⟩ := ZF.exists_identityBijection hZF I ω
  exact ZF.fc_step_bound_l I hZF hω ⟨ZF.omega_cardinal_l I hZF hω, F, hF.1⟩ hS hD hK hT hA ha hB

end YesMetaZFC.SetTheory
