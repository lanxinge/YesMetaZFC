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

theoremₛ ZF.fc_step_exists_l (hZF : M.Models ZF) {ω X T D K A}
    (hK : M.IsSetFunctionFromTo I K D X) (hA : M.MemberSubset A X) :
    ∃ B, Fc_step_d I ω T K A B ∧ M.MemberSubset B X := by
  obtainₛ B, hB := ⟪x ∈ X | x ∈ A ∨ Fc_value_d(ω, T, K, A, x)⟫ using I
  refine ⟨B, fun x => (hB x).trans ?_, fun x hx => ((hB x).mp hx).1⟩
  exact ⟨And.right, fun h => ⟨h.elim (hA x)
    (fun ⟨_, _, _, _, _, _, _, _, hx⟩ => hK.output_mem_of_pairMember hx), h⟩⟩

/-- 规则图可为偏函数，只对定义域内的输入取值。 -/
theoremₛ ZF.fc_step_partial_bound_l (hZF) {ω κ X T D K A B} (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal I ω κ)
    (hK) (hT : M.CardinalLessOrEqual I T κ)
    (ha : M.CardinalLessOrEqual I A κ) (hB : Fc_step_d I ω T K A B) :
    M.CardinalLessOrEqual I B κ := by
  obtain ⟨L, hL⟩ := ZF.fseq_space_exists_l I hZF hω A
  have hl := ZF.fseq_bound_l I hZF hω hκ ha hL
  obtainₛ W, hW := ⟪T × L⟫ using I
  have hw := ZF.infinite_product_l I hZF hω hκ hT hl hW
  obtainₛ E, hE := ⟪z ∈ W | z ∈ D⟫
  obtainₛ i, hi := ⟪E ↪ W⟫ using I via (fun p hp => ((hE p).mp hp).1)
  obtain_dep ⟨j, hj⟩ := hw
  have he := ZF.exists_compositionInjection hZF I hi hj
  obtainₛ G, hG := ⟪K ↾ E⟫ using I
  have hg := hG.isSetFunctionFromTo hK (fun p hp => ((hE p).mp hp).2)
  obtainₛ Y, hY := ⟪ranₛ(G)⟫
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

theoremₛ ZF.fc_step_bound_l (hZF) {ω κ X S T D K A B} (hω hκ)
    (_hS : Fseq_space_d I ω X S) (_hD : M.IsCartesianProduct I D T S)
    (hK hT)
    (_hA : M.MemberSubset A X) (ha hB) :
    M.CardinalLessOrEqual I B κ := by balance [ZF.fc_step_partial_bound_l]

/-- 可数规则与可数参数的单步闭包，是一般无限基数界的实例。 -/
theoremₛ ZF.fc_step_countable_l (hZF) {ω X S T D K A B} (hω)
    (hS : Fseq_space_d I ω X S) (hD : M.IsCartesianProduct I D T S)
    (hK) (hT : M.CardinalLessOrEqual I T ω)
    (hA) (ha : M.CardinalLessOrEqual I A ω) (hB) :
    M.CardinalLessOrEqual I B ω := by
  obtainₛ F, hF := ⟪idₛ(ω)⟫ using I
  exact ZF.fc_step_bound_l I hZF hω ⟨ZF.omega_cardinal_l I hZF hω, F, hF.1⟩ hS hD hK hT hA ha hB

end YesMetaZFC.SetTheory
