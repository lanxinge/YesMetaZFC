import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainStep

/-! # 测度扩壳长链极限处的实际保持

有向并的完整初等性来自内部有限参数截取；正则性控制严格少于 κ 个小壳
的并。低片段等式逐点沿同一实际并传递。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 原模型内的非空小有向好壳族，其实际并仍是好壳。 -/
theorem mc_hull_union_l (hZFC : M.Models ZFC) {ω κ c H R V B D N μ : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsRegularCardinal I κ) (hωκ : M.mem ω κ)
    (model : Smdl_d I c H R) (hne : ∃ X, M.mem X D) (union : M.IsUnionOf N D)
    (directed : ∀ X Y, M.mem X D → M.mem Y D →
      ∃ Z, M.mem Z D ∧ M.MemberSubset X Z ∧ M.MemberSubset Y Z)
    (stages : ∀ X, M.mem X D → Mc_hull_d I ω κ c H R V B X)
    (hμ : M.mem μ κ) (small : M.CardinalLessOrEqual I D μ) : Mc_hull_d I ω κ c H R V B N := by
  let hZF := ZFC.models_zf_l hZFC
  obtain ⟨d, S, sub, elem⟩ := mh_elementary_union_l I hZF hω model hne union directed (by
    intro X hx
    obtain ⟨_, d, S, μ, sub, elem, _⟩ := stages X hx
    exact ⟨d, S, sub, elem⟩)
  obtain ⟨ν, hν, size⟩ := ZFC.small_union_l I hZFC hω hκ hωκ hμ small union (by
    intro X hx
    obtain ⟨_, d, S, μ, _, _, hμ, size, _⟩ := stages X hx
    exact ⟨μ, hμ, size⟩)
  obtain ⟨X₀, hx₀⟩ := hne
  have base := (stages X₀ hx₀).1
  refine ⟨fun x hx => (union x).mpr ⟨X₀, hx₀, base x hx⟩, d, S, ν, sub, elem, hν, size, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨hxN, hxV⟩
    obtain ⟨X, hxD, hxX⟩ := (union x).mp hxN
    obtain ⟨_, d, S, μ, _, _, _, _, low⟩ := stages X hxD
    exact (low x).mp ⟨hxX, hxV⟩
  · rintro ⟨hxB, hxV⟩
    exact ⟨(union x).mpr ⟨X₀, hx₀, base x hxB⟩, hxV⟩

end YesMetaZFC.SetTheory.LargeCardinal
