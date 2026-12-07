import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.SetTheory.CountableChain

/-! # 测度一集合的实际序型与递增枚举

非主 κ 完备超滤中的集合不能被短序数枚举。先对其真实成员关系取序型，
再用递增映射的最小下降反例排除过长序型，得到恰好 κ 长的内部枚举。
这里不需要正规性，也不把 κ 为基数额外加入前提。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 实际递增序数图不可能在某个指标处严格下降到指标以下。 -/
theorem nm_no_drop_l (hZF : M.Models ZF) {θ X e : M.Domain} (hθ : M.IsOrdinal θ)
    (he : M.IsSetFunctionFromTo I e θ X)
    (inc : ∀ i j x y, M.mem i j → M.PairMember I i x e → M.PairMember I j y e → M.mem x y) :
    ∀ i x, M.PairMember I i x e → ¬ M.mem x i := by
  let φ : UnarySchema 1 := { code := closedₛ .existsE (.conj
    (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2)) (.mem .newest (.bound 1))) }
  obtain ⟨B, hB⟩ := ZF.separation_exists_d hZF φ ⟨fun _ => e, fun _ => θ⟩ θ
  have spec i : M.mem i B ↔ M.mem i θ ∧ ∃ x, M.PairMember I i x e ∧ M.mem x i := by
    simpa only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff] using! hB i
  intro i x hix hxi
  obtain_dep ⟨j, hj, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF)
    ⟨i, (spec i).mpr ⟨he.input_mem_of_pairMember hix, x, hix, hxi⟩⟩
  obtain_dep ⟨hjθ, y, hjy, hyj⟩ := (spec j).mp hj
  have hyθ := hθ.transitive j hjθ y hyj
  obtain_dep ⟨z, _, hyz⟩ := he.2.2 y hyθ
  exact minimal y ((spec y).mpr ⟨hyθ, z, hyz, inc y j z y hyj hyz hjy⟩) hyj

/-- 同一个非主完备测度的每个大集都有恰好 κ 长的实际递增双射枚举。 -/
theorem nm_large_enumeration_l (hZF : M.Models ZF) {κ U H : M.Domain}
    (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (nonprincipal : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U) (hHU : M.mem H U) :
    ∃ e, M.IsSetBijectionFromTo I e κ H ∧ M.IsIncreasingOrdinalSequence I e κ := by
  have hHκ := hU.1.1 H hHU
  obtain_dep ⟨R, θ, relation, order, type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal hZF I hκ hHκ
  have hθ := type.isOrdinal hZF I order
  obtain_dep ⟨c, collapse, range⟩ := type
  have cf : M.IsSetFunctionFromTo I c H θ :=
    ⟨collapse.1, collapse.2.1, fun x hx => ((collapse.2.1 x).mp hx).imp
      (fun y hxy => ⟨(range y).mpr ⟨x, hxy⟩, hxy⟩)⟩
  have cb : M.IsSetBijectionFromTo I c H θ :=
    ⟨⟨cf, collapse.isSetInjective hZF I order⟩, fun y hy =>
      ((range y).mp hy).imp (fun x hxy => ⟨cf.input_mem_of_pairMember hxy, hxy⟩)⟩
  obtain_dep ⟨e, eb, inverse⟩ := ZF.exists_inverseBijectionWithPairs hZF I cb
  have inc i j x y (hij : M.mem i j) (hix : M.PairMember I i x e) (hjy : M.PairMember I j y e) :
      M.mem x y := ((relation x y).mp ((collapse.relation_iff_mem hZF I order
        ((inverse i x).mp hix) ((inverse j y).mp hjy)).mpr hij)).2.2
  have increasing : M.IsIncreasingOrdinalSequence I e θ :=
    ⟨⟨⟨hθ, eb.1.1.1, eb.1.1.2.1⟩,
      fun i _ x hix => hκ.mem (hHκ x (eb.1.1.output_mem_of_pairMember hix))⟩,
      fun i _ j _ hij x y hix hjy => inc i j x y hij hix hjy⟩
  -- 过长序型会在 κ 处严格下降；过短序型则使 H 落入一个短枚举的值域。
  rcases Structure.IsOrdinal.trichotomy hZF.1 hθ hκ
      (KP.difference_exists_d (ZF.modelsKP hZF))
      (KP.intersection_exists_d (ZF.modelsKP hZF) θ κ) with eq | short | long
  · have eq := hZF.1.eq_of_same_members θ κ eq
    exact ⟨e, eq ▸ eb, eq ▸ increasing⟩
  · obtain_dep ⟨C, hCU, hc⟩ := ed_range_complement_l I hZF hU nonprincipal complete short
      (eb.1.1.mono_target_l I hHκ)
    obtain_dep ⟨B, hBU, hBH, hBC⟩ := hU.1.2.2.2 H C hHU hCU
    obtain ⟨x, hx⟩ := hU.2.1 B hBU
    exact (((hc x).mp (hBC x hx)).2 (eb.2 x (hBH x hx))).elim
  · obtain_dep ⟨x, hxH, hκx⟩ := eb.1.1.2.2 κ long
    exact (nm_no_drop_l I hZF hθ eb.1.1 inc κ x hκx (hHκ x hxH)).elim

/-- 排除短恒等枚举及其端点，得到大集的严格无界性。 -/
theorem nm_large_unbounded_l (hZF : M.Models ZF) {κ U H : M.Domain}
    (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (nonprincipal : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U) (hHU : M.mem H U) :
    ∀ α, M.mem α κ → ∃ β, M.mem β H ∧ M.mem α β := by
  let K := kp_pair_l (ZF.modelsKP hZF)
  intro α hα
  obtain ⟨f, hf⟩ := ZF.exists_identityBijection hZF K α
  obtain_dep ⟨C, hCU, hc⟩ := ed_range_complement_l K hZF hU nonprincipal complete hα
    (hf.1.1.mono_target_l K (hκ.transitive α hα))
  obtain ⟨s, hs⟩ := KP.exists_singleton (ZF.modelsKP hZF) α
  obtain ⟨D, hd⟩ := KP.difference_exists_d (ZF.modelsKP hZF) s κ
  obtain ⟨P, hp⟩ := ZF.exists_powerSet hZF κ
  have hDU := (FilterZF.maximal_decides_d (ZF.modelsKP hZF) hp hU
    (fun x hx => (hs x).mp hx ▸ hα) hd).elim (fun h => (nonprincipal α s hs h).elim) id
  obtain_dep ⟨A, hAU, hAH, hAC⟩ := hU.1.2.2.2 H C hHU hCU
  obtain_dep ⟨B, hBU, hBA, hBD⟩ := hU.1.2.2.2 A D hAU hDU
  obtain ⟨β, hβ⟩ := hU.2.1 B hBU
  have hβH := hAH β (hBA β hβ)
  have hβα : ¬ M.mem β α := fun h => ((hc β).mp (hAC β (hBA β hβ))).2 (hf.2 β h)
  refine ⟨β, hβH, ?_⟩
  rcases hκ.wellOrder.linear.compare α hα β (hU.1.1 H hHU β hβH) with eq | lt | gt
  · exact (((hd β).mp (hBD β hβ)).2 ((hs β).mpr (hZF.1.eq_of_same_members α β eq).symm)).elim
  · exact lt
  · exact (hβα gt).elim

end YesMetaZFC.SetTheory.LargeCardinal
