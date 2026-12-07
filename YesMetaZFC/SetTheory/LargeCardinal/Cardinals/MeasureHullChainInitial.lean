import YesMetaZFC.SetTheory.Stationary.TraceEnumeration
import YesMetaZFC.SetTheory.Stationary.ScalarClosure
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace

/-! # 长扩壳链的实际平稳迹初始壳

先固定实际 Skolem 图，再由全平稳迹投影选取种子。大小界始终针对这张
同一图证明，因此精确迹与初等性由同一个壳同时实现。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal Stationary
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 固定实际运算图的最小壳保持任意无限基数界。 -/
theorem mh_finitary_bound_l (hZFC : M.Models ZFC) {ω μ H S T D K A N : M.Domain}
    (hω : M.IsOmega ω) (hμ : M.IsInfiniteCardinal I ω μ)
    (hS : Fseq_space_d I ω H S) (hD : M.IsCartesianProduct I D T S)
    (hK : M.IsSetFunctionFromTo I K D H) (hT : M.CardinalLessOrEqual I T μ)
    (small : M.CardinalLessOrEqual I A μ) (hN : Fc_hull_d I ω H T K A N) :
    M.CardinalLessOrEqual I N μ := by
  let hZF := ZFC.models_zf_l hZFC
  have hAH : M.MemberSubset A H := fun x hx => hN.2.1 x (hN.1 x hx)
  obtain_dep ⟨P, Q, L, power, hQ, zero, step, union, hull⟩ := ZF.fc_hull_chain_l I hZF hω hK hAH
  let φ : UnarySchema 2 := { code := closedₛ .forallE (.imp
    (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3)) (Formula.cardinalLessOrEqual 𝒞 .newest (.bound 2))) }
  let ρ : Env M 2 := ⟨Fin.cases μ (fun _ => Q), fun _ => μ⟩
  have sat i : φ.denote ρ i ↔ ∀ B, M.PairMember I i B Q → M.CardinalLessOrEqual I B μ := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_cardinalLessOrEqual_iff I hZF.1]
    rfl
  have bound : ∀ i, M.mem i ω → ∀ B, M.PairMember I i B Q → M.CardinalLessOrEqual I B μ := by
    apply hω.induction (fun i => ∀ B, M.PairMember I i B Q → M.CardinalLessOrEqual I B μ)
    · obtain ⟨C, hc⟩ := ZF.separation_exists_d hZF φ ρ ω
      exact ⟨C, fun i => (hc i).trans (and_congr_right fun _ => sat i)⟩
    · intro z hz B hzB
      exact hQ.1.2 z A B (zero z hz) hzB ▸ small
    · intro i hi ih j hji B hjB
      obtain_dep ⟨C, hCP, hiC⟩ := hQ.2.2 i hi
      exact ZF.fc_step_bound_l I hZF hω hμ hS hD hK hT ((power C).mp hCP)
        (ih C hiC) (step i j C B hji hiC hjB)
  obtain ⟨Y, hy⟩ := ZF.exists_range_of_setFunction hZF I hQ.1 hQ.2.1
  have fn : M.IsSetFunctionFromTo I Q ω Y := ⟨hQ.1, hQ.2.1, fun i hi =>
    (hQ.2.2 i hi).imp fun B hb => ⟨(hy B).mpr ⟨i, hb.2⟩, hb.2⟩⟩
  have smallL := ZFC.cc_union_bound_l I hZFC hω hμ fn union (fun B hb => by
    obtain ⟨i, hiB⟩ := (hy B).mp hb
    exact bound i (hQ.input_mem_of_pairMember hiB) B hiB)
  exact fc_hull_unique_l I hZF.1 hull hN ▸ smallL

/-- 给定真实全平稳点集，实际构造保持该迹的 μ 小完整初等壳。 -/
theorem mh_stationary_initial_l (hZFC : M.Models ZFC) {ω μ c H R B X V A : M.Domain}
    (hω : M.IsOmega ω) (hμ : M.IsInfiniteCardinal I ω μ) (model : Smdl_d I c H R)
    (hBH : M.MemberSubset B H) (smallB : M.CardinalLessOrEqual I B ω)
    (hXH : M.MemberSubset X H) (small : ∀ a, M.mem a A → M.CardinalLessOrEqual I a μ)
    (stationary : Fs_stationary_d I ω X V A) :
    ∃ N d Q, Ssub_d I c d H R N Q ∧ Selem_d I ω c d ∧ M.MemberSubset B N ∧
      M.CardinalLessOrEqual I N μ ∧ ∃ a, M.mem a A ∧ Sp_inter_d X N a := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  obtain ⟨j, hj⟩ := hμ.2
  have smallBμ : M.CardinalLessOrEqual I B μ := by
    obtain ⟨i, hi⟩ := smallB
    exact ZF.exists_compositionInjection hZF I hi hj
  by_cases nonempty : ∃ x, M.mem x X
  · obtain ⟨x, hx⟩ := nonempty
    obtain_dep ⟨u, C, S, T, D, K, skolem⟩ := ssk_exists_l I hZFC hω c model.2.1
    obtain ⟨id, hid⟩ := ZF.exists_identityBijection hZF I ω
    have countT := ZF.countable_product_l I hZF hω
      (scode_countable_l I hZF hω skolem.codes) ⟨id, hid.1⟩ skolem.labels
    obtain ⟨p, hp⟩ := countT
    have smallT := ZF.exists_compositionInjection hZF I hp hj
    obtain ⟨E, he⟩ := KP.exists_singleton (ZF.modelsKP hZF) x
    obtain_dep ⟨z, _, hz⟩ := hω.1.1
    obtain_dep ⟨f, hf, _⟩ := ZF.exists_constantFunction hZF I (source := E) hz
    have countE : M.CardinalLessOrEqual I E ω := ⟨f, hf, fun a b _ ha hb =>
      ((he a).mp (hf.input_mem_of_pairMember ha)).trans ((he b).mp (hf.input_mem_of_pairMember hb)).symm⟩
    obtain ⟨B₀, hb₀⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) B E
    have countB₀ := ZF.countable_union_two_l I hZF hω smallB countE hb₀
    have hB₀H : M.MemberSubset B₀ H := fun y hy => ((hb₀ y).mp hy).elim (hBH y)
      (fun hy => (he y).mp hy ▸ hXH x hx)
    have hxB₀ := (hb₀ x).mpr (.inr ((he x).mpr rfl))
    obtain_dep ⟨D₀, G, hD₀, hG, trace⟩ := ft_rules_l I hZFC hω skolem.params skolem.domain
      skolem.graph ⟨p, hp⟩ hB₀H countB₀ hXH hxB₀ hx stationary.1
    obtain_dep ⟨G₀, hG₀, closed⟩ := fc_scalar_l I hZF hω stationary.1 hD₀ hG
    obtain_dep ⟨a, ha, ca⟩ := stationary.2.2.2 G₀ hG₀
    have haX := stationary.2.1 a ha
    obtain ⟨N, hull⟩ := ZF.fc_seed_exists_l I hZF hω skolem.graph hB₀H (fun y hy => hXH y (haX y hy))
    have cap := trace a N haX (closed a haX ca) hull
    have huN := skolem.point_mem_l I hZF hω model hull.2.2.2.1
    obtain_dep ⟨d, Q, sub, elem⟩ := selem_of_skolem_l I hZF hω model skolem.codes hull.2.2.1 huN
      (skolem.closed_l I hull.2.2.1 hull.2.2.2.1)
    obtain ⟨W, hw⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) B₀ a
    obtain ⟨e, hB₀ω⟩ := countB₀
    have smallB₀ := ZF.exists_compositionInjection hZF I hB₀ω hj
    have smallW := ZF.infinite_union_two_l I hZF hω hμ smallB₀ (small a ha) hw
    have hNW : Fc_hull_d I ω H T K W N :=
      ⟨fun y hy => ((hw y).mp hy).elim (hull.1 y) (hull.2.1 y), hull.2.2.1, hull.2.2.2.1,
        fun L hWL cL => hull.2.2.2.2 L (fun y hy => hWL y ((hw y).mpr (.inl hy)))
          (fun y hy => hWL y ((hw y).mpr (.inr hy))) cL⟩
    exact_pack ⟨N, d, Q, sub, elem, (fun y hy => hull.1 y ((hb₀ y).mpr (.inl hy))),
      mh_finitary_bound_l I hZFC hω hμ skolem.params skolem.domain skolem.graph smallT smallW hNW,
      a, ha, cap⟩
  · obtain_dep ⟨N, d, Q, sub, hBN, smallN, elem⟩ := selem_hull_bound_l I hZFC hω hμ model hBH smallBμ
    obtain ⟨a, ha⟩ := stationary.2.2.1
    exact_pack ⟨N, d, Q, sub, elem, hBN, smallN, a, ha, fun x =>
      ⟨fun hx => (nonempty ⟨x, stationary.2.1 a ha x hx⟩).elim,
        fun hx => (nonempty ⟨x, hx.2⟩).elim⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
