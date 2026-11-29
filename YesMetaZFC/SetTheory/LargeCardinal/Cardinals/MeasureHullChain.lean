import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullContinuous
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainInvariant
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainSize

/-! # 从原测度构造的真实 κ 长连续初等扩壳链

所有后继由已完成的扩壳定理给出；实际超限递归产生整张表，内部归纳
核验各阶段，最终并的 κ 大序数迹由严格递增图及 Cantor–Bernstein 得到。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel Stationary
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Mc_chain_d (ω κ c H R V B P C N : M.Domain) : Prop where
  power : M.IsPowerSetOf P H
  function : M.IsSetFunctionFromTo I C κ P
  first : ∀ o, (∀ x, ¬ M.mem x o) → M.mem o κ → M.PairMember I o B C
  stages : ∀ i X, M.PairMember I i X C → Mc_hull_d I ω κ c H R V B X
  increasing : Cc_increasing_d I C
  growth : ∀ i j X Y, M.SuccessorOf j i → M.PairMember I i X C → M.PairMember I j Y C → Mc_growth_d κ X Y
  continuous : ∀ j X, M.IsLimitOrdinal j → M.PairMember I j X C →
    ∀ x, M.mem x X ↔ ∃ i Y, M.mem i j ∧ M.PairMember I i Y C ∧ M.mem x Y
  union : Cc_union_d I C N

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel Stationary
universe u
variable {M : Structure.{u}}

/-- κ 长连续链、最终完整初等壳、低迹等式及 κ 大序数迹同时实际产生。 -/
theorem mc_chain_exists_l (hZFC : M.Models ZFC) {ω χ c H R κ U ρ V B : M.Domain}
    (hω : M.IsOmega ω)
    (hχ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
    (hωχ : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c H R)
    (hκB : M.mem κ B) (hUB : M.mem U B) (hVB : M.mem V B)
    (hωκ : M.mem ω κ) (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (nonprincipal : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U)
    (hρ : M.mem ρ κ) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ρ V)
    (base : Mc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ c H R V B B) :
    ∃ P C N d S, Mc_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ c H R V B P C N ∧
      Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c d H R N S ∧
      Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω c d ∧ M.MemberSubset B N ∧
      (∀ y, M.mem y N ∧ M.mem y V ↔ M.mem y B ∧ M.mem y V) ∧
      ∃ q, Sp_inter_d κ N q ∧ M.Equinumerous (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) q κ := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  have measurable : Measurable_d I κ :=
    ⟨ed_cardinal_l I hZF hκ hU nonprincipal complete, ω, U, hω, hωκ, hU, nonprincipal, complete⟩
  have regular := measurable.regular_l I hZF
  obtain ⟨P, power⟩ := ZF.exists_powerSet hZF H
  obtain ⟨F, fnF, selected⟩ := mc_choice_l hZFC hω hχ hωχ hH model hκB hUB hVB hωκ hκ hU
    nonprincipal complete hρ rank base power
  have hBP : M.mem B P := by
    obtain ⟨_, d, S, μ, sub, _, _, _, _⟩ := base
    exact (power B).mpr sub.subset
  obtain ⟨C, fnC, first, next, limit⟩ := mc_continuous_l I hZF hκ power hBP fnF
  have step i j X Y (succ : M.SuccessorOf j i) (hiX : M.PairMember I i X C) (hjY : M.PairMember I j Y C) :=
    selected X Y (next i j X Y succ hiX hjY)
  have invariant := mc_chain_invariant_l I hZFC hω regular hωκ model.1 base fnC first step limit
  have stages i X (hiX : M.PairMember I i X C) : Mc_hull_d I ω κ c H R V B X :=
    (invariant i (fnC.input_mem_of_pairMember hiX) X hiX).1
  have mono : Cc_increasing_d I C := fun i j X Y hij hiX hjY =>
    (invariant j (fnC.input_mem_of_pairMember hjY) Y hjY).2 i X hij hiX
  have growth i j X Y (succ : M.SuccessorOf j i) (hiX : M.PairMember I i X C) (hjY : M.PairMember I j Y C) :
      Mc_growth_d κ X Y := (step i j X Y succ hiX hjY).elim (fun h => h.2.2)
        (fun h => (h.1 (stages i X hiX)).elim)
  obtain ⟨D, range⟩ := ZF.exists_range_of_setFunction hZF I fnC.1 fnC.2.1
  obtain ⟨N, union⟩ := KP.exists_union (ZF.modelsKP hZF) D
  have allUnion : Cc_union_d I C N := fun x => (union x).trans
    ⟨fun ⟨X, hx, hxX⟩ => ((range X).mp hx).elim fun i hiX => ⟨i, X, hiX, hxX⟩,
      fun ⟨i, X, hiX, hxX⟩ => ⟨X, (range X).mpr ⟨i, hiX⟩, hxX⟩⟩
  obtain ⟨X₀, _, hωX₀⟩ := fnC.2.2 ω hωκ
  have hX₀ := (range X₀).mpr ⟨ω, hωX₀⟩
  have directed X Y (hx : M.mem X D) (hy : M.mem Y D) :
      ∃ Z, M.mem Z D ∧ M.MemberSubset X Z ∧ M.MemberSubset Y Z := by
    obtain ⟨i, hiX⟩ := (range X).mp hx
    obtain ⟨j, hjY⟩ := (range Y).mp hy
    rcases hκ.wellOrder.linear.compare i (fnC.input_mem_of_pairMember hiX)
        j (fnC.input_mem_of_pairMember hjY) with eq | lt | gt
    · have eq := hZF.1.eq_of_same_members i j eq
      have eq := fnC.1.2 j X Y (eq ▸ hiX) hjY
      exact ⟨Y, hy, eq ▸ (fun _ h => h), fun _ h => h⟩
    · exact ⟨Y, hy, mono i j X Y lt hiX hjY, fun _ h => h⟩
    · exact ⟨X, hx, fun _ h => h, mono j i Y X gt hjY hiX⟩
  obtain ⟨d, S, sub, elem⟩ := mh_elementary_union_l I hZF hω model.1 ⟨X₀, hX₀⟩ union directed (by
    intro X hx
    obtain ⟨i, hiX⟩ := (range X).mp hx
    obtain ⟨_, d, S, μ, sub, elem, _⟩ := stages i X hiX
    exact ⟨d, S, sub, elem⟩)
  have incl : M.MemberSubset B N := fun y hy => (allUnion y).mpr ⟨ω, X₀, hωX₀, (stages ω X₀ hωX₀).1 y hy⟩
  have low y : M.mem y N ∧ M.mem y V ↔ M.mem y B ∧ M.mem y V := by
    refine ⟨?_, fun hy => ⟨incl y hy.1, hy.2⟩⟩
    rintro ⟨hyN, hyV⟩
    obtain ⟨i, X, hiX, hyX⟩ := (allUnion y).mp hyN
    obtain ⟨_, d, S, μ, _, _, _, _, same⟩ := stages i X hiX
    exact (same y).mp ⟨hyX, hyV⟩
  obtain ⟨q, cap, size⟩ := mc_trace_size_l I hZFC regular.isLimitOrdinal fnC mono growth allUnion
  exact ⟨P, C, N, d, S, ⟨power, fnC, first, stages, mono, growth, limit, allUnion⟩,
    sub, elem, incl, low, q, cap, size⟩

end YesMetaZFC.SetTheory.LargeCardinal
