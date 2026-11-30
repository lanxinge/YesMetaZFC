import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainStep
import YesMetaZFC.SetTheory.Stationary.SupportProjection

/-! # κ 步真实增长所产生的 κ 大序数迹

逐阶段从已证明存在的新点中形成实际选择图。后继壳包含关系使该图严格
递增，故它给出 κ 到最终序数迹的单射；反向包含给出所需真实双射。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal Stationary
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

omit I in
theorem mc_succ_mem_l (hZF : M.Models ZF) {κ i j : M.Domain} (hκ : M.IsLimitOrdinal κ)
    (hi : M.mem i κ) (succ : M.SuccessorOf j i) : M.mem j κ := by
  obtain ⟨l, hl, hil⟩ := hκ.2.2 i hi
  have hj := KP.successor_isOrdinal (ZF.modelsKP hZF) (hκ.1.mem hi) succ
  rcases hj.trichotomy hZF.1 (hκ.1.mem hl) (KP.difference_exists_d (ZF.modelsKP hZF))
      (KP.intersection_exists_d (ZF.modelsKP hZF) j l) with eq | lt | gt
  · exact (hZF.1.eq_of_same_members j l eq).symm ▸ hl
  · exact hκ.1.transitive l hl j lt
  · rcases (succ l).mp gt with hli | eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) l ((hκ.1.mem hl).transitive i hil l hli)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) i ((hZF.1.eq_of_same_members l i eq) ▸ hil)).elim

set_predicate Mc_jump_d / mc_jump_m (κ C i α) in M using I :=
  ⟪∃ j, ∃ X, ∃ Y, ee_test_succ(j, i) ∧
    esp_pair(i, X, C) ∧ esp_pair(j, Y, C) ∧
    α ∈ κ ∧ α ∈ Y ∧ (∀ v, v ∈ X → v ∈ κ → v ∈ α)⟫

/-- 增长表的最终并在 κ 上具有真实等势图；不把无界性代替大小证明。 -/
theorem mc_trace_size_l (hZFC : M.Models ZFC) {κ P C N : M.Domain}
    (hκ : M.IsLimitOrdinal κ) (fn : M.IsSetFunctionFromTo I C κ P)
    (mono : Cc_increasing_d I C)
    (growth : ∀ i j X Y, M.SuccessorOf j i → M.PairMember I i X C → M.PairMember I j Y C → Mc_growth_d κ X Y)
    (union : Cc_union_d I C N) : ∃ q, Sp_inter_d κ N q ∧ M.Equinumerous I q κ := by
  let hZF := ZFC.models_zf_l hZFC
  let φ : BinarySchema 2 := { code := closedₛ mc_jump_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => κ), fun _ => κ⟩
  have sat i α : φ.denote ρ i α ↔ Mc_jump_d I κ C i α := readₛ mc_jump_sat_l I ..
  obtain ⟨f, hf, select⟩ := ZFC.uniformize_formula_l I hZFC φ ρ (X := κ) (Y := κ) (by
    intro i hi
    obtain ⟨j, succ⟩ := KP.exists_successor (ZF.modelsKP hZF) i
    obtain ⟨X, _, hiX⟩ := fn.2.2 i hi
    obtain ⟨Y, _, hjY⟩ := fn.2.2 j (mc_succ_mem_l hZF hκ hi succ)
    obtain ⟨_, α, hα, hαY, above⟩ := growth i j X Y succ hiX hjY
    exact ⟨α, hα, (sat i α).mpr ⟨j, X, Y, succ, hiX, hjY, hα, hαY, above⟩⟩)
  have increasing i j α β (hij : M.mem i j) (hiα : M.PairMember I i α f) (hjβ : M.PairMember I j β f) : M.mem α β := by
    obtain ⟨k, X, Y, succ, _, hkY, hα, hαY, _⟩ := (sat i α).mp (select i α hiα)
    obtain ⟨l, Z, W, _, hjZ, _, _, _, above⟩ := (sat j β).mp (select j β hjβ)
    have hαZ : M.mem α Z := by
      rcases hκ.1.wellOrder.linear.compare k (fn.input_mem_of_pairMember hkY)
          j (fn.input_mem_of_pairMember hjZ) with eq | lt | gt
      · have eq := hZF.1.eq_of_same_members k j eq
        exact fn.1.2 j Y Z (eq ▸ hkY) hjZ ▸ hαY
      · exact mono k j Y Z lt hkY hjZ α hαY
      · rcases (succ j).mp gt with hji | eq
        · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) j
            ((hκ.1.mem (hf.input_mem_of_pairMember hjβ)).transitive i hij j hji)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) i ((hZF.1.eq_of_same_members j i eq) ▸ hij)).elim
    exact above α hαZ hα
  obtain ⟨q, cap⟩ := KP.intersection_exists_d (ZF.modelsKP hZF) N κ
  have into i α (hiα : M.PairMember I i α f) : M.mem α q := by
    obtain ⟨j, X, Y, _, _, hjY, hα, hαY, _⟩ := (sat i α).mp (select i α hiα)
    exact (cap α).mpr ⟨(union α).mpr ⟨j, Y, hjY, hαY⟩, hα⟩
  have inj : M.IsSetInjectionFromTo I f κ q := by
    refine ⟨⟨hf.1, hf.2.1, fun i hi => (hf.2.2 i hi).imp fun α hα => ⟨into i α hα.2, hα.2⟩⟩, ?_⟩
    intro i j α hiα hjα
    rcases hκ.1.wellOrder.linear.compare i (hf.input_mem_of_pairMember hiα)
        j (hf.input_mem_of_pairMember hjα) with eq | lt | gt
    · exact hZF.1.eq_of_same_members i j eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) α (increasing i j α α lt hiα hjα)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) α (increasing j i α α gt hjα hiα)).elim
  obtain ⟨g, hg⟩ := ZF.exists_inclusionInjection hZF I (fun x hx => ((cap x).mp hx).2)
  exact ⟨q, cap, ZF.equinumerous_of_cardinalLessOrEqual hZF I ⟨g, hg⟩ ⟨f, inj⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
