import YesMetaZFC.SetTheory.Stationary.CountableGeneric

/-! # 实际低塔载体序列

高度列中的每个序数唯一确定其低塔载体；对象替换把它们收集成同一张实际图。
不同高度的载体按包含比较，不从逐项存在性选择宿主函数。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate ct_family_entry_native_d / ct_family_entry_m (ω η i Q) in M using I satisfies ct_family_entry_native_sat_l :=
  ⟪∃ δ V, Formula.satisfies_orderedPairMem_iff(i, δ, η) ∧ v_sat_l(δ, V) ∧
    (∀ a, a ∈ Q ↔ Ct_cond_d(ω, V, a))⟫

private theorem ct_family_entry_sat_l (hE : Extensional M) {n} (ρ : Env M n) (ω η i Q : Term n) :
    Formula.satisfies ρ (ct_family_entry_m (𝒞 := 𝒞) ω η i Q) ↔
      ∃ δ V, M.PairMember I (i.eval ρ) δ (η.eval ρ) ∧ V_d I δ V ∧ Ct_carrier_d I (ω.eval ρ) V (Q.eval ρ) := by
  simp only [ct_family_entry_m,Ct_carrier_d,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_orderedPairMem_iff I,v_sat_l I hE,Formula.satisfies_forall_iff,
    Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,ct_cond_sat_l I hE,Definitional.Term.eval_weaken]
  rfl

theorem ct_family_exists_l (hZF : M.Models ZF) {ω η L ρ K : M.Domain}
    (fn : M.IsSetFunctionFromTo I η ω L) (rank : V_d I ρ K)
    (bound : ∀ i δ, M.PairMember I i δ η → M.mem δ ρ) :
    ∃ B F, M.IsPowerSetOf B K ∧ M.IsSetFunctionFromTo I F ω B ∧
      ∀ i Q, M.PairMember I i Q F ↔ ∃ δ V, M.PairMember I i δ η ∧ V_d I δ V ∧ Ct_carrier_d I ω V Q := by
  obtain ⟨B,power⟩ := ZF.exists_powerSet hZF K
  let φ : BinarySchema 2 := { code := closedₛ ct_family_entry_m (𝒞 := 𝒞) (.bound 2) (.bound 3) (.bound 1) .newest }
  let ρ₀ : Env M 2 := ⟨fun i => [ω,η].get i,fun _ => ω⟩
  have read i Q : φ.denote ρ₀ i Q ↔ ∃ δ V, M.PairMember I i δ η ∧ V_d I δ V ∧ Ct_carrier_d I ω V Q :=
    readₛ ct_family_entry_sat_l I hZF.1 ..
  obtain_dep ⟨F,table,graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ₀ (source := ω) (target := B) (by
    intro i hi
    obtain_dep ⟨δ,_,edge⟩ := fn.2.2 i hi
    obtain ⟨V,low⟩ := ZF.v_exists_l I hZF ((v_ordinal_l I rank).mem (bound i δ edge))
    obtain ⟨Q,carrier⟩ := ct_carrier_exists_l I hZF ω V
    exact ⟨Q,(read i Q).mpr ⟨δ,V,edge,low,carrier⟩⟩) (by
      intro i _ Q Q' hQ hQ'
      obtain_dep ⟨δ,V,edge,low,carrier⟩ := (read i Q).mp hQ
      obtain_dep ⟨δ',V',edge',low',carrier'⟩ := (read i Q').mp hQ'
      obtain rfl := fn.1.2 i δ' δ edge' edge
      obtain rfl := ZF.v_unique_l I hZF low' low
      exact hZF.1.eq_of_same_members Q Q' (fun a => (carrier a).trans (carrier' a).symm)) (by
        intro i Q _ hQ
        obtain_dep ⟨δ,V,edge,low,carrier⟩ := (read i Q).mp hQ
        have hVK := ZF.v_mem_l I hZF low rank (bound i δ edge)
        exact (power Q).mpr (fun a ha => v_transitive_l I rank V hVK a ((carrier a).mp ha).1.1))
  refine ⟨B,F,power,table,fun i Q => (graph i Q).trans ?_⟩
  rw [read]
  exact ⟨And.right,fun h => ⟨h.elim (fun _ h => h.elim fun _ h => fn.input_mem_of_pairMember h.1),h⟩⟩

/-- 高度包含给出同一条件定义的真实载体包含。 -/
theorem Ct_carrier_d.mono_l {ω V W Q P : M.Domain}
    (low : Ct_carrier_d I ω V Q) (high : Ct_carrier_d I ω W P) (sub : M.MemberSubset V W) : M.MemberSubset Q P :=
  fun a ha => (high a).mpr ⟨⟨sub a ((low a).mp ha).1.1,((low a).mp ha).1.2⟩,((low a).mp ha).2⟩

end YesMetaZFC.SetTheory.Stationary
