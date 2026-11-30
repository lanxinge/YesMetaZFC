import YesMetaZFC.SetTheory.Stationary.BadShellBudget
import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness

/-! # 内部可数预稠密族的共同坏壳预算 -/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 先在模型内选出各任务的候选秩，再用正则性给整张候选图定界。 -/
theorem bh_common_budget_l (hZFC : M.Models ZFC) {ω δ V F A a : M.Domain}
    (hω : M.IsOmega ω) (hωδ : M.mem ω δ) (hδ : M.IsRegularCardinal I δ)
    (hV : V_d I δ V) (ha : M.mem a V) (hF : M.IsSetFunctionFromTo I F ω A)
    (tasks : ∀ n D, M.PairMember I n D F → Ct_predense_d I ω V D) :
    ∃ f, M.IsSetFunctionFromTo I f δ δ ∧ ∀ β γ, M.PairMember I β γ f →
      M.mem β γ ∧ ∃ W, V_d I γ W ∧ M.mem a W ∧
        ∀ n D, M.PairMember I n D F → Bh_budget_window_d I ω β V D W := by
  let hZF := ZFC.models_zf_l hZFC
  have lim := hδ.isLimitOrdinal
  let θ (β : M.Domain) : Env M 5 :=
    ⟨Fin.cases F (Fin.cases a (Fin.cases β (Fin.cases V (fun _ => ω)))), fun _ => a⟩
  let ψ : BinarySchema 5 := {
    code := closedₛ .existsE (.conj (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 3))
      (.conj (.mem (.bound 5) (.bound 1)) (.existsE
        (.conj (v_m 𝒞 (.bound 2) .newest) (.conj (.mem (.bound 5) .newest)
          (bh_budget_window_m (𝒞 := 𝒞) (.bound 8) (.bound 6) (.bound 7) (.bound 1) .newest)))))) }
  have single β n ξ : ψ.denote (θ β) n ξ ↔ ∃ D, M.PairMember I n D F ∧
      M.mem β ξ ∧ ∃ W, V_d I ξ W ∧ M.mem a W ∧ Bh_budget_window_d I ω β V D W := by
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff, v_sat_l I hZF.1,
      bh_budget_window_sat_l I hZF.1]
    rfl
  let ρ : Env M 4 := ⟨Fin.cases F (Fin.cases a (Fin.cases V (fun _ => ω))), fun _ => a⟩
  let φ : BinarySchema 4 := {
    code := closedₛ .conj (.mem (.bound 1) .newest) (.existsE
      (.conj (v_m 𝒞 (.bound 1) .newest) (.conj (.mem (.bound 4) .newest)
        (.forallE (.forallE (.imp (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 5))
          (bh_budget_window_m (𝒞 := 𝒞) (.bound 8) (.bound 4) (.bound 7) .newest (.bound 2)))))))) }
  have common β γ : φ.denote ρ β γ ↔ M.mem β γ ∧ ∃ W, V_d I γ W ∧ M.mem a W ∧
      ∀ n D, M.PairMember I n D F → Bh_budget_window_d I ω β V D W := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_exists_iff, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I, v_sat_l I hZF.1, bh_budget_window_sat_l I hZF.1]
    rfl
  have total β (hβ : M.mem β δ) : ∃ γ, M.mem γ δ ∧ φ.denote ρ β γ := by
    obtain ⟨g,hg,choose⟩ := ZFC.uniformize_formula_l I hZFC ψ (θ β) (X := ω) (Y := δ) (by
      intro n hn
      obtain ⟨D,_,edge⟩ := hF.2.2 n hn
      obtain ⟨ξ,hξ,win⟩ := bh_budget_above_l I hZF hω lim hV ha (tasks n D edge) hβ
      exact ⟨ξ,hξ,(single β n ξ).mpr ⟨D,edge,win⟩⟩)
    obtain ⟨R,hR⟩ := ZF.exists_range_of_setFunction hZF I hg.1 hg.2.1
    obtain ⟨η,hη,bound⟩ :=
      (Structure.IsCofinality.range_bounded_of_domain_mem hZF I hδ hωδ hg hR).exists_bound
    obtain ⟨γ,hγ,hηγ⟩ := lim.2.2 η hη
    obtain ⟨W,hW⟩ := ZF.v_exists_l I hZF (lim.1.mem hγ)
    have window n (hn : M.mem n ω) : M.mem β γ ∧ M.mem a W ∧
        ∀ D, M.PairMember I n D F → Bh_budget_window_d I ω β V D W := by
      obtain ⟨ξ,_,edge⟩ := hg.2.2 n hn
      obtain ⟨D,hD,hβξ,T,hT,haT,win⟩ := (single β n ξ).mp (choose n ξ edge)
      have hξγ : M.mem ξ γ := by
        rcases bound ξ ((hR ξ).mpr ⟨n,edge⟩) with he | hξη
        · exact he.symm ▸ hηγ
        · exact (lim.1.mem hγ).transitive η hηγ ξ hξη
      have into := ZF.v_mono_l I hZF hT hW ((lim.1.mem hγ).transitive ξ hξγ)
      refine ⟨(lim.1.mem hγ).transitive ξ hξγ β hβξ,into a haT,fun E hE => ?_⟩
      have eq := hF.1.2 n D E hD hE
      subst E
      intro K U E B S hK hU hE hB hS
      obtain ⟨b,c,hb,hc,rest⟩ := win K U E B S hK hU hE hB hS
      exact ⟨b,c,into b hb,into c hc,rest⟩
    obtain ⟨n,_,hn⟩ := hω.1.1
    exact ⟨γ,hγ,(common β γ).mpr ⟨(window n hn).1,W,hW,(window n hn).2.1,
      fun n D edge => (window n (hF.input_mem_of_pairMember edge)).2.2 D edge⟩⟩
  obtain ⟨f,hf,spec⟩ := ZFC.uniformize_formula_l I hZFC φ ρ total
  exact ⟨f,hf,fun β γ h => (common β γ).mp (spec β γ h)⟩

end YesMetaZFC.SetTheory.Stationary
