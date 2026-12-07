import YesMetaZFC.SetTheory.Stationary.BadShell
import YesMetaZFC.SetTheory.Stationary.CountableCompatibility
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness

section _merged_0_BadShellBudget
/-! # 由预稠密性构造实际坏壳预算 -/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 给定实际秩窗 W，所有平稳坏壳都在 W 内找到预稠密族的相容条件和共同加强。 -/
noncomputable def Bh_budget_window_d (ω β V D W : M.Domain) : Prop :=
  ∀ K U E A S, V_d I β K → M.IsPowerSetOf U K → Sp_inter_d D K E →
    Bh_badset_d I ω β K U E A → Fs_stationary_d I ω U S A →
    ∃ b c, M.mem b W ∧ M.mem c W ∧ M.mem b D ∧ Ct_cond_d I ω V b ∧
      Ct_cond_d I ω V c ∧ Ft_le_d (M := M) c A ∧ Ft_le_d (M := M) c b

set_predicate bh_budget_window_native_d / bh_budget_window_m (ω β V D W) in M using I satisfies bh_budget_window_native_sat_l :=
  ⟪∀ x5 x6 x7 x8 x9, v_sat_l(β, x5) ∧ Formula.satisfies_isPowerSet_iff(x6, x5) ∧
    Sp_inter_d(D, x5, x7) ∧ Bh_badset_d(ω, β, x5, x6, x7, x8) ∧ Fs_stationary_d(ω, x6, x9, x8) → ∃ x10 ∈ W, 
    ∃ x11 ∈ W, x10 ∈ D ∧ Ct_cond_d(ω, V, x10) ∧ Ct_cond_d(ω, V, x11) ∧ Ft_le_d(x11, x8) ∧ Ft_le_d(x11, x10)⟫

theorem bh_budget_window_sat_l (hE : Extensional M) {n} (ρ : Env M n) (ω β V D W : Term n) :
    Formula.satisfies ρ (bh_budget_window_m (𝒞 := 𝒞) ω β V D W) ↔
      Bh_budget_window_d I (ω.eval ρ) (β.eval ρ) (V.eval ρ) (D.eval ρ) (W.eval ρ) := by
  simp only [bh_budget_window_m, Bh_budget_window_d, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_existsMem_iff, Formula.satisfies_mem_iff,
    v_sat_l I hE, Formula.satisfies_isPowerSet_iff, sp_inter_sat_l, bh_badset_sat_l I hE,
    fs_stationary_sat_l I hE, ct_cond_sat_l I hE, ft_le_sat_l, Definitional.Term.eval_weaken]
  constructor
  · intro h K U E A S hK hU hE hA hS
    obtain_dep ⟨b, hb, c, hc, h⟩ := h K U E A S ⟨hK, hU, hE, hA, hS⟩
    exact ⟨b, c, hb, hc, h⟩
  · intro h K U E A S h'
    obtain_dep ⟨b, c, hb, hc, h⟩ := h K U E A S h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2
    exact ⟨b, hb, c, hc, h⟩

/-- 固定底层序数，由预稠密性给平稳坏壳的共同加强留出秩窗。 -/
theorem bh_budget_above_l (hZF : M.Models ZF) {ω δ V D a β : M.Domain}
    (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ) (hV : V_d I δ V)
    (ha : M.mem a V) (predense : Ct_predense_d I ω V D) (hβ : M.mem β δ) :
    ∃ γ, M.mem γ δ ∧ M.mem β γ ∧
      ∃ W, V_d I γ W ∧ M.mem a W ∧ Bh_budget_window_d I ω β V D W := by
  let hKP := ZF.modelsKP hZF
  obtain_dep ⟨K, hK⟩ := ZF.v_exists_l I hZF (hδ.1.mem hβ)
  obtain_dep ⟨U, hU⟩ := ZF.exists_powerSet hZF K
  obtain_dep ⟨E, hE⟩ := sp_inter_exists_l hKP D K
  obtain_dep ⟨A, hA⟩ := bh_badset_exists_l I hZF ω β K U E
  have hUV := v_power_mem_l I hV hδ (ZF.v_mem_l I hZF hK hV hβ) hU
  have hAV := hA.rank_l I hZF hδ hV hUV
  -- 若原坏壳平稳，先取同一塔中的实际共同加强，再给其秩留出窗口。
  have caseSplit : ∃ b c, M.mem b V ∧ M.mem c V ∧ ∀ S, Fs_stationary_d I ω U S A →
      M.mem b D ∧ Ct_cond_d I ω V b ∧ Ct_cond_d I ω V c ∧
        Ft_le_d (M := M) c A ∧ Ft_le_d (M := M) c b := by
    classical
    by_cases hs : ∃ S, Fs_stationary_d I ω U S A
    · obtain_dep ⟨S, hs⟩ := hs
      have cond : Ct_cond_d I ω V A := ⟨⟨hAV, U, S, hs.union_l I hZF hω, hs⟩,
        fun Z hZ => ((hA Z).mp hZ).2.1⟩
      obtain_dep ⟨b, hb, hb', c, hc, hca, hcb⟩ := predense A cond
      exact ⟨b, c, hb'.1.1, hc.1.1, fun _ _ => ⟨hb, hb', hc, hca, hcb⟩⟩
    · exact ⟨a, a, ha, ha, fun S hS => (hs ⟨S, hS⟩).elim⟩
  obtain_dep ⟨b, c, hb, hc, compatible⟩ := caseSplit
  obtain_dep ⟨J, hJ, ab, cb⟩ := v_joint_bound_l I hV ha hb
  obtain_dep ⟨T, hT, JT, cT⟩ := v_joint_bound_l I hV hJ hc
  obtain_dep ⟨ξ, G, hξ, hG, TG⟩ := (ZF.v_unfold_l I hZF hV T).mp hT
  have membership (x : M.Domain) (hx : M.MemberSubset x G) {γ W : M.Domain}
      (hW : V_d I γ W) (hξγ : M.mem ξ γ) : M.mem x W :=
    (ZF.v_unfold_l I hZF hW x).mpr ⟨ξ, G, hξγ, hG, hx⟩
  have above : ∃ γ, M.mem γ δ ∧ M.mem β γ ∧ M.mem ξ γ := by
    rcases hδ.1.wellOrder.linear.compare β hβ ξ hξ with eq | lt | gt
    · obtain_dep ⟨γ, hγ, hξγ⟩ := hδ.2.2 ξ hξ
      exact ⟨γ, hγ, (hZF.1.eq_of_same_members β ξ eq).symm ▸ hξγ, hξγ⟩
    · obtain_dep ⟨γ, hγ, hξγ⟩ := hδ.2.2 ξ hξ
      exact ⟨γ, hγ, (hδ.1.mem hγ).transitive ξ hξγ β lt, hξγ⟩
    · obtain_dep ⟨γ, hγ, hβγ⟩ := hδ.2.2 β hβ
      exact ⟨γ, hγ, hβγ, (hδ.1.mem hγ).transitive β hβγ ξ gt⟩
  obtain_dep ⟨γ, hγ, hβγ, hξγ⟩ := above
  obtain_dep ⟨W, hW⟩ := ZF.v_exists_l I hZF (hδ.1.mem hγ)
  refine_pack ⟨γ, hγ, hβγ, W, hW, membership a (fun x hx => TG x (JT x (ab x hx))) hW hξγ, ?_⟩
  intro K' U' E' A' S hK' hU' hE' hA' hS
  have eK := ZF.v_unique_l I hZF hK hK'
  subst K'
  have eU := hZF.1.eq_of_same_members U U' (fun x => (hU x).trans (hU' x).symm)
  subst U'
  have eE := hZF.1.eq_of_same_members E E' (fun x => (hE x).trans (hE' x).symm)
  subst E'
  have eA := hZF.1.eq_of_same_members A A' (fun x => (hA x).trans (hA' x).symm)
  subst A'
  exact ⟨b, c, membership b (fun x hx => TG x (JT x (cb x hx))) hW hξγ,
    membership c (fun x hx => TG x (cT x hx)) hW hξγ, compatible S hS⟩

/-- 对每个 β，真实坏壳的相容条件有共同预算。整个预算函数由 ZFC 集合选择产生。 -/
theorem bh_budget_exists_l (hZFC : M.Models ZFC) {ω δ V D a : M.Domain}
    (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ) (hV : V_d I δ V)
    (ha : M.mem a V) (predense : Ct_predense_d I ω V D) :
    ∃ f, M.IsSetFunctionFromTo I f δ δ ∧ ∀ β γ, M.PairMember I β γ f →
      M.mem β γ ∧ ∃ W, V_d I γ W ∧ M.mem a W ∧ Bh_budget_window_d I ω β V D W := by
  let hZF := ZFC.models_zf_l hZFC
  let ρ : Env M 4 := ⟨Fin.cases a (Fin.cases D (Fin.cases V (fun _ => ω))), fun _ => a⟩
  let φ : BinarySchema 4 := {
    code := closedₛ .conj (.mem (.bound 1) .newest)
      (.existsE (.conj (v_m 𝒞 (.bound 1) .newest)
        (.conj (.mem (.bound 3) .newest)
          (bh_budget_window_m (𝒞 := 𝒞) (.bound 6) (.bound 2) (.bound 5) (.bound 4) .newest)))) }
  have read β γ : φ.denote ρ β γ ↔
      M.mem β γ ∧ ∃ W, V_d I γ W ∧ M.mem a W ∧ Bh_budget_window_d I ω β V D W := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_exists_iff, v_sat_l I hZF.1, bh_budget_window_sat_l I hZF.1]
    rfl
  have total β (hβ : M.mem β δ) : ∃ γ, M.mem γ δ ∧ φ.denote ρ β γ := by
    obtain_dep ⟨γ, hγ, h⟩ := bh_budget_above_l I hZF hω hδ hV ha predense hβ
    exact ⟨γ,hγ,(read β γ).mpr h⟩
  obtain_dep ⟨f, hf, spec⟩ := ZFC.uniformize_formula_l I hZFC φ ρ total
  exact ⟨f, hf, fun β γ h => (read β γ).mp (spec β γ h)⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_BadShellBudget

section _merged_1_BadShellCommonBudget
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
    obtain_dep ⟨g,hg,choose⟩ := ZFC.uniformize_formula_l I hZFC ψ (θ β) (X := ω) (Y := δ) (by
      intro n hn
      obtain_dep ⟨D,_,edge⟩ := hF.2.2 n hn
      obtain_dep ⟨ξ,hξ,win⟩ := bh_budget_above_l I hZF hω lim hV ha (tasks n D edge) hβ
      exact ⟨ξ,hξ,(single β n ξ).mpr ⟨D,edge,win⟩⟩)
    obtain_dep ⟨R,hR⟩ := ZF.exists_range_of_setFunction hZF I hg.1 hg.2.1
    obtain_dep ⟨η,hη,bound⟩ :=
      (Structure.IsCofinality.range_bounded_of_domain_mem hZF I hδ hωδ hg hR).exists_bound
    obtain_dep ⟨γ,hγ,hηγ⟩ := lim.2.2 η hη
    obtain_dep ⟨W,hW⟩ := ZF.v_exists_l I hZF (lim.1.mem hγ)
    have window n (hn : M.mem n ω) : M.mem β γ ∧ M.mem a W ∧
        ∀ D, M.PairMember I n D F → Bh_budget_window_d I ω β V D W := by
      obtain_dep ⟨ξ,_,edge⟩ := hg.2.2 n hn
      obtain_dep ⟨D,hD,hβξ,T,hT,haT,win⟩ := (single β n ξ).mp (choose n ξ edge)
      have hξγ : M.mem ξ γ := by
        rcases bound ξ ((hR ξ).mpr ⟨n,edge⟩) with he | hξη
        · exact he.symm ▸ hηγ
        · exact (lim.1.mem hγ).transitive η hηγ ξ hξη
      have into := ZF.v_mono_l I hZF hT hW ((lim.1.mem hγ).transitive ξ hξγ)
      refine ⟨(lim.1.mem hγ).transitive ξ hξγ β hβξ,into a haT,fun E hE => ?_⟩
      have eq := hF.1.2 n D E hD hE
      subst E
      intro K U E B S hK hU hE hB hS
      obtain_dep ⟨b,c,hb,hc,rest⟩ := win K U E B S hK hU hE hB hS
      exact ⟨b,c,into b hb,into c hc,rest⟩
    obtain_dep ⟨n,_,hn⟩ := hω.1.1
    exact ⟨γ,hγ,(common β γ).mpr ⟨(window n hn).1,W,hW,(window n hn).2.1,
      fun n D edge => (window n (hF.input_mem_of_pairMember edge)).2.2 D edge⟩⟩
  obtain_dep ⟨f,hf,spec⟩ := ZFC.uniformize_formula_l I hZFC φ ρ total
  exact ⟨f,hf,fun β γ h => (common β γ).mp (spec β γ h)⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_BadShellCommonBudget
