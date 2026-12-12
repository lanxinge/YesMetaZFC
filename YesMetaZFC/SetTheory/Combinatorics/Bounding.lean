import YesMetaZFC.SetTheory.Combinatorics.Eventual
import YesMetaZFC.SetTheory.Combinatorics.FiniteError
import YesMetaZFC.SetTheory.Combinatorics.CofinalCover
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength
import YesMetaZFC.SetTheory.FunctionRetraction
import YesMetaZFC.SetTheory.DependentChoice

/-! # 无界数的不可数性与正则性 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem ev_le_trans_l (K : M.Models KP) {ω f g h} (hω : M.IsOmega ω)
    (hg : M.IsSetFunctionFromTo I g ω ω) (hh : M.IsSetFunctionFromTo I h ω ω)
    (hf : Ev_le_d I ω f g) (hg' : Ev_le_d I ω g h) : Ev_le_d I ω f h := by
  obtain ⟨n, hn, hn'⟩ := hf
  obtain ⟨m, hm, h'⟩ := hg'
  have o := hω.isOrdinal K
  have join k (hk : M.mem k ω) (hnk : M.MemberSubset n k) (hmk : M.MemberSubset m k) : Ev_le_d I ω f h := by
    refine ⟨k, hk, fun i hi hk a c hia hic => ?_⟩
    obtain ⟨b, _, hib⟩ := hg.2.2 i hi
    rcases hn' i hi (fun hi => hk (hnk i hi)) a b hia hib with ab | rfl
    · rcases h' i hi (fun hi => hk (hmk i hi)) b c hib hic with bc | rfl
      · exact Or.inl ((o.mem (hh.output_mem_of_pairMember hic)).transitive b bc a ab)
      · exact Or.inl ab
    · exact h' i hi (fun hi => hk (hmk i hi)) a c hib hic
  rcases o.compare_eq_l K.1 hn hm with rfl | hnm | hmn
  · exact join n hn (fun _ h => h) (fun _ h => h)
  · exact join m hm ((o.mem hm).transitive n hnm) (fun _ h => h)
  · exact join n hn (fun _ h => h) ((o.mem hn).transitive m hmn)

private set_predicate Ev_value_d / ev_value_m (C n i x) in M using I :=
  ⟪∃ f, Formula.satisfies_orderedPairMem_iff(i, f, C) ∧ Formula.satisfies_orderedPairMem_iff(n, x, f)⟫

private set_predicate Ev_diag_d / ev_diag_m (C n k) in M using I :=
  ⟪∀ i x, (i ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(i, n)) → Ev_value_d(C, n, i, x) → x ∈ k⟫

private set_predicate Ev_diag_min_d / ev_diag_min_m (C n k) in M using I :=
  ⟪Ev_diag_d(C, n, k) ∧ ∀ j ∈ k, ¬ Ev_diag_d(C, n, j)⟫

/-- 在第 n 个坐标，取前 n+1 行的值的严格上界。 -/
theorem ev_countable_seq_bound_l (Z : M.Models ZF) {ω N C} (hω : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (hC : M.IsSetFunctionFromTo I C ω N) :
    ∃ g, M.mem g N ∧ ∀ i f, M.PairMember I i f C → Ev_le_d I ω f g := by
  let K := ZF.modelsKP Z
  let o := hω.isOrdinal K
  have fn {i f} (h : M.PairMember I i f C) := (hN f).mp (hC.output_mem_of_pairMember h)
  have cut n (hn : M.mem n ω) : ∃ k, M.mem k ω ∧ Ev_diag_d I C n k := by
    obtain ⟨m, hm, hmω⟩ := hω.1.2 n hn
    let η := (⟨fun _ => C, fun _ => C⟩ : Env M 1).push n
    let φ : BinarySchema 2 := {code := closedₛ (ev_value_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
    let ψ : UnarySchema 3 := {code := closedₛ (Formula.existsMem (.bound 1)
      (ev_value_m (𝒞 := 𝒞) (.bound 4) (.bound 3) .newest (.bound 1)))}
    have read i x : φ.denote η i x ↔ Ev_value_d I C n i x := readₛ ev_value_sat_l I _ _ _ _ _
    have sat x : ψ.denote (η.push m) x ↔ ∃ i, M.mem i m ∧ Ev_value_d I C n i x := by
      simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, ev_value_sat_l I]
      rfl
    obtain ⟨D, hD⟩ := ZF.separation_exists_d Z ψ (η.push m) ω
    have hD' x : M.mem x D ↔ ∃ i, M.mem i m ∧ φ.denote η i x := by
      refine (hD x).trans ⟨fun h => ((sat x).mp h.2).imp (fun i h => ⟨h.1, (read i x).mpr h.2⟩), ?_⟩
      rintro ⟨i, hi, h⟩
      obtain ⟨f, hif, hnx⟩ := (read i x).mp h
      exact ⟨(fn hif).output_mem_of_pairMember hnx, (sat x).mpr ⟨i, hi, f, hif, hnx⟩⟩
    have hfin := ZF.finite_defined_image_l I Z hω
      (⟨m, hmω, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ : Finite_d I ω m) φ η (by
        intro i hi
        obtain ⟨f, _, hif⟩ := hC.2.2 i (hω.transitive K m hmω i hi)
        obtain ⟨x, _, hnx⟩ := (fn hif).2.2 n hn
        exact ⟨x, (read i x).mpr ⟨f, hif, hnx⟩⟩) (by
          intro i _ x y hx hy
          obtain ⟨f, hf, hx⟩ := (read i x).mp hx
          obtain ⟨g, hg, hy⟩ := (read i y).mp hy
          have he := hC.1.2 i f g hf hg
          subst g
          exact (fn hf).1.2 n x y hx hy) hD'
    obtain ⟨k, hk, hb⟩ := (fe_fin_iff_bound_l I Z hω (fun x hx => ((hD x).mp hx).1)).mp hfin
    exact ⟨k, hk, fun i x hi hx => hb x ((hD' x).mpr ⟨i, (hm i).mpr
      (hi.elim Or.inl (fun e => Or.inr (fun a => e ▸ Iff.rfl))), (read i x).mpr hx⟩)⟩
  let η : Env M 1 := ⟨fun _ => C, fun _ => C⟩
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C
  let θ : UnarySchema 2 := {code := closedₛ (ev_diag_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let φ : BinarySchema 2 := {code := closedₛ (.conj (.mem .newest (.bound 3))
    (ev_diag_min_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest))}
  have read n k : φ.denote ρ n k ↔ M.mem k ω ∧ Ev_diag_min_d I C n k := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, ev_diag_min_sat_l I Z.1]
    rfl
  obtain ⟨g, hg, h⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := ω) (by
    intro n hn
    have sat k : θ.denote (η.push n) k ↔ Ev_diag_d I C n k := readₛ ev_diag_sat_l I Z.1 _ _ _ _
    obtain ⟨k, hk, hc⟩ := cut n hn
    obtain ⟨l, ol, hl, hmin⟩ := ZF.ordinal_min_l Z θ (η.push n) (o.mem hk) ((sat k).mpr hc)
    have hlω : M.mem l ω := by
      rcases KP.ordinal_trichotomy_l K ol (o.mem hk) with e | h | h
      · exact e.symm ▸ hk
      · balance [o.transitive]
      · exact (hmin k h ((sat k).mpr hc)).elim
    exact ⟨l, (read n l).mpr ⟨hlω, (sat l).mp hl, fun j hj h => hmin j hj ((sat j).mpr h)⟩⟩) (by
    intro n _ k l hk hl
    obtain ⟨hkω, hk, hkm⟩ := (read n k).mp hk
    obtain ⟨hlω, hl, hlm⟩ := (read n l).mp hl
    exact (o.compare_eq_l Z.1 hkω hlω).elim id
      (fun h => (h.elim (fun h => hlm k h hk) (fun h => hkm l h hl)).elim))
    (fun n k _ h => ((read n k).mp h).1)
  refine ⟨g, (hN g).mpr hg, fun i f hif => ⟨i, hC.input_mem_of_pairMember hif, fun n hn hni a b hna hnb => ?_⟩⟩
  have hi := hC.input_mem_of_pairMember hif
  have hle : M.mem i n ∨ i = n := (o.compare_eq_l Z.1 hi hn).elim Or.inr (fun h => Or.inl (h.resolve_right hni))
  exact Or.inl (((read n b).mp ((h n b).mp hnb).2).2.1 i a hle ⟨f, hif, hna⟩)

/-- 任一内部可数函数族最终有界。 -/
theorem ev_countable_bound_l (Z : M.Models ZF) {ω N F} (hω : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (hF : M.MemberSubset F N) (hc : M.CardinalLessOrEqual I F ω) :
    Ev_bound_d I ω N F := by
  classical
  by_cases h : ∃ f, M.mem f F
  · obtain ⟨a, ha⟩ := h
    obtain ⟨e, he⟩ := hc
    obtain ⟨C, hC, ht⟩ := ZF.injection_retract_l I Z he (fun _ h => h) ha
    have g : M.IsSetFunctionFromTo I C ω N := ⟨hC.1, hC.2.1, fun i hi =>
      (hC.2.2 i hi).imp fun f h => ⟨hF f h.1, h.2⟩⟩
    obtain ⟨r, hr, h⟩ := ev_countable_seq_bound_l I Z hω hN g
    exact ⟨r, hr, fun f hf => by obtain ⟨i, _, hfi⟩ := he.1.2.2 f hf; exact h i f (ht f i hfi)⟩
  · obtain ⟨g, hg⟩ := ZF.exists_identityBijection Z I ω
    exact ⟨g, (hN g).mpr hg.1.1, fun f hf => (h ⟨f, hf⟩).elim⟩

theorem ev_b_gt_omega_l (Z : M.Models ZF) {ω N κ} (hω : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (hκ : M.IsOrdinal κ) (hb : Ev_b_d I ω N κ) : M.mem ω κ := by
  let K := ZF.modelsKP Z
  obtain ⟨F, hF, h, f, hf⟩ := hb.1
  rcases KP.ordinal_trichotomy_l K (hω.isOrdinal K) hκ with he | he | he
  · exact (h (ev_countable_bound_l I Z hω hN hF ⟨f, he.symm ▸ hf⟩)).elim
  · exact he
  · obtain ⟨g, hg⟩ := ZF.exists_inclusionInjection Z I (hω.transitive K κ he)
    exact (h (ev_countable_bound_l I Z hω hN hF (ZF.exists_compositionInjection Z I hf hg))).elim

private set_predicate Ev_cut_bound_d / ev_cut_bound_m (ω C i g) in M using I :=
  ⟪∀ B, Formula.satisfies_orderedPairMem_iff(i, B, C) → ∀ f ∈ B, Ev_le_d(ω, f, g)⟫

/-- 无界数正则。较短共尾列的每个截断族有界，其上界族仍有界。 -/
theorem ev_b_regular_l (Z : M.Models ZFC) {ω N κ} (hω : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (hκ : M.IsCardinal I κ) (hb : Ev_b_d I ω N κ) :
    M.IsRegularCardinal I κ := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  have hlim := ZF.infiniteCardinal_isLimitOrdinal z I hω (ZF.omega_cardinal_l I z hω)
    ⟨hκ, ZF.exists_inclusionInjection z I (hκ.1.transitive ω (ev_b_gt_omega_l I z hω hN hκ.1 hb))⟩
  refine ⟨hκ, hlim.hasCofinalOrdinalSequence_self z I, fun a ⟨L, hL⟩ => ?_⟩
  have seq := hL.isIncreasing.1.1
  rcases KP.ordinal_trichotomy_l K hκ.1 seq.1 with h | h | ha
  · exact Or.inl h
  · exact Or.inr h
  exfalso
  obtain ⟨F, hF, hu, f, hf⟩ := hb.1
  have lf : M.IsSetFunctionFromTo I L a κ := ⟨seq.2.1, seq.2.2, fun i hi =>
    ((seq.2.2 i).mp hi).imp fun x hx => ⟨hL.value_mem hi hx, hx⟩⟩
  obtain ⟨R, hR, hu'⟩ := hL.isLimit.2.2
  obtain ⟨_, C, hC, small, cover⟩ := cf_cut_family_l I z lf hf (fun j hj => by
    obtain ⟨x, hx, hjx⟩ := (hu' j).mp hj
    obtain ⟨i, hix⟩ := (hR x).mp hx
    exact ⟨i, x, hix, hjx⟩)
  let φ : BinarySchema 2 := {code := closedₛ (ev_cut_bound_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C
  have read i g : φ.denote ρ i g ↔ Ev_cut_bound_d I ω C i g := readₛ ev_cut_bound_sat_l I Z.1 _ _ _ _ _
  obtain ⟨G, hG, hspec⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := a) (Y := N) (by
    intro i hi
    obtain ⟨B, _, hB⟩ := hC.2.2 i hi
    obtain ⟨hBF, b, hbκ, hbB⟩ := small i B hB
    obtain ⟨g, hg, hgb⟩ := ev_small_bound_l I hb hbκ (fun f hf => hF f (hBF f hf)) hbB
    exact ⟨g, hg, (read i g).mpr (fun B' hB' => hC.1.2 i B B' hB hB' ▸ hgb)⟩)
  obtain ⟨U, hU⟩ := ZF.exists_range_of_setFunction z I hG.1 hG.2.1
  have hGU : M.IsSetFunctionFromTo I G a U := ⟨hG.1, hG.2.1, fun i hi =>
    (hG.2.2 i hi).imp fun g hg => ⟨(hU g).mpr ⟨i, hg.2⟩, hg.2⟩⟩
  have onto : M.IsSetSurjectiveOnto I G a U := fun g hg =>
    ((hU g).mp hg).imp fun i hi => ⟨hG.input_mem_of_pairMember hi, hi⟩
  obtain ⟨g, hg, h⟩ := ev_small_bound_l I hb ha (F := U)
    (fun g hg => ((hU g).mp hg).elim (fun _ h => hG.output_mem_of_pairMember h))
    (ZF.ordinal_image_bound_l I z seq.1 (ZF.exists_inclusionInjection z I (fun _ h => h)) hGU onto)
  exact hu ⟨g, hg, fun t ht => by
    obtain ⟨i, B, hiB, hBt⟩ := cover t ht
    obtain ⟨r, hr, hir⟩ := hG.2.2 i (hC.input_mem_of_pairMember hiB)
    exact ev_le_trans_l I K hω ((hN r).mp hr) ((hN g).mp hg)
      ((read i r).mp (hspec i r hir) B hiB t hBt) (h r ((hU r).mpr ⟨i, hir⟩))⟩

end YesMetaZFC.SetTheory.Combinatorics
