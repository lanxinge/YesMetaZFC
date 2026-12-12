import YesMetaZFC.SetTheory.Topology.PsiAccumulation
import YesMetaZFC.SetTheory.Topology.VietorisFilter
import YesMetaZFC.SetTheory.Filter.Extension
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # Ψ 超空间的自由超滤极限与选择子 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Descriptive Combinatorics FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Bl_selector_d / bl_selector_m (ω C D f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f, D, ω) ∧
    ∀ i x, Formula.satisfies_orderedPairMem_iff(i, x, f) → Bl_point_d(C, i, x)⟫

set_predicate Psi_positive_d / psi_positive_m (C p a) in M using I :=
  ⟪∃ T ∈ p, ∀ i, i ∈ T ↔ Bl_trace_d(C, a, i)⟫

set_predicate Psi_selector_test_d / psi_selector_test_m (ω C p L) in M using I :=
  ⟪∀ D ∈ p, ∀ f W, Bl_selector_d(ω, C, D, f) → Formula.satisfies_isRange_iff(W, f) →
    ∃ a ∈ L, ¬ Fe_orth_d(ω, W, a)⟫

private set_predicate Bl_choice_d / bl_choice_m (C O i x) in M using I :=
  ⟪Bl_point_d(C, i, x) ∧ ¬ x ∈ O⟫

private set_predicate Bl_min_choice_d / bl_min_choice_m (C O i x) in M using I :=
  ⟪Bl_choice_d(C, O, i, x) ∧ ∀ y ∈ x, ¬ Bl_choice_d(C, O, i, y)⟫

/-- 每个块取避开给定集合的最小自然数，得到内部选择子。 -/
theorem bl_selector_avoid_l (Z : M.Models ZF) {ω P C D O} (hω : M.IsOmega ω)
    (hC : Bl_seq_d I ω P C) (h : ∀ i, M.mem i D → ∃ x, Bl_point_d I C i x ∧ ¬ M.mem x O) :
    ∃ f, Bl_selector_d I ω C D f ∧ ∀ i x, M.PairMember I i x f → ¬ M.mem x O := by
  let o := hω.isOrdinal (ZF.modelsKP Z)
  let φ : BinarySchema 2 := {code := closedₛ (bl_min_choice_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => C, fun _ => C⟩ : Env M 1).push O
  have read i x : φ.denote ρ i x ↔ Bl_min_choice_d I C O i x := readₛ bl_min_choice_sat_l I _ _ _ _ _
  have nat {i x} (h : Bl_choice_d I C O i x) : M.mem x ω := by
    obtain ⟨⟨B, hb, h⟩, _⟩ := h
    exact (hC.2.1 i B hb).1 x h
  obtain ⟨f, hf, h'⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := D) (target := ω) (by
    intro i hi
    let ψ : UnarySchema 3 := {code := closedₛ (bl_choice_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
    have r x : ψ.denote (ρ.push i) x ↔ Bl_choice_d I C O i x := readₛ bl_choice_sat_l I _ _ _ _ _
    obtain ⟨x, hx⟩ := h i hi
    obtain ⟨y, _, hy, hm⟩ := ZF.ordinal_min_l Z ψ (ρ.push i) (o.mem (nat hx)) ((r x).mpr hx)
    exact ⟨y, (read i y).mpr ⟨(r y).mp hy, fun z hz h => hm z hz ((r z).mpr h)⟩⟩) (by
    intro i _ x y hx hy
    obtain ⟨hx, hxm⟩ := (read i x).mp hx
    obtain ⟨hy, hym⟩ := (read i y).mp hy
    exact (o.compare_eq_l Z.1 (nat hx) (nat hy)).elim id
      (fun h => (h.elim (fun h => hym x h hx) (fun h => hxm y h hy)).elim))
    (fun i x _ h => nat ((read i x).mp h).1)
  exact ⟨f, ⟨hf, fun i x e => ((read i x).mp ((h' i x).mp e).2).1.1⟩,
    fun i x e => ((read i x).mp ((h' i x).mp e).2).1.2⟩

theorem psi_positive_set_l (Z : M.Models ZF) (A C p : M.Domain) :
    ∃ L, ∀ a, M.mem a L ↔ M.mem a A ∧ Psi_positive_d I C p a := by
  let φ : UnarySchema 2 := {code := closedₛ (psi_positive_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => C, fun _ => C⟩ : Env M 1).push p
  obtain ⟨L, hL⟩ := ZF.separation_exists_d Z φ ρ A
  exact ⟨L, fun a => (hL a).trans (and_congr_right fun _ => by exact readₛ psi_positive_sat_l I _ _ _ _)⟩

/-- 论文引理 2.2，对实际的正迹族，选择子条件与 Vietoris 滤极限等价。 -/
theorem psi_selector_lim_iff_l (Z : M.Models ZF) {ω A X τ H σ P C N p L} (hω : M.IsOmega ω)
    (hA : Fe_ad_d I ω A) (hΨ : Psi_space_d I ω A X τ) (hτ : Top_d X τ)
    (hH : Vt_space_d X τ H) (hσ : ∀ U, M.mem U σ ↔ Vt_open_d I ω H τ U)
    (hC : Bl_seq_d I ω P C) (hN : M.IsPowerSetOf N ω) (hp : Maximal_d ω p)
    (hfree : ∀ T, Finite_d I ω T → ¬ M.mem T p)
    (hL : ∀ a, M.mem a L ↔ M.mem a A ∧ Psi_positive_d I C p a) :
    Psi_selector_test_d I ω C p L ↔ M.mem L H ∧ Tp_filter_lim_d I p σ C L := by
  let K := ZF.modelsKP Z
  have sub : M.MemberSubset L A := fun a ha => ((hL a).mp ha).1
  have block : ∀ i B, M.PairMember I i B C → M.mem B H := by balance [psi_block_mem_l]
  constructor
  · intro h
    obtain ⟨o, ho⟩ := KP.exists_empty K
    have ne : ∃ a, M.mem a L := by
      obtain ⟨f, hf, _⟩ := bl_selector_avoid_l I Z hω hC (D := ω) (O := o) (fun i hi => by
        obtain ⟨B, _, hiB⟩ := hC.1.2.2 i hi
        obtain ⟨x, hx, _⟩ := (hC.2.1 i B hiB).2.2
        exact ⟨x, ⟨B, hiB, hx⟩, ho x⟩)
      obtain ⟨W, hW⟩ := ZF.exists_range_of_setFunction Z I hf.1.1 hf.1.2.1
      exact (h ω hp.1.2.1 f W hf hW).imp (fun _ h => h.1)
    have hl := (hH L).mpr ⟨psi_closed_ad_l I Z hω hA hΨ sub, ne.imp (fun _ h => ⟨h, h⟩)⟩
    refine ⟨hl, (vt_filter_lim_iff_l I Z hω hτ hH hσ hp.1 hC.1 block hl).mpr ⟨?_, ?_⟩⟩
    · intro O ho hLO
      obtain ⟨T, hT⟩ := bl_inside_exists_l I Z ω C O
      classical
      by_cases hpT : M.mem T p
      · exact ⟨T, hpT, fun i hi => ((hT i).mp hi).2⟩
      obtain ⟨D, hD⟩ := KP.difference_exists_d K T ω
      have hpD := (maximal_decides_d K hN hp (fun i hi => ((hT i).mp hi).1) hD).resolve_left hpT
      obtain ⟨f, hf, hfo⟩ := bl_selector_avoid_l I Z hω hC (D := D) (O := O) (fun i hi => by
        obtain ⟨B, _, hiB⟩ := hC.1.2.2 i ((hD i).mp hi).1
        exact Classical.byContradiction fun he => ((hD i).mp hi).2 ((hT i).mpr ⟨((hD i).mp hi).1,
          B, hiB, fun x hx => Classical.byContradiction (fun hxo => he ⟨x, ⟨B, hiB, hx⟩, hxo⟩)⟩))
      obtain ⟨W, hW⟩ := ZF.exists_range_of_setFunction Z I hf.1.1 hf.1.2.1
      obtain ⟨a, ha, haW⟩ := h D hpD f W hf hW
      obtain ⟨F, hf, hFO⟩ := ((hΨ.2 O).mp ho).2 a (sub a ha) (hLO a ha)
      exact (haW ⟨F, hf, fun x hx hxa => ((hFO x hxa).resolve_left (by
        obtain ⟨i, hix⟩ := (hW x).mp hx
        exact hfo i x hix))⟩).elim
    · intro V hv ⟨a, ha, haV⟩
      obtain ⟨T, ht, hT⟩ := ((hL a).mp ha).2
      obtain ⟨F, hf, hF⟩ := ((hΨ.2 V).mp hv).2 a (sub a ha) haV
      obtain ⟨k, hk, avoid⟩ := bl_finite_avoid_l I Z hω hC hf
      obtain ⟨E, hE⟩ := KP.difference_exists_d K k ω
      have he := (maximal_decides_d K hN hp (hω.transitive K k hk) hE).resolve_left
        (hfree k ⟨k, hk, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩)
      obtain ⟨D, hd, hDT, hDE⟩ := hp.1.2.2.2 T E ht he
      refine ⟨D, hd, fun i hi => ?_⟩
      obtain ⟨B, hiB, x, hxB, hxa⟩ := (hT i).mp (hDT i hi)
      exact ⟨B, hiB, x, hxB, (hF x hxa).resolve_right (fun hx => avoid i
        ((hE i).mp (hDE i hi)).1 ((hE i).mp (hDE i hi)).2 ⟨B, hiB, x, hxB, hx⟩)⟩
  · rintro ⟨hl, h⟩ D hd f W hf hW
    have up := ((vt_filter_lim_iff_l I Z hω hτ hH hσ hp.1 hC.1 block hl).mp h).1
    apply Classical.byContradiction
    intro hn
    obtain ⟨Y, hY⟩ := KP.difference_exists_d K W ω
    obtain ⟨O, hO⟩ := KP.exists_unionOfTwo K L Y
    have ho := psi_mix_open_l I Z hA hΨ sub (fun x hx => ((hY x).mp hx).1) hO (by
      intro a ha
      have he : Fe_orth_d I ω W a := Classical.byContradiction (fun h => hn ⟨a, ha, h⟩)
      obtain ⟨F, hF, h⟩ := he
      exact ⟨F, hF, fun x hx => (Classical.em (M.mem x W)).elim (fun hxw => Or.inr (h x hxw hx))
        (fun hxw => Or.inl ((hY x).mpr ⟨(hA.1 a (sub a ha)).1 x hx, hxw⟩))⟩)
    obtain ⟨E, he, hE⟩ := up O ho (fun x hx => (hO x).mpr (Or.inl hx))
    obtain ⟨B, hb, hBD, hBE⟩ := hp.1.2.2.2 D E hd he
    obtain ⟨i, hi⟩ := hp.2.1 B hb
    obtain ⟨x, hxω, hix⟩ := hf.1.2.2 i (hBD i hi)
    obtain ⟨C₀, hiC, hC₀⟩ := hE i (hBE i hi)
    obtain ⟨C₁, hiC', hx⟩ := hf.2 i x hix
    have e := hC.1.1.2 i C₁ C₀ hiC' hiC
    exact ((hO x).mp (hC₀ x (e ▸ hx))).elim
      (fun h => psi_ad_not_nat_l I Z hA (sub x h) hxω)
      (fun h => ((hY x).mp h).2 ((hW x).mpr ⟨i, hix⟩))

/-- 任意自由超滤极限的族点恰为正迹族，自然数点不会出现在极限中。 -/
theorem psi_lim_positive_l (Z : M.Models ZF) {ω A X τ H σ P C p F} (hω : M.IsOmega ω)
    (hA : Fe_ad_d I ω A) (hΨ : Psi_space_d I ω A X τ) (hτ : Top_d X τ)
    (hH : Vt_space_d X τ H) (hσ : ∀ U, M.mem U σ ↔ Vt_open_d I ω H τ U)
    (hC : Bl_seq_d I ω P C) (hp : IsFilter_d ω p) (proper : Proper_d p)
    (hfree : ∀ D, Finite_d I ω D → ¬ M.mem D p) (hF : M.mem F H)
    (lim : Tp_filter_lim_d I p σ C F) : ∀ a, M.mem a F ↔ M.mem a A ∧ Psi_positive_d I C p a := by
  let K := ZF.modelsKP Z
  have block := psi_block_mem_l I Z hA hΨ hH hC
  obtain ⟨up, down⟩ := (vt_filter_lim_iff_l I Z hω hτ hH hσ hp hC.1 block hF).mp lim
  have sub : M.MemberSubset F A := by
    intro x hx
    rcases (hΨ.1 x).mp (((hH F).mp hF).1.1 x hx) with hn | ha
    · obtain ⟨U, hu, hU⟩ := psi_isolated_l I K hΨ (fun h => psi_ad_not_nat_l I Z hA h hn) hn
      obtain ⟨o, ho⟩ := KP.exists_empty K
      have uf := ZF.finite_insert_l I Z hω (ZF.finite_empty_l I Z hω ho)
        (fun y => (hU y).trans ⟨Or.inr, fun h => h.elim (fun h => (ho y h).elim) id⟩)
      obtain ⟨D, hd, hD⟩ := down U hu ⟨x, hx, (hU x).mpr rfl⟩
      obtain ⟨k, hk, h⟩ := bl_finite_avoid_l I Z hω hC uf
      have ds : M.MemberSubset D k := fun i hi => Classical.byContradiction
        (fun h' => h i (hp.1 D hd i hi) h' (hD i hi))
      exact (hfree D ⟨k, hk, ZF.exists_inclusionInjection Z I ds⟩ hd).elim
    · exact ha
  intro a
  constructor
  · intro ha
    obtain ⟨V, hv, _, hV⟩ := psi_ad_clopen_l I Z hω hA hΨ (sub a ha)
    obtain ⟨D, hd, hD⟩ := down V hv ⟨a, ha, (hV a).mpr (Or.inl rfl)⟩
    obtain ⟨T, hT⟩ := bl_trace_exists_l I Z ω C a
    refine ⟨sub a ha, T, hp.2.2.1 D T hd (fun i hi => ?_) (fun i hi => ((hT i).mp hi).1), fun i => ?_⟩
    · obtain ⟨B, hiB, x, hx, hxV⟩ := hD i hi
      exact (hT i).mpr ⟨hp.1 D hd i hi, B, hiB, x, hx, ((hV x).mp hxV).resolve_left
        (fun e => psi_ad_not_nat_l I Z hA (sub a ha) (e ▸ (hC.2.1 i B hiB).1 x hx))⟩
    · exact (hT i).trans ⟨And.right, fun ⟨B, hiB, x, hx, hxa⟩ =>
        ⟨hC.1.input_mem_of_pairMember hiB, B, hiB, x, hx, hxa⟩⟩
  · rintro ⟨ha, T, ht, hT⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨V, _, h, hV⟩ := psi_ad_clopen_l I Z hω hA hΨ ha
    obtain ⟨O, ho, hO⟩ := h.2
    have hFO : M.MemberSubset F O := fun x hx => (hO x).mpr ⟨((hH F).mp hF).1.1 x hx,
      fun hv => ((hV x).mp hv).elim (fun e => hn (e ▸ hx)) (fun h =>
        psi_ad_not_nat_l I Z hA (sub x hx) ((hA.1 a ha).1 x h))⟩
    obtain ⟨D, hd, hD⟩ := up O ho hFO
    obtain ⟨E, he, hET, hED⟩ := hp.2.2.2 T D ht hd
    obtain ⟨i, hi⟩ := proper E he
    obtain ⟨B, hiB, x, hx, hxa⟩ := (hT i).mp (hET i hi)
    obtain ⟨B', hiB', hbo⟩ := hD i (hED i hi)
    have e := hC.1.1.2 i B B' hiB hiB'
    exact ((hO x).mp (hbo x (e ▸ hx))).2 ((hV x).mpr (Or.inr hxa))

end YesMetaZFC.SetTheory.Topology
