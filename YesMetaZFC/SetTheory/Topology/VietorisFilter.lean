import YesMetaZFC.SetTheory.Topology.Vietoris
import YesMetaZFC.SetTheory.Combinatorics.BlockSequence
import YesMetaZFC.SetTheory.Filter.Internal

/-! # Vietoris 滤极限的上、下判据 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Descriptive Combinatorics FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Tp_filter_lim_d / tp_filter_lim_m (p σ C F) in M using I :=
  ⟪∀ U ∈ σ, F ∈ U → ∃ D ∈ p, ∀ i ∈ D, ∃ B ∈ U, Formula.satisfies_orderedPairMem_iff(i, B, C)⟫

set_predicate Vt_filter_upper_d / vt_filter_upper_m (p τ C F) in M using I :=
  ⟪∀ O ∈ τ, F ⊆ O → ∃ D ∈ p, ∀ i ∈ D, Bl_inside_d(C, O, i)⟫

set_predicate Vt_filter_lower_d / vt_filter_lower_m (p τ C F) in M using I :=
  ⟪∀ U ∈ τ, (∃ x ∈ F, x ∈ U) → ∃ D ∈ p, ∀ i ∈ D, Bl_trace_d(C, U, i)⟫

private set_predicate Vt_finite_hits_d / vt_finite_hits_m (p C G) in M using I :=
  ⟪(∀ V ∈ G, ∃ D ∈ p, ∀ i ∈ D, Bl_trace_d(C, V, i)) →
    ∃ D ∈ p, ∀ i ∈ D, ∀ V ∈ G, Bl_trace_d(C, V, i)⟫

private theorem vt_finite_hits_l (Z : M.Models ZF) {ω p C G} (hω : M.IsOmega ω)
    (hp : IsFilter_d ω p) (hg : Finite_d I ω G) : Vt_finite_hits_d I p C G := by
  let φ : UnarySchema 2 := {code := closedₛ (vt_finite_hits_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => p, fun _ => p⟩ : Env M 1).push C
  have read G : φ.denote ρ G ↔ Vt_finite_hits_d I p C G := readₛ vt_finite_hits_sat_l I _ _ _ _
  apply (read G).mp (ZF.finite_ind_l I Z hω φ ρ ?_ ?_ G hg)
  · intro O ho
    exact (read O).mpr (fun _ => ⟨ω, hp.2.1, fun _ _ x hx => (ho x hx).elim⟩)
  · intro G U G' _ ih hG
    apply (read G').mpr
    intro h
    obtain ⟨A, ha, hA⟩ := (read G).mp ih (fun V hv => h V ((hG V).mpr (Or.inl hv)))
    obtain ⟨B, hb, hB⟩ := h U ((hG U).mpr (Or.inr rfl))
    obtain ⟨D, hd, hda, hdb⟩ := hp.2.2.2 A B ha hb
    exact ⟨D, hd, fun i hi V hv => ((hG V).mp hv).elim (hA i (hda i hi) V)
      (fun e => e.symm ▸ hB i (hdb i hi))⟩

/-- 一个滤子在 Vietoris 空间收敛，当且仅当它分别满足上、下条件。 -/
theorem vt_filter_lim_iff_l (Z : M.Models ZF) {ω X τ H σ p C P F} (hω : M.IsOmega ω)
    (hτ : Top_d X τ) (hH : Vt_space_d X τ H)
    (hσ : ∀ U, M.mem U σ ↔ Vt_open_d I ω H τ U)
    (hp : IsFilter_d ω p) (hC : M.IsSetFunctionFromTo I C ω P)
    (hCH : ∀ i A, M.PairMember I i A C → M.mem A H) (hF : M.mem F H) :
    Tp_filter_lim_d I p σ C F ↔ Vt_filter_upper_d I p τ C F ∧ Vt_filter_lower_d I p τ C F := by
  let K := ZF.modelsKP Z
  constructor
  · intro h
    constructor
    · intro O ho hFO
      obtain ⟨e, he⟩ := KP.exists_empty K
      obtain ⟨U, hu, hU⟩ := vt_basic_l I Z (H := H) ho (ZF.finite_empty_l I Z hω he) (fun x hx => (he x hx).elim)
      obtain ⟨D, hd, h⟩ := h U ((hσ U).mpr hu) ((hU F).mpr ⟨hF, hFO, fun x hx => (he x hx).elim⟩)
      exact ⟨D, hd, fun i hi => (h i hi).imp (fun B h => ⟨h.2, ((hU B).mp h.1).2.1⟩)⟩
    · intro V hv hFV
      obtain ⟨G, hG⟩ := KP.exists_singleton K V
      obtain ⟨o, ho⟩ := KP.exists_empty K
      have hg := ZF.finite_insert_l I Z hω (ZF.finite_empty_l I Z hω ho) (fun x =>
        (hG x).trans ⟨Or.inr, fun h => h.elim (fun h => (ho x h).elim) id⟩)
      obtain ⟨U, hu, hU⟩ := vt_basic_l I Z (H := H) hτ.2.1 hg (fun x hx => ((hG x).mp hx).symm ▸ hv)
      obtain ⟨D, hd, h⟩ := h U ((hσ U).mpr hu) ((hU F).mpr ⟨hF, ((hH F).mp hF).1.1,
        fun x hx => ((hG x).mp hx).symm ▸ hFV⟩)
      exact ⟨D, hd, fun i hi => (h i hi).imp (fun B h => ⟨h.2, ((hU B).mp h.1).2.2 V ((hG V).mpr rfl)⟩)⟩
  · rintro ⟨up, down⟩ U hu hFU
    obtain ⟨O, ho, G, hg, hG, hFtest, h⟩ := ((hσ U).mp hu).2 F hFU
    obtain ⟨D, hd, hD⟩ := up O ho hFtest.1
    obtain ⟨E, he, hE⟩ := vt_finite_hits_l I Z hω hp hg (fun V hV => down V (hG V hV) (hFtest.2 V hV))
    obtain ⟨B, hb, hdB, heB⟩ := hp.2.2.2 D E hd he
    refine ⟨B, hb, fun i hi => ?_⟩
    obtain ⟨A, hiA, hAO⟩ := hD i (hdB i hi)
    refine ⟨A, h A (hCH i A hiA) ⟨hAO, fun V hv => ?_⟩, hiA⟩
    obtain ⟨A', hiA', hx⟩ := hE i (heB i hi) V hv
    exact hC.1.2 i A' A hiA' hiA ▸ hx

end YesMetaZFC.SetTheory.Topology
