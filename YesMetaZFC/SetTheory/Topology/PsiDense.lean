import YesMetaZFC.SetTheory.Topology.PsiAccumulation

/-! # Ψ 超空间的有限自然数点 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Descriptive Combinatorics
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Tp_finite_hit_d / tp_finite_hit_m (ω Y G) in M using I :=
  ⟪(∀ U ∈ G, ∃ x ∈ Y, x ∈ U) → ∃ F, finite_sat_l(ω, F) ∧ F ⊆ Y ∧ ∀ U ∈ G, ∃ x ∈ F, x ∈ U⟫

private set_predicate Tp_single_d / tp_single_m (a U) in M :=
  ⟪∀ x, x ∈ U ↔ Formula.satisfies_extensionalEq_iff_eq(x, a)⟫

/-- 有限多个可命中的集合可由一个内部有限点集同时命中。 -/
theorem tp_finite_hit_l (Z : M.Models ZF) {ω Y G} (hω : M.IsOmega ω) (hf : Finite_d I ω G)
    (h : ∀ U, M.mem U G → ∃ x, M.mem x Y ∧ M.mem x U) :
    ∃ F, Finite_d I ω F ∧ M.MemberSubset F Y ∧ ∀ U, M.mem U G → ∃ x, M.mem x F ∧ M.mem x U := by
  let K := ZF.modelsKP Z
  let φ : UnarySchema 2 := {code := closedₛ (tp_finite_hit_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push Y
  have r G : φ.denote ρ G ↔ Tp_finite_hit_d I ω Y G := readₛ tp_finite_hit_sat_l I Z.1 _ _ _ _
  apply (r G).mp (ZF.finite_ind_l I Z hω φ ρ ?_ ?_ G hf) h
  · intro O ho
    exact (r O).mpr (fun _ => ⟨O, ZF.finite_empty_l I Z hω ho, fun x hx => (ho x hx).elim,
      fun U hu => (ho U hu).elim⟩)
  · intro G U D _ ih hD
    apply (r D).mpr
    intro h
    obtain ⟨F, hf, hFY, hF⟩ := (r G).mp ih (fun V hv => h V ((hD V).mpr (Or.inl hv)))
    obtain ⟨x, hxY, hxU⟩ := h U ((hD U).mpr (Or.inr rfl))
    obtain ⟨E, hE⟩ := KP.exists_insert K F x
    refine ⟨E, ZF.finite_insert_l I Z hω hf hE, fun y hy => ((hE y).mp hy).elim (hFY y) (fun e => e.symm ▸ hxY),
      fun V hv => ?_⟩
    rcases (hD V).mp hv with hv | rfl
    · obtain ⟨y, hy, hyv⟩ := hF V hv
      exact ⟨y, (hE y).mpr (Or.inl hy), hyv⟩
    · exact ⟨x, (hE x).mpr (Or.inr rfl), hxU⟩

/-- Ψ 的 Vietoris 基本邻域中总有一个非空有限自然数集。 -/
theorem psi_vt_dense_l (Z : M.Models ZF) {ω A X τ H σ U} (hω : M.IsOmega ω)
    (hA : Fe_ad_d I ω A) (hΨ : Psi_space_d I ω A X τ) (hτ : Top_d X τ)
    (hH : Vt_space_d X τ H) (hσ : ∀ U, M.mem U σ ↔ Vt_open_d I ω H τ U)
    (hU : M.mem U σ) (hne : ∃ F, M.mem F U) :
    ∃ F, M.mem F U ∧ M.MemberSubset F ω ∧ Finite_d I ω F ∧ ∃ x, M.mem x F := by
  let K := ZF.modelsKP Z
  obtain ⟨L, hL⟩ := hne
  obtain ⟨uH, op⟩ := (hσ U).mp hU
  obtain ⟨O, ho, G, hg, hG, htest, test⟩ := op L hL
  obtain ⟨x, hx, _⟩ := ((hH L).mp (uH L hL)).2
  obtain ⟨Y, hY⟩ := KP.intersection_exists_d K ω O
  obtain ⟨D, hD⟩ := KP.exists_insert K G O
  obtain ⟨F, hf, hFY, hF⟩ := tp_finite_hit_l I Z hω (ZF.finite_insert_l I Z hω hg hD) (Y := Y) (by
    intro V hv
    rcases (hD V).mp hv with h | rfl
    · obtain ⟨T, hT, ht⟩ := hτ.2.2.2.1 O V ho (hG V h)
      obtain ⟨y, hy, hyv⟩ := htest.2 V h
      obtain ⟨z, hz, hzt⟩ := psi_dense_nat_l I Z hA hΨ ht ⟨y, (hT y).mpr ⟨htest.1 y hy, hyv⟩⟩
      exact ⟨z, (hY z).mpr ⟨hz, ((hT z).mp hzt).1⟩, ((hT z).mp hzt).2⟩
    · obtain ⟨y, hy, hyo⟩ := psi_dense_nat_l I Z hA hΨ ho ⟨x, htest.1 x hx⟩
      exact ⟨y, (hY y).mpr ⟨hy, hyo⟩, hyo⟩)
  have hn : M.MemberSubset F ω := fun x hx => ((hY x).mp (hFY x hx)).1
  obtain ⟨y, hy, _⟩ := hF O ((hD O).mpr (Or.inr rfl))
  have Hf := (hH F).mpr ⟨psi_closed_finite_l I Z hA hΨ hn hf, y, hy, hy⟩
  exact ⟨F, test F Hf ⟨fun x hx => ((hY x).mp (hFY x hx)).2, fun V hv => hF V ((hD V).mpr (Or.inl hv))⟩,
    hn, hf, y, hy⟩

/-- 每个非空有限自然数集都是 Ψ 超空间的孤立点。 -/
theorem psi_vt_isolated_l (Z : M.Models ZF) {ω A X τ H σ F} (hω : M.IsOmega ω) (hA : Fe_ad_d I ω A)
    (hΨ : Psi_space_d I ω A X τ) (hH : Vt_space_d X τ H) (hσ : ∀ U, M.mem U σ ↔ Vt_open_d I ω H τ U)
    (hF : M.MemberSubset F ω) (hf : Finite_d I ω F) (hne : ∃ x, M.mem x F) :
    ∃ U, M.mem U σ ∧ ∀ x, M.mem x U ↔ x = F := by
  let K := ZF.modelsKP Z
  have openF : M.mem F τ := (hΨ.2 F).mpr ⟨fun x hx => (hΨ.1 x).mpr (Or.inl (hF x hx)),
    fun a ha h => (psi_ad_not_nat_l I Z hA ha (hF a h)).elim⟩
  let φ : BinarySchema 0 := {code := closedₛ tp_single_m (.bound 1) .newest}
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  have r a U : φ.denote ρ a U ↔ Tp_single_d a U := readₛ tp_single_sat_l Z.1 _ _ _
  have hnat a (ha : M.mem a F) : ∃ U, M.mem U τ ∧ Tp_single_d a U :=
    psi_isolated_l I K hΨ (fun h => psi_ad_not_nat_l I Z hA h (hF a ha)) (hF a ha)
  have total a (ha : M.mem a F) : ∃ U, φ.denote ρ a U :=
    (hnat a ha).imp (fun U h => (r a U).mpr h.2)
  have unique a (_ : M.mem a F) U V (h : φ.denote ρ a U) (g : φ.denote ρ a V) : U = V :=
    Z.1.eq_of_same_members U V (fun x => (((r a U).mp h) x).trans (((r a V).mp g) x).symm)
  obtain ⟨G, hG⟩ := ZF.exists_functionalImageOn Z φ ρ F total unique
  have hg := ZF.finite_defined_image_l I Z hω hf φ ρ total unique hG
  have hgτ : M.MemberSubset G τ := fun U hu => by
    obtain ⟨a, ha, he⟩ := (hG U).mp hu
    obtain ⟨V, hv, h⟩ := hnat a ha
    exact (unique a ha V U ((r a V).mpr h) he) ▸ hv
  obtain ⟨U, hu, hu'⟩ := vt_basic_l I Z (H := H) openF hg hgτ
  refine ⟨U, (hσ U).mpr hu, fun D => (hu' D).trans ⟨fun ⟨_, hDF, hDG⟩ => ?_, ?_⟩⟩
  · apply Z.1.eq_of_same_members D F
    intro x
    refine ⟨hDF x, fun hx => ?_⟩
    obtain ⟨V, hV⟩ := total x hx
    obtain ⟨y, hy, hyV⟩ := hDG V ((hG V).mpr ⟨x, hx, hV⟩)
    exact (((r x V).mp hV) y).mp hyV ▸ hy
  · rintro rfl
    exact ⟨(hH D).mpr ⟨psi_closed_finite_l I Z hA hΨ hF hf, hne.imp (fun _ h => ⟨h, h⟩)⟩,
      fun _ h => h, fun V hv => by
        obtain ⟨a, ha, h⟩ := (hG V).mp hv
        exact ⟨a, ha, (((r a V).mp h) a).mpr rfl⟩⟩

end YesMetaZFC.SetTheory.Topology
