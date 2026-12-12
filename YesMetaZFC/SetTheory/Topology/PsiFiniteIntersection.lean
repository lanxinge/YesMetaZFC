import YesMetaZFC.SetTheory.Topology.PsiAccumulation

/-! # Ψ 聚点的强有限交性质 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Tp_sfip_d / tp_sfip_m (ω F) in M using I :=
  ⟪∀ G, finite_sat_l(ω, G) → G ⊆ F → ∀ k ∈ ω, ∃ i ∈ ω, k ∈ i ∧ ∀ T ∈ G, i ∈ T⟫

set_predicate Psi_lower_trace_d / psi_lower_trace_m (ω C a T) in M using I :=
  ⟪∀ i, i ∈ T ↔ i ∈ ω ∧ Bl_trace_d(C, a, i)⟫

set_predicate Psi_upper_trace_d / psi_upper_trace_m (ω C Y T) in M using I :=
  ⟪∀ i, i ∈ T ↔ i ∈ ω ∧ Bl_inside_d(C, Y, i)⟫

set_predicate Psi_constraint_d / psi_constraint_m (ω C L T) in M using I :=
  ⟪(∃ a ∈ L, Psi_lower_trace_d(ω, C, a, T)) ∨
    (∃ Y, Y ⊆ ω ∧ (∀ a ∈ L, Fe_subset_d(ω, a, Y)) ∧ Psi_upper_trace_d(ω, C, Y, T))⟫

theorem psi_constraints_l (Z : M.Models ZF) (ω C L : M.Domain) :
    ∃ F, ∀ T, M.mem T F ↔ Psi_constraint_d I ω C L T := by
  obtain ⟨P, hP⟩ := ZF.exists_powerSet Z ω
  let φ : UnarySchema 3 := {code := closedₛ (psi_constraint_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C).push L
  obtain ⟨F, hF⟩ := ZF.separation_exists_d Z φ ρ P
  have r T : φ.denote ρ T ↔ Psi_constraint_d I ω C L T := readₛ psi_constraint_sat_l I Z.1 _ _ _ _ _
  refine ⟨F, fun T => (hF T).trans ⟨fun h => (r T).mp h.2, fun h => ⟨(hP T).mpr ?_, (r T).mpr h⟩⟩⟩
  intro i hi
  rcases h with ⟨a, _, h⟩ | ⟨Y, _, _, h⟩
  · exact ((h i).mp hi).1
  · exact ((h i).mp hi).1

private set_predicate Psi_combine_d / psi_combine_m (ω C L G) in M using I :=
  ⟪(∀ T ∈ G, Psi_constraint_d(ω, C, L, T)) → ∃ S Y,
    finite_sat_l(ω, S) ∧ S ⊆ L ∧ Y ⊆ ω ∧ (∀ a ∈ L, Fe_subset_d(ω, a, Y)) ∧
    ∀ i ∈ ω, ∀ B, Formula.satisfies_orderedPairMem_iff(i, B, C) → B ⊆ Y →
      (∀ a ∈ S, ∃ x ∈ B, x ∈ a) → ∀ T ∈ G, i ∈ T⟫

private theorem psi_combine_l (Z : M.Models ZF) {ω C L G} (hω : M.IsOmega ω)
    (hL : ∀ a, M.mem a L → M.MemberSubset a ω) (hg : Finite_d I ω G) : Psi_combine_d I ω C L G := by
  let K := ZF.modelsKP Z
  let φ : UnarySchema 3 := {code := closedₛ (psi_combine_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C).push L
  have r G : φ.denote ρ G ↔ Psi_combine_d I ω C L G := readₛ psi_combine_sat_l I Z.1 _ _ _ _ _
  apply (r G).mp (ZF.finite_ind_l I Z hω φ ρ ?_ ?_ G hg)
  · intro O ho
    have hf := ZF.finite_empty_l I Z hω ho
    exact (r O).mpr (fun _ => ⟨O, ω, hf, fun x hx => (ho x hx).elim, fun _ h => h,
      fun a ha => ⟨O, hf, fun x hx => Or.inl (hL a ha x hx)⟩, fun _ _ _ _ _ _ T h => (ho T h).elim⟩)
  · intro G T D _ ih hD
    apply (r D).mpr
    intro h
    obtain ⟨S, Y, hs, hSL, hy, hold, verify⟩ := (r G).mp ih (fun V hv => h V ((hD V).mpr (Or.inl hv)))
    rcases h T ((hD T).mpr (Or.inr rfl)) with ⟨a, ha, ht⟩ | ⟨X, hx, hX, ht⟩
    · obtain ⟨E, hE⟩ := KP.exists_insert K S a
      refine ⟨E, Y, ZF.finite_insert_l I Z hω hs hE, fun x hx => ((hE x).mp hx).elim (hSL x) (fun e => e.symm ▸ ha),
        hy, hold, fun i hi B hiB hb hit U hu => ?_⟩
      rcases (hD U).mp hu with hu | rfl
      · exact verify i hi B hiB hb (fun b hb => hit b ((hE b).mpr (Or.inl hb))) U hu
      · exact (ht i).mpr ⟨hi, B, hiB, hit a ((hE a).mpr (Or.inr rfl))⟩
    · obtain ⟨W, hW⟩ := KP.intersection_exists_d K Y X
      refine ⟨S, W, hs, hSL, fun x hx => hy x ((hW x).mp hx).1, ?_, fun i hi B hiB hb hit U hu => ?_⟩
      · intro a ha
        obtain ⟨V, hv, h⟩ := hold a ha
        obtain ⟨V', hv', h'⟩ := hX a ha
        obtain ⟨D, hD⟩ := KP.exists_unionOfTwo K V V'
        refine ⟨D, ZF.finite_union_l I Z hω hv hv' hD, fun x hx => ?_⟩
        rcases h x hx with h | h <;> rcases h' x hx with h' | h'
        · exact Or.inl ((hW x).mpr ⟨h, h'⟩)
        · exact Or.inr ((hD x).mpr (Or.inr h'))
        · exact Or.inr ((hD x).mpr (Or.inl h))
        · exact Or.inr ((hD x).mpr (Or.inl h))
      · rcases (hD U).mp hu with hu | rfl
        · exact verify i hi B hiB (fun x hx => ((hW x).mp (hb x hx)).1) hit U hu
        · exact (ht i).mpr ⟨hi, B, hiB, fun x hx => ((hW x).mp (hb x hx)).2⟩

/-- 原文的迹集合族具强有限交性质，等价于合并上方条件后的判据。 -/
theorem psi_constraints_iff_l (Z : M.Models ZF) {ω C P L F} (hω : M.IsOmega ω)
    (hC : M.IsSetFunctionFromTo I C ω P) (hL : ∀ a, M.mem a L → M.MemberSubset a ω)
    (hF : ∀ T, M.mem T F ↔ Psi_constraint_d I ω C L T) :
    Tp_sfip_d I ω F ↔ Psi_trace_acc_d I ω C L := by
  constructor
  · intro h G hg hG Y hy hY k hk
    let φ : BinarySchema 2 := {code := closedₛ (psi_lower_trace_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
    let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C
    have r a T : φ.denote ρ a T ↔ Psi_lower_trace_d I ω C a T := readₛ psi_lower_trace_sat_l I _ _ _ _ _
    have total a (_ : M.mem a G) : ∃ T, φ.denote ρ a T :=
      (bl_trace_exists_l I Z ω C a).imp (fun T h => (r a T).mpr h)
    have unique a (_ : M.mem a G) T U (h : φ.denote ρ a T) (g : φ.denote ρ a U) : T = U :=
      Z.1.eq_of_same_members T U (fun i => (((r a T).mp h) i).trans (((r a U).mp g) i).symm)
    obtain ⟨E, hE⟩ := ZF.exists_functionalImageOn Z φ ρ G total unique
    obtain ⟨U, hU⟩ := bl_inside_exists_l I Z ω C Y
    obtain ⟨D, hD⟩ := KP.exists_insert (ZF.modelsKP Z) E U
    obtain ⟨i, hi, hki, hit⟩ := h D
      (ZF.finite_insert_l I Z hω (ZF.finite_defined_image_l I Z hω hg φ ρ total unique hE) hD) (by
       intro T hT
       rcases (hD T).mp hT with hT | rfl
       · obtain ⟨a, ha, h⟩ := (hE T).mp hT
         exact (hF T).mpr (Or.inl ⟨a, hG a ha, (r a T).mp h⟩)
       · exact (hF T).mpr (Or.inr ⟨Y, hy, hY, hU⟩)) k hk
    obtain ⟨B, hiB, hB⟩ := ((hU i).mp (hit U ((hD U).mpr (Or.inr rfl)))).2
    refine ⟨i, hi, hki, B, hiB, hB, fun a ha => ?_⟩
    obtain ⟨T, ht⟩ := total a ha
    have hiT := hit T ((hD T).mpr (Or.inl ((hE T).mpr ⟨a, ha, ht⟩)))
    obtain ⟨B', hiB', h⟩ := ((((r a T).mp ht) i).mp hiT).2
    exact hC.1.2 i B' B hiB' hiB ▸ h
  · intro h G hg hG k hk
    obtain ⟨S, Y, hs, hSL, hY, hL', verify⟩ := psi_combine_l I Z hω hL hg (fun T ht => (hF T).mp (hG T ht))
    obtain ⟨i, hi, hki, B, hiB, hBY, hit⟩ := h S hs hSL Y hY hL' k hk
    exact ⟨i, hi, hki, verify i hi B hiB hBY hit⟩

/-- 论文引理 2.1，使用实际的迹约束集合族。 -/
theorem psi_sfip_acc_iff_l (Z : M.Models ZF) {ω A X τ H σ P C L F} (hω : M.IsOmega ω)
    (hA : Fe_ad_d I ω A) (hΨ : Psi_space_d I ω A X τ) (hH : Vt_space_d X τ H)
    (hσ : ∀ U, M.mem U σ ↔ Vt_open_d I ω H τ U) (hC : Bl_seq_d I ω P C)
    (hL : M.MemberSubset L A) (hne : ∃ a, M.mem a L)
    (hF : ∀ T, M.mem T F ↔ Psi_constraint_d I ω C L T) :
    Tp_acc_d I ω σ C L ↔ Tp_sfip_d I ω F :=
  (psi_trace_acc_iff_l I Z hω hA hΨ hH hσ hC hL hne).trans
    (psi_constraints_iff_l I Z hω hC.1 (fun a ha => (hA.1 a (hL a ha)).1) hF).symm

end YesMetaZFC.SetTheory.Topology
