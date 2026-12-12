import YesMetaZFC.SetTheory.Ideal.Syntax
import YesMetaZFC.SetTheory.Card.Finite

/-! # 集合理想的有限支撑扩张

对载体上的理想加入一族集合的相对迹。若这些迹两两模原理想不交，
每个新理想成员都有规范的有限支撑，即与它交于原理想正集的旧成员。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Id_trace_small_d / id_trace_small_m (J X A) in M :=
  ⟪∃ B ∈ J, ∀ x ∈ X, x ∈ A → x ∈ B⟫

set_predicate Id_cover_d / id_cover_m (J F X) in M :=
  ⟪∃ B ∈ J, ∀ x ∈ X, x ∈ B ∨ (∃ A ∈ F, x ∈ A)⟫

set_predicate Id_fin_extend_d / id_fin_extend_m (ω D J E X) in M using I :=
  ⟪X ⊆ D ∧ ∃ F, finite_sat_l(ω, F) ∧ F ⊆ E ∧ Id_cover_d(J, F, X)⟫

private set_predicate Trace_union_d / trace_union_m (J X F) in M :=
  ⟪(∀ A ∈ F, Id_trace_small_d(J, X, A)) →
    ∃ B ∈ J, ∀ x ∈ X, (∃ A ∈ F, x ∈ A) → x ∈ B⟫

/-- 逐项模理想小的有限并仍然模理想小。 -/
theorem id_trace_fin_l (Z : M.Models ZF) {ω D J X F} (hω : M.IsOmega ω)
    (hJ : Id_base_d D J) (hF : Finite_d I ω F)
    (h : ∀ A, M.mem A F → Id_trace_small_d J X A) :
    ∃ B, M.mem B J ∧ ∀ x, M.mem x X → (∃ A, M.mem A F ∧ M.mem x A) → M.mem x B := by
  let φ : UnarySchema 2 := {code := closedₛ trace_union_m (.bound 2) (.bound 1) .newest}
  let ρ := (⟨fun _ => J, fun _ => J⟩ : Env M 1).push X
  have read G : φ.denote ρ G ↔ Trace_union_d J X G := readₛ trace_union_sat_l _ _ _ _
  apply (read F).mp (ZF.finite_ind_l I Z hω φ ρ ?_ ?_ F hF) h
  · intro O hO
    obtain ⟨B, _, hB⟩ := hJ.2.1
    exact (read O).mpr (fun _ => ⟨B, hB, fun _ _ ⟨A, hA, _⟩ => (hO A hA).elim⟩)
  · intro G A H _ ih hH
    apply (read H).mpr
    intro h
    obtain ⟨B, hB, hb⟩ := (read G).mp ih (fun a ha => h a ((hH a).mpr (Or.inl ha)))
    obtain ⟨C, hC, hc⟩ := h A ((hH A).mpr (Or.inr rfl))
    obtain ⟨U, hU, hu⟩ := hJ.2.2.2 B C hB hC
    refine ⟨U, hU, fun x hx ⟨a, ha, hxa⟩ => (hu x).mpr ?_⟩
    rcases (hH a).mp ha with ha | rfl
    · exact Or.inl (hb x hx ⟨a, ha, hxa⟩)
    · exact Or.inr (hc x hx hxa)

/-- 有限扩张的成员由相对幂集分离；容许整个载体落入扩张。 -/
theorem id_fin_extend_exists_l (Z : M.Models ZF) {ω D J E} (hω : M.IsOmega ω)
    (hJ : Id_base_d D J) : ∃ L, Id_base_d D L ∧
    ∀ X, M.mem X L ↔ Id_fin_extend_d I ω D J E X := by
  let K := ZF.modelsKP Z
  obtain ⟨P, hP⟩ := ZF.exists_powerSet Z D
  let φ : UnarySchema 4 := {code := closedₛ
    (id_fin_extend_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push D).push J).push E
  obtain ⟨L, hL⟩ := ZF.separation_exists_d Z φ ρ P
  have read X : M.mem X L ↔ Id_fin_extend_d I ω D J E X := by
    have r : φ.denote ρ X ↔ Id_fin_extend_d I ω D J E X :=
      readₛ id_fin_extend_sat_l I Z.1 _ _ _ _ _ _
    exact (hL X).trans ⟨fun h => r.mp h.2, fun h => ⟨(hP X).mpr h.1, r.mpr h⟩⟩
  refine ⟨L, ⟨fun X hX => ((read X).mp hX).1, ?_, ?_, ?_⟩, read⟩
  · obtain ⟨O, ho, hO⟩ := hJ.2.1
    refine ⟨O, ho, (read O).mpr ⟨hJ.1 O hO, O, ZF.finite_empty_l I Z hω ho,
      fun x hx => (ho x hx).elim, O, hO, fun _ hx => Or.inl hx⟩⟩
  · intro X Y hX hY
    obtain ⟨hXD, F, hF, hFE, B, hB, hb⟩ := (read X).mp hX
    exact (read Y).mpr ⟨fun x hx => hXD x (hY x hx), F, hF, hFE, B, hB, fun x hx => hb x (hY x hx)⟩
  · intro X Y hX hY
    obtain ⟨hXD, F, hF, hFE, B, hB, hb⟩ := (read X).mp hX
    obtain ⟨hYD, G, hG, hGE, C, hC, hc⟩ := (read Y).mp hY
    obtain ⟨U, hU⟩ := KP.exists_unionOfTwo K X Y
    obtain ⟨H, hH⟩ := KP.exists_unionOfTwo K F G
    obtain ⟨V, hV, hv⟩ := hJ.2.2.2 B C hB hC
    refine ⟨U, (read U).mpr ⟨fun x hx => ((hU x).mp hx).elim (hXD x) (hYD x),
      H, ZF.finite_union_l I Z hω hF hG hH, fun a ha => ((hH a).mp ha).elim (hFE a) (hGE a),
      V, hV, fun x hx => ?_⟩, hU⟩
    rcases (hU x).mp hx with hx | hx
    · exact (hb x hx).elim (fun h => Or.inl ((hv x).mpr (Or.inl h)))
        (fun ⟨a, ha, h⟩ => Or.inr ⟨a, (hH a).mpr (Or.inl ha), h⟩)
    · exact (hc x hx).elim (fun h => Or.inl ((hv x).mpr (Or.inr h)))
        (fun ⟨a, ha, h⟩ => Or.inr ⟨a, (hH a).mpr (Or.inr ha), h⟩)

/-- 支撑包含于任一有限覆盖证书，并且本身仍覆盖掉全部正迹。 -/
theorem id_fin_support_l (Z : M.Models ZF) {ω D J E X F} (hω : M.IsOmega ω)
    (hJ : Id_base_d D J) (hX : M.MemberSubset X D) (hF : Finite_d I ω F)
    (hFE : M.MemberSubset F E) (hc : Id_cover_d J F X)
    (had : ∀ A B, M.mem A E → M.mem B E → A ≠ B →
      ∃ R, M.mem R J ∧ ∀ x, M.mem x D → M.mem x A → M.mem x B → M.mem x R) :
    ∃ S, (∀ A, M.mem A S ↔ M.mem A E ∧ ¬ Id_trace_small_d J X A) ∧
      M.MemberSubset S F ∧ Finite_d I ω S ∧ Id_cover_d J S X := by
  classical
  let K := ZF.modelsKP Z
  let φ : UnarySchema 2 := {code := closedₛ .neg (id_trace_small_m (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => J, fun _ => J⟩ : Env M 1).push X
  obtain ⟨S, hS'⟩ := ZF.separation_exists_d Z φ ρ E
  have hS A : M.mem A S ↔ M.mem A E ∧ ¬ Id_trace_small_d J X A := by
    refine (hS' A).trans (and_congr_right fun _ => ?_)
    simp only [φ, schema_eval, Formula.satisfies_neg_iff, id_trace_small_sat_l]
    rfl
  obtain ⟨B, hB, hb⟩ := hc
  have hsF : M.MemberSubset S F := by
    intro A hA
    obtain ⟨ha, hp⟩ := (hS A).mp hA
    apply Classical.byContradiction
    intro hn
    obtain ⟨Y, hY⟩ := KP.intersection_exists_d K X A
    obtain ⟨C, hC, hc⟩ := id_trace_fin_l I Z hω hJ hF (X := Y) (by
      intro a hf
      obtain ⟨R, hR, hr⟩ := had A a ha (hFE a hf) (fun he => hn (he.symm ▸ hf))
      exact ⟨R, hR, fun x hx hx' => hr x (hX x ((hY x).mp hx).1) ((hY x).mp hx).2 hx'⟩)
    obtain ⟨U, hU, hu⟩ := hJ.2.2.2 B C hB hC
    exact hp ⟨U, hU, fun x hx hxa => (hu x).mpr ((hb x hx).imp_right
      (hc x ((hY x).mpr ⟨hx, hxa⟩)))⟩
  obtain ⟨V, hV⟩ := KP.exists_union K S
  obtain ⟨Y, hY⟩ := KP.difference_exists_d K V X
  obtain ⟨C, hC, hc⟩ := id_trace_fin_l I Z hω hJ hF (X := Y) (by
    intro A ha
    by_cases h : Id_trace_small_d J X A
    · obtain ⟨R, hR, hr⟩ := h
      exact ⟨R, hR, fun x hx => hr x ((hY x).mp hx).1⟩
    · have hs := (hS A).mpr ⟨hFE A ha, h⟩
      exact ⟨B, hB, fun x hx hxa => (((hY x).mp hx).2 ((hV x).mpr ⟨A, hs, hxa⟩)).elim⟩)
  obtain ⟨U, hU, hu⟩ := hJ.2.2.2 B C hB hC
  refine ⟨S, hS, hsF, ZF.finite_subset_l I Z hF hsF, U, hU, fun x hx => ?_⟩
  by_cases hv : M.mem x V
  · exact Or.inr ((hV x).mp hv)
  · exact Or.inl ((hu x).mpr ((hb x hx).imp_right (hc x ((hY x).mpr ⟨hx, hv⟩))))

end YesMetaZFC.SetTheory.Ideal
