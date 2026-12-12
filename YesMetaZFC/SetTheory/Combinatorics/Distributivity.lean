import YesMetaZFC.SetTheory.Combinatorics.SplittingFusion
import YesMetaZFC.SetTheory.CollectionChoice

/-! # 模有限包含序的稠密开族与分裂数的共尾度 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Sp_inf_d / sp_inf_m (ω X) in M using I :=
  ⟪X ⊆ ω ∧ ¬ finite_sat_l(ω, X)⟫

set_predicate Sp_dense_d / sp_dense_m (ω D) in M using I :=
  ⟪(∀ X ∈ D, Sp_inf_d(ω, X)) ∧
    (∀ X, Sp_inf_d(ω, X) → ∃ Y ∈ D, Fe_subset_d(ω, Y, X)) ∧
    ∀ X ∈ D, ∀ Y, Sp_inf_d(ω, Y) → Fe_subset_d(ω, Y, X) → Y ∈ D⟫

set_predicate Sp_h_witness_d / sp_h_witness_m (ω G) in M using I :=
  ⟪(∀ D ∈ G, Sp_dense_d(ω, D)) ∧ ¬ ∃ X, Sp_inf_d(ω, X) ∧ (∀ D ∈ G, X ∈ D)⟫

private set_predicate Sp_unsplit_inf_d / sp_unsplit_inf_m (ω F X) in M using I :=
  ⟪Sp_inf_d(ω, X) ∧ ∀ A ∈ F, ¬ Sp_split_d(ω, X, A)⟫

private set_predicate Sp_dense_row_d / sp_dense_row_m (ω C i D) in M using I :=
  ⟪∃ F, Formula.satisfies_orderedPairMem_iff(i, F, C) ∧
    ∀ X, X ∈ D ↔ Sp_unsplit_inf_d(ω, F, X)⟫

/-- 分裂族沿共尾列截成小族。各小族留下的未分裂集形成稠密开集，全部稠密集无公共点。 -/
theorem sp_h_le_cf_s_l (Z : M.Models ZFC) {ω P s κ} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (ss : M.IsCardinal I s) (hs : Sp_s_d I ω P s)
    (cf : M.IsCofinality I κ s) : ∃ G, M.CardinalLessOrEqual I G κ ∧ Sp_h_witness_d I ω G := by
  let h := ZFC.models_zf_l Z
  obtain ⟨F, _, splitting, f, ff⟩ := hs.1
  obtain ⟨L, LL⟩ := cf.hasCofinalSequence
  obtain ⟨R, rr, un⟩ := LL.isLimit.2.2
  obtain ⟨Q, C, CC, small, cover⟩ := cf_cut_family_l I h LL.isSetFunctionFromTo ff (fun x xs => by
    obtain ⟨a, ar, xa⟩ := (un x).mp xs
    obtain ⟨i, ia⟩ := (rr a).mp ar
    exact ⟨i, a, ia, xa⟩)
  let φ : BinarySchema 2 := {code := closedₛ (sp_dense_row_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C
  have sat i D : φ.denote ρ i D ↔ Sp_dense_row_d I ω C i D := readₛ sp_dense_row_sat_l I h.1 ..
  obtain ⟨_, A, af, ar⟩ := ZFC.collect_choice_l I Z φ ρ κ (by
    intro i ik
    obtain ⟨B, _, ib⟩ := CC.2.2 i ik
    let ψ : UnarySchema 2 := {code := closedₛ (sp_unsplit_inf_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
    let η := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push B
    have view X : ψ.denote η X ↔ Sp_unsplit_inf_d I ω B X := readₛ sp_unsplit_inf_sat_l I h.1 ..
    obtain ⟨D, dd⟩ := ZF.separation_exists_d h ψ η P
    exact ⟨D, (sat i D).mpr ⟨B, ib, fun X =>
      (dd X).trans ⟨fun hx => (view X).mp hx.2, fun hx => ⟨(hP X).mpr hx.1.1, (view X).mpr hx⟩⟩⟩⟩)
  obtain ⟨G, gr⟩ := ZF.exists_range_of_setFunction h I af.1 af.2.1
  have ag : M.IsSetFunctionFromTo I A κ G := ⟨af.1, af.2.1, fun i ik =>
    (af.2.2 i ik).imp fun D hD => ⟨(gr D).mpr ⟨i, hD.2⟩, hD.2⟩⟩
  have count := ZF.ordinal_image_bound_l I h cf.isCardinal.1
    (ZF.exists_inclusionInjection h I (source := κ) (target := κ) (fun _ => id)) ag
    (fun D dg => ((gr D).mp dg).imp fun i edge => ⟨af.input_mem_of_pairMember edge, edge⟩)
  have row i D (id : M.PairMember I i D A) := (sat i D).mp (ar i D id)
  refine ⟨G, count, ?_, ?_⟩
  · intro D dg
    obtain ⟨i, id⟩ := (gr D).mp dg
    obtain ⟨B, ib, dd⟩ := row i D id
    obtain ⟨_, a, as, bs⟩ := small i B ib
    refine ⟨fun X xd => ((dd X).mp xd).1, ?_, ?_⟩
    · intro X hx
      obtain ⟨Y, yx, yi, yb⟩ := sp_small_unsplit_on_l I h hw hP ss.1 hs as bs hx.1 hx.2
      obtain ⟨O, emp⟩ := KP.exists_empty (ZF.modelsKP h)
      exact ⟨Y, (dd Y).mpr ⟨⟨fun x hy => hx.1 x (yx x hy), yi⟩, yb⟩,
        O, ZF.finite_empty_l I h hw emp, fun x hy => Or.inl (yx x hy)⟩
    · intro X xd Y yi yx
      exact (dd Y).mpr ⟨yi, fun A ab => sp_unsplit_mono_l I h hw yx (((dd X).mp xd).2 A ab)⟩
  · rintro ⟨X, xi, all⟩
    obtain ⟨B, bf, split⟩ := splitting X xi.1 xi.2
    obtain ⟨i, U, iu, bu⟩ := cover B bf
    obtain ⟨D, dg, id⟩ := ag.2.2 i (CC.input_mem_of_pairMember iu)
    obtain ⟨V, iv, dd⟩ := row i D id
    exact ((dd X).mp (all D dg)).2 B (CC.1.2 i U V iu iv ▸ bu) split

end YesMetaZFC.SetTheory.Combinatorics
