import YesMetaZFC.SetTheory.Combinatorics.PseudointersectionNumber
import YesMetaZFC.SetTheory.Combinatorics.ADMaximal

/-! # Balcar–Pelant–Simon 的逐层细化矩阵 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics FilterZF

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Nv_antichain_d / nv_antichain_m (ω A) in M using I :=
  ⟪Fe_ad_d(ω, A) ∧ ∀ X, Sp_inf_d(ω, X) → ∃ B ∈ A, ¬ Fe_orth_d(ω, X, B)⟫

set_predicate Nv_refines_d / nv_refines_m (ω A B) in M using I :=
  ⟪∀ X ∈ A, ∃ Y ∈ B, Fe_subset_d(ω, X, Y)⟫

structure Nv_refining_matrix_d (ω κ T : M.Domain) : Prop where
  sequence : M.IsSequenceOfLength I T κ
  level : ∀ i A, M.PairMember I i A T → Nv_antichain_d I ω A
  refines : ∀ i j A B, M.mem i j → M.PairMember I i A T → M.PairMember I j B T → Nv_refines_d I ω B A
  shatters : ∀ X, Sp_inf_d I ω X → ∃ i A B C, M.PairMember I i A T ∧
    M.mem B A ∧ M.mem C A ∧ B ≠ C ∧ ¬ Fe_orth_d I ω X B ∧ ¬ Fe_orth_d I ω X C

private set_predicate Nv_below_d / nv_below_m (ω A X) in M using I :=
  ⟪Sp_inf_d(ω, X) ∧ ∃ B ∈ A, Fe_subset_d(ω, X, B)⟫

private set_predicate Nv_old_dense_d / nv_old_dense_m (ω F j D) in M using I :=
  ⟪∃ A, Formula.satisfies_orderedPairMem_iff(j, A, F) ∧ ∀ X, X ∈ D ↔ Nv_below_d(ω, A, X)⟫

private set_predicate Nv_matrix_step_d / nv_matrix_step_m (ω e F A) in M using I :=
  ⟪Nv_antichain_d(ω, A) ∧ (∀ j B, Formula.satisfies_orderedPairMem_iff(j, B, F) → Nv_refines_d(ω, A, B)) ∧
    ∃ i D, Formula.satisfies_isDomain_iff(i, F) ∧ Formula.satisfies_orderedPairMem_iff(i, D, e) ∧ A ⊆ D⟫

private theorem nv_below_dense_l (h : M.Models ZF) {ω A D} (hw : M.IsOmega ω)
    (ad : Nv_antichain_d I ω A) (read : ∀ X, M.mem X D ↔ Nv_below_d I ω A X) :
    Sp_dense_d I ω D := by
  let K := ZF.modelsKP h
  obtain ⟨O, emp⟩ := KP.exists_empty K
  have mono {X Y} (xy : M.MemberSubset X Y) : Fe_subset_d I ω X Y :=
    ⟨O, ZF.finite_empty_l I h hw emp, fun x hx => Or.inl (xy x hx)⟩
  refine ⟨fun X xd => ((read X).mp xd).1, ?_, ?_⟩
  · intro X xi
    obtain ⟨B, ba, hit⟩ := ad.2 X xi
    obtain ⟨Y, yy⟩ := KP.intersection_exists_d K X B
    have yx : M.MemberSubset Y X := fun x hx => ((yy x).mp hx).1
    have yb : M.MemberSubset Y B := fun x hx => ((yy x).mp hx).2
    exact ⟨Y, (read Y).mpr ⟨⟨fun x hx => xi.1 x (yx x hx), fun yf => hit ((fe_orth_iff_inter_l I h yy).mpr yf)⟩,
      B, ba, mono yb⟩, mono yx⟩
  · intro X xd Y yi yx
    obtain ⟨_, B, ba, xb⟩ := (read X).mp xd
    exact (read Y).mpr ⟨yi, B, ba, fe_subset_trans_l I h hw yx xb⟩

/-- 逐层取稠密开族的共同细化。每个真初段可数，故给定无限集以下仍有共同细化。 -/
theorem nv_refining_matrix_l (Z : M.Models ZFC) {ω κ P G}
    (hw : M.IsOmega ω) (sc : M.IsCardinalSuccessor I κ ω) (hP : M.IsPowerSetOf P ω)
    (gc : M.IsCardinalOf I κ G) (hd : Sp_h_witness_d I ω G) :
    ∃ T, Nv_refining_matrix_d I ω κ T := by
  classical
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let wo := hw.isOrdinal K
  let ko := sc.1.1
  have wi : M.IsInfiniteCardinal I ω ω := ⟨ZF.omega_cardinal_l I h hw, ZF.exists_inclusionInjection h I (fun _ => id)⟩
  obtain ⟨e, eb⟩ := gc.2
  obtain ⟨Q, pq⟩ := ZF.exists_powerSet h P
  let φ : BinarySchema 2 := {code := closedₛ (nv_matrix_step_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push e
  have sat F A : φ.denote ρ F A ↔ Nv_matrix_step_d I ω e F A := readₛ nv_matrix_step_sat_l I h.1 ..
  have row {F i j A} (seq : M.IsRecursiveSequence I (φ.denote ρ) F i) (ja : M.PairMember I j A F) :
      ∃ R, M.IsRestrictionOf I R F j ∧ Nv_matrix_step_d I ω e R A :=
    (seq.2 j ((seq.1.2.2 j).mpr ⟨A, ja⟩) A ja).imp fun R rr => ⟨rr.1, (sat R A).mp rr.2⟩
  obtain ⟨T, seq⟩ := ZFC.transfinite_dependent_choice_l I Z hw ko φ ρ (by
    intro i F ik hist
    let ψ : BinarySchema 2 := {code := closedₛ (nv_old_dense_m (𝒞 := 𝒞)
      (.bound 3) (.bound 2) (.bound 1) .newest)}
    let η := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push F
    have view j D : ψ.denote η j D ↔ Nv_old_dense_d I ω F j D := readₛ nv_old_dense_sat_l I h.1 ..
    obtain ⟨J, jf, jr⟩ := ZF.exists_setFunctionFromTo_of_denote h I ψ η (source := i) (target := Q)
      (fun j ji => by
        obtain ⟨A, ja⟩ := (hist.1.2.2 j).mp ji
        let ψ : UnarySchema 2 := {code := closedₛ (nv_below_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
        let η := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push A
        have sat X : ψ.denote η X ↔ Nv_below_d I ω A X := readₛ nv_below_sat_l I h.1 ..
        obtain ⟨D, dd⟩ := ZF.separation_exists_d h ψ η P
        exact ⟨D, (view j D).mpr ⟨A, ja, fun X => (dd X).trans ⟨fun h => (sat X).mp h.2,
          fun h => ⟨(hP X).mpr h.1.1, (sat X).mpr h⟩⟩⟩⟩)
      (fun j _ D E d e => by
        obtain ⟨A, ja, a⟩ := (view j D).mp d
        obtain ⟨B, jb, b⟩ := (view j E).mp e
        have eq := hist.1.2.1.2 j A B ja jb
        subst B
        exact h.1.eq_of_same_members D E (fun X => (a X).trans (b X).symm))
      (fun j D _ hd' => (pq D).mpr (fun X xd => by
        obtain ⟨A, _, read⟩ := (view j D).mp hd'
        exact (hP X).mpr ((read X).mp xd).1.1))
    have read' j D (jd : M.PairMember I j D J) := (view j D).mp ((jr j D).mp jd).2
    obtain ⟨U, ur⟩ := ZF.exists_range_of_setFunction h I jf.1 jf.2.1
    have ju : M.IsSetFunctionFromTo I J i U := ⟨jf.1, jf.2.1, fun j ji =>
      (jf.2.2 j ji).imp fun D jd => ⟨(ur D).mpr ⟨j, jd.2⟩, jd.2⟩⟩
    have size := ZF.ordinal_image_bound_l I h wo (ZF.cardinal_succ_bound_l I h sc ik) ju
      (fun D du => ((ur D).mp du).imp fun j jd => ⟨jf.input_mem_of_pairMember jd, jd⟩)
    obtain ⟨D₀, dg, id⟩ := eb.1.1.2.2 i ik
    obtain ⟨V, vv⟩ := KP.exists_insert K U D₀
    have dense D (dv : M.mem D V) : Sp_dense_d I ω D := by
      rcases (vv D).mp dv with du | rfl
      · obtain ⟨j, jd⟩ := (ur D).mp du
        obtain ⟨A, ja, read⟩ := read' j D jd
        obtain ⟨_, _, data⟩ := row hist ja
        balance [nv_below_dense_l, data.1]
      · exact hd.1 _ dg
    obtain ⟨X, xx⟩ := fi_meet_l h P V
    have sets Y (yx : M.mem Y X) : Sp_inf_d I ω Y :=
      (hd.1 D₀ dg).1 Y (((xx Y).mp yx).2 D₀ ((vv D₀).mpr (Or.inr rfl)))
    obtain ⟨A, ax, ad, hit⟩ := fe_ad_max_in_l I Z sets
    have maximal : Nv_antichain_d I ω A := by
      refine ⟨ad, fun W wi' => ?_⟩
      obtain ⟨Y, yi, yw, all⟩ := sp_dense_meet_on_l I Z hw wi (ZF.infinite_insert_l I h hw wi size vv)
        wi' dense (fun S count sets center => sp_countable_centered_pseudo_l I h hw hP sets center count)
      obtain ⟨B, ba, no⟩ := hit Y ((xx Y).mpr ⟨(hP Y).mpr yi.1, all⟩)
      exact ⟨B, ba, fun wb => no (fe_orth_almost_left_l I h hw yw wb)⟩
    refine ⟨A, (sat F A).mpr ⟨maximal, ?_, i, D₀, hist.1.2.2, id, ?_⟩⟩
    · intro j B jb Y ya
      obtain ⟨D, du, jd⟩ := ju.2.2 j ((hist.1.2.2 j).mpr ⟨B, jb⟩)
      obtain ⟨B', jb', view⟩ := read' j D jd
      have eq := hist.1.2.1.2 j B B' jb jb'
      exact eq.symm ▸ ((view Y).mp (((xx Y).mp (ax Y ya)).2 D ((vv D).mpr (Or.inl du)))).2
    · exact fun Y ya => ((xx Y).mp (ax Y ya)).2 D₀ ((vv D₀).mpr (Or.inr rfl)))
  refine ⟨T, seq.1, fun i A ia => (row seq ia).elim (fun _ h => h.2.1), ?_, ?_⟩
  · intro i j A B ij ia jb
    obtain ⟨R, rr, step⟩ := row seq jb
    exact step.2.1 i A ((rr.2 i A).mpr ⟨ij, ia⟩)
  · intro X xi
    apply Classical.byContradiction
    intro no
    apply hd.2
    refine ⟨X, xi, fun D dg => ?_⟩
    obtain ⟨i, ik, id⟩ := eb.2 D dg
    obtain ⟨A, ia⟩ := (seq.1.2.2 i).mp ik
    obtain ⟨R, rr, a, _, j, D', jd, jd', sub⟩ := row seq ia
    have eq := jd.eq h.1 (rr.isDomainOf seq.1.2.2 (ko.transitive i ik))
    have eq' := eb.1.1.1.2 i D' D (eq ▸ jd') id
    obtain ⟨B, ba, xb⟩ := a.2 X xi
    obtain ⟨Y, yy⟩ := KP.difference_exists_d K B X
    have xy : Fe_subset_d I ω X B := (fe_subset_iff_diff_l I h yy).mpr (Classical.byContradiction fun yi => by
      have yx : M.MemberSubset Y X := fun x hx => ((yy x).mp hx).1
      obtain ⟨C, ca, yc⟩ := a.2 Y ⟨fun x hx => xi.1 x (yx x hx), yi⟩
      have ne : B ≠ C := fun eq => yc (by
        obtain ⟨O, emp⟩ := KP.exists_empty K
        exact ⟨O, ZF.finite_empty_l I h hw emp, fun x hx xb => (((yy x).mp hx).2 (eq.symm ▸ xb)).elim⟩)
      obtain ⟨O, emp⟩ := KP.exists_empty K
      have xc : ¬ Fe_orth_d I ω X C := fun orth =>
        yc (fe_orth_almost_left_l I h hw ⟨O, ZF.finite_empty_l I h hw emp, fun x hx => Or.inl (yx x hx)⟩ orth)
      exact no ⟨i, A, B, C, ia, ba, ca, ne, xb, xc⟩)
    exact (hd.1 D dg).2.2 B (eq' ▸ sub B ba) X xi xy

end YesMetaZFC.SetTheory.Topology
