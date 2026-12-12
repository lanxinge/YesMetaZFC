import YesMetaZFC.SetTheory.Combinatorics.Distributivity
import YesMetaZFC.SetTheory.Filter.AlmostChain
import YesMetaZFC.SetTheory.Filter.CountablePseudointersection
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # 伪交数与稠密开集族的相交 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project FilterZF

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Sp_pseudo_d / sp_pseudo_m (ω S X) in M using I :=
  ⟪Sp_inf_d(ω, X) ∧ ∀ A ∈ S, Fe_subset_d(ω, X, A)⟫

set_predicate Sp_p_witness_d / sp_p_witness_m (ω S) in M using I :=
  ⟪(∀ A ∈ S, Sp_inf_d(ω, A)) ∧ Fi_free_centered_d(ω, ω, S) ∧ ¬ ∃ X, Sp_pseudo_d(ω, S, X)⟫

/-- 可数强有限交族先生成自由滤子，再作可数对角。 -/
theorem sp_countable_centered_pseudo_l (h : M.Models ZF) {ω P S} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (sets : ∀ A, M.mem A S → Sp_inf_d I ω A)
    (center : Fi_free_centered_d I ω ω S) (count : M.CardinalLessOrEqual I S ω) :
    ∃ X, Sp_pseudo_d I ω S X := by
  have wi : M.IsInfiniteCardinal I ω ω := ⟨ZF.omega_cardinal_l I h hw, ZF.exists_inclusionInjection h I (fun _ => id)⟩
  obtain ⟨B, base, _⟩ := fi_finite_base_l I h hw wi count
  obtain ⟨p, pf, _, sp, free, _⟩ := fi_centered_filter_l I h hw (fun A ha => (sets A ha).1) center base
  obtain ⟨X, xw, xi, lower⟩ := fi_countable_pseudointersection_l I h hw hP pf (fun A ap af => free A af ap) sp count
  exact ⟨X, ⟨xw, xi⟩, lower⟩

private set_predicate Sp_dense_step_d / sp_dense_step_m (ω e B F X) in M using I :=
  ⟪Sp_inf_d(ω, X) ∧ Fe_subset_d(ω, X, B) ∧
    (∀ j A, Formula.satisfies_orderedPairMem_iff(j, A, F) → Fe_subset_d(ω, X, A)) ∧
    ∃ i D, Formula.satisfies_isDomain_iff(i, F) ∧ Formula.satisfies_orderedPairMem_iff(i, D, e) ∧ X ∈ D⟫

/-- 每个初段及终段都有伪交时，从给定无限集以下递归细化，依次进入所有稠密开集。 -/
theorem sp_dense_meet_on_l (Z : M.Models ZFC) {ω α G B} (hw : M.IsOmega ω)
    (ai : M.IsInfiniteCardinal I ω α) (count : M.CardinalLessOrEqual I G α) (bi : Sp_inf_d I ω B)
    (dense : ∀ D, M.mem D G → Sp_dense_d I ω D)
    (pseudo : ∀ S, M.CardinalLessOrEqual I S α → (∀ A, M.mem A S → Sp_inf_d I ω A) →
      Fi_free_centered_d I ω ω S → ∃ X, Sp_pseudo_d I ω S X) :
    ∃ X, Sp_inf_d I ω X ∧ Fe_subset_d I ω X B ∧ ∀ D, M.mem D G → M.mem X D := by
  classical
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let ao := ai.1.1
  obtain ⟨O, emp⟩ := KP.exists_empty K
  have refl A : Fe_subset_d I ω A A := ⟨O, ZF.finite_empty_l I h hw emp, fun _ h => Or.inl h⟩
  by_cases ne : ∃ D, M.mem D G
  · obtain ⟨D, dg⟩ := ne
    obtain ⟨u, ui⟩ := count
    obtain ⟨e, ef, read⟩ := ZF.injection_retract_l I h ui (fun _ => id) dg
    let φ : BinarySchema 3 := {code := closedₛ (sp_dense_step_m (𝒞 := 𝒞)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
    let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push e |>.push B
    have sat F X : φ.denote ρ F X ↔ Sp_dense_step_d I ω e B F X := readₛ sp_dense_step_sat_l I h.1 ..
    have row {F i j X} (seq : M.IsRecursiveSequence I (φ.denote ρ) F i) (jx : M.PairMember I j X F) :
        ∃ R, M.IsRestrictionOf I R F j ∧ Sp_dense_step_d I ω e B R X :=
      (seq.2 j ((seq.1.2.2 j).mpr ⟨X, jx⟩) X jx).imp fun R g => ⟨g.1, (sat R X).mp g.2⟩
    have lower {F i S} (seq : M.IsRecursiveSequence I (φ.denote ρ) F i) (rr : M.IsRangeOf I S F)
        (sub : M.MemberSubset i α) : ∃ X, Sp_pseudo_d I ω S X ∧ Fe_subset_d I ω X B := by
      have sets A (as : M.mem A S) : Sp_inf_d I ω A ∧ Fe_subset_d I ω A B := by
        obtain ⟨j, ja⟩ := (rr A).mp as
        obtain ⟨_, _, data⟩ := row seq ja
        exact ⟨data.1, data.2.1⟩
      have chain A (as : M.mem A S) C (cs : M.mem C S) :
          Fe_subset_d I ω A C ∨ Fe_subset_d I ω C A := by
        obtain ⟨j, ja⟩ := (rr A).mp as
        obtain ⟨k, kc⟩ := (rr C).mp cs
        rcases seq.1.1.compare_eq_l h.1 ((seq.1.2.2 j).mpr ⟨A, ja⟩) ((seq.1.2.2 k).mpr ⟨C, kc⟩) with eq | jk | kj
        · subst k
          exact Or.inl (seq.1.2.1.2 j A C ja kc ▸ refl A)
        · obtain ⟨R, dr, data⟩ := row seq kc
          exact Or.inr (data.2.2.1 j A ((dr.2 j A).mpr ⟨jk, ja⟩))
        · obtain ⟨R, dr, data⟩ := row seq ja
          exact Or.inl (data.2.2.1 k C ((dr.2 k C).mpr ⟨kj, kc⟩))
      obtain ⟨T, tt⟩ := KP.exists_insert K S B
      have all A (at' : M.mem A T) : Sp_inf_d I ω A :=
        ((tt A).mp at').elim (fun a => (sets A a).1) (fun eq => eq.symm ▸ bi)
      have ordered A (at' : M.mem A T) C (ct : M.mem C T) : Fe_subset_d I ω A C ∨ Fe_subset_d I ω C A := by
        rcases (tt A).mp at' with as | rfl <;> rcases (tt C).mp ct with cs | rfl
        · balance [chain]
        · exact Or.inl (sets A as).2
        · exact Or.inr (sets C cs).2
        · exact Or.inl (refl _)
      obtain ⟨p, pf, _, tp, free, _⟩ := fi_almost_chain_filter_l I h hw all ordered
      have fs : M.IsSetFunctionFromTo I F i S := ⟨seq.1.2.1, seq.1.2.2, fun j ji =>
        ((seq.1.2.2 j).mp ji).imp fun x jx => ⟨(rr x).mpr ⟨j, jx⟩, jx⟩⟩
      have size := ZF.ordinal_image_bound_l I h ao (ZF.exists_inclusionInjection h I sub) fs
        (fun A as => ((rr A).mp as).imp fun j ja => ⟨fs.input_mem_of_pairMember ja, ja⟩)
      obtain ⟨X, xi, low⟩ := pseudo T (ZF.infinite_insert_l I h hw ai size tt) all
        (fun U ⟨V, vs, vf, vu⟩ =>
          free U (fi_filter_finite_meet_l I h hw pf vf (fun x hx => tp x (vs x hx)) vu))
      exact ⟨X, ⟨xi, fun A as => low A ((tt A).mpr (Or.inl as))⟩, low B ((tt B).mpr (Or.inr rfl))⟩
    obtain ⟨F, seq⟩ := ZFC.transfinite_dependent_choice_l I Z hw ao φ ρ (by
      intro i R ia hist
      obtain ⟨S, ss⟩ := ZF.exists_range_of_setFunction h I hist.1.2.1 hist.1.2.2
      obtain ⟨X, ⟨xi, low⟩, xb⟩ := lower hist ss (ao.transitive i ia)
      obtain ⟨D, dg, id⟩ := ef.2.2 i ia
      obtain ⟨Y, yd, yx⟩ := (dense D dg).2.1 X xi
      exact ⟨Y, (sat R Y).mpr ⟨(dense D dg).1 Y yd, fe_subset_trans_l I h hw yx xb, fun j A ja =>
        fe_subset_trans_l I h hw yx (low A ((ss A).mpr ⟨j, ja⟩)), i, D, hist.1.2.2, id, yd⟩⟩)
    obtain ⟨S, sr⟩ := ZF.exists_range_of_setFunction h I seq.1.2.1 seq.1.2.2
    obtain ⟨X, ⟨xi, low⟩, xb⟩ := lower seq sr (fun _ => id)
    refine ⟨X, xi, xb, fun D dg => ?_⟩
    obtain ⟨i, ia, di⟩ := ui.1.2.2 D dg
    obtain ⟨Y, iy⟩ := (seq.1.2.2 i).mp ia
    obtain ⟨R, rr, _, _, _, j, D', jd, jb, yb⟩ := row seq iy
    have eq := jd.eq h.1 (rr.isDomainOf seq.1.2.2 (ao.transitive i ia))
    have bd := ef.1.2 i D' D (eq ▸ jb) (read D i di)
    exact (dense D dg).2.2 Y (bd ▸ yb) X xi (low Y ((sr Y).mpr ⟨i, iy⟩))
  · exact ⟨B, bi, refl B, fun D dg => (ne ⟨D, dg⟩).elim⟩

/-- 伪交性给出稠密开集族的公共点。 -/
theorem sp_dense_meet_l (Z : M.Models ZFC) {ω α G} (hw : M.IsOmega ω)
    (ai : M.IsInfiniteCardinal I ω α) (count : M.CardinalLessOrEqual I G α)
    (dense : ∀ D, M.mem D G → Sp_dense_d I ω D)
    (pseudo : ∀ S, M.CardinalLessOrEqual I S α → (∀ A, M.mem A S → Sp_inf_d I ω A) →
      Fi_free_centered_d I ω ω S → ∃ X, Sp_pseudo_d I ω S X) :
    ∃ X, Sp_inf_d I ω X ∧ ∀ D, M.mem D G → M.mem X D := by
  have wi : Sp_inf_d I ω ω := ⟨fun _ => id, fun ⟨n, nw, i, ii⟩ => ZF.omega_not_le_finite_l I
    (ZFC.models_zf_l Z) hw n nw ⟨i, ii⟩⟩
  exact (sp_dense_meet_on_l I Z hw ai count wi dense pseudo).imp fun _ h => ⟨h.1, h.2.2⟩

/-- 当分裂数的共尾度为 ω₁，`p` 与 `h` 的见证大小都恰为 ω₁。 -/
theorem sp_p_h_omega1_l (Z : M.Models ZFC) {ω P s κ} (hw : M.IsOmega ω) (hP : M.IsPowerSetOf P ω)
    (sc : M.IsCardinalSuccessor I κ ω) (ss : M.IsCardinal I s) (hs : Sp_s_d I ω P s)
    (cf : M.IsCofinality I κ s) :
    (∃ S, M.IsCardinalOf I κ S ∧ Sp_p_witness_d I ω S) ∧
    (∃ G, M.IsCardinalOf I κ G ∧ Sp_h_witness_d I ω G) ∧
    ∀ a F, M.mem a κ → M.CardinalLessOrEqual I F a →
      ¬ Sp_p_witness_d I ω F ∧ ¬ Sp_h_witness_d I ω F := by
  let h := ZFC.models_zf_l Z
  have wi : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I h hw, ZF.exists_inclusionInjection h I (fun _ => id)⟩
  have ki : M.IsInfiniteCardinal I ω κ := ⟨sc.1, ZF.exists_inclusionInjection h I (sc.1.1.transitive ω sc.2.1)⟩
  obtain ⟨G, sizeG, dense, empty⟩ := sp_h_le_cf_s_l I Z hw hP ss hs cf
  have small a F (ak : M.mem a κ) (fa : M.CardinalLessOrEqual I F a) :
      ¬ Sp_p_witness_d I ω F ∧ ¬ Sp_h_witness_d I ω F := by
    obtain ⟨u, uu⟩ := fa
    obtain ⟨v, vv⟩ := ZF.cardinal_succ_bound_l I h sc ak
    have fw := ZF.exists_compositionInjection h I uu vv
    exact ⟨fun ⟨sets, center, no⟩ => no (sp_countable_centered_pseudo_l I h hw hP sets center fw),
      fun ⟨dense, no⟩ => no (sp_dense_meet_l I Z hw wi fw dense (fun S count sets center =>
        sp_countable_centered_pseudo_l I h hw hP sets center count))⟩
  have p : ∃ S, M.CardinalLessOrEqual I S κ ∧ Sp_p_witness_d I ω S := by
    apply Classical.byContradiction
    intro no
    exact empty (sp_dense_meet_l I Z hw ki sizeG dense (fun S count sets center =>
      Classical.byContradiction (fun never => no ⟨S, count, sets, center, never⟩)))
  have exact_size {F} (fk : M.CardinalLessOrEqual I F κ)
      (large : ∀ a, M.mem a κ → ¬ M.CardinalLessOrEqual I F a) : M.IsCardinalOf I κ F := by
    obtain ⟨a, f, ac, fb⟩ := ZF.bounded_cardinal_l I h sc.1.1 fk
    obtain ⟨g, gg⟩ := fk
    rcases ac.eq_or_mem_of_cardinalLessOrEqual h I sc.1 (ZF.exists_compositionInjection h I fb.1 gg) with eq | ak
    · exact ⟨sc.1, f, eq ▸ fb⟩
    · obtain ⟨u, uu⟩ := ZF.exists_inverseBijection h I fb
      exact (large a ak ⟨u, uu.1⟩).elim
  obtain ⟨S, sizeS, witness⟩ := p
  exact ⟨⟨S, exact_size sizeS (fun a ak sa => (small a S ak sa).1 witness), witness⟩,
    ⟨G, exact_size sizeG (fun a ak ga => (small a G ak ga).2 ⟨dense, empty⟩), dense, empty⟩, small⟩

end YesMetaZFC.SetTheory.Combinatorics
