import YesMetaZFC.SetTheory.Topology.NovakBranchLimit

/-! # 给每个富相容种子分配本层的不同节点 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Nv_rich_d / nv_rich_m (ω P A X) in M using I :=
  ⟪Sp_inf_d(ω, X) ∧ ∃ f, Formula.satisfies_isInjectionFromTo_iff(f, P, A) ∧
    ∀ b B, Formula.satisfies_orderedPairMem_iff(b, B, f) → ¬ Fe_orth_d(ω, X, B)⟫

private set_predicate Nv_match_step_d / nv_match_step_m (ω A e H B) in M using I :=
  ⟪B ∈ A ∧ (∀ k, ¬ Formula.satisfies_orderedPairMem_iff(k, B, H)) ∧
    ∃ i X, Formula.satisfies_isDomain_iff(i, H) ∧ Formula.satisfies_orderedPairMem_iff(i, X, e) ∧
      ¬ Fe_orth_d(ω, X, B)⟫

set_predicate Nv_match_d / nv_match_m (ω P A f) in M using I :=
  ⟪∃ E, (∀ X, X ∈ E ↔ Nv_rich_d(ω, P, A, X)) ∧ Formula.satisfies_isInjectionFromTo_iff(f, E, A) ∧
    ∀ X B, Formula.satisfies_orderedPairMem_iff(X, B, f) → ¬ Fe_orth_d(ω, X, B)⟫

/-- 每个真初段耗用少于连续统个节点，故逐项可选尚未分配的相容成员。 -/
theorem nv_match_l (Z : M.Models ZFC) {ω P c A} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (pc : M.IsCardinalOf I c P) : ∃ f, Nv_match_d I ω P A f := by
  classical
  let h := ZFC.models_zf_l Z
  let φ : UnarySchema 3 := {code := closedₛ (nv_rich_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push P |>.push A
  have sat X : φ.denote ρ X ↔ Nv_rich_d I ω P A X := readₛ nv_rich_sat_l I h.1 ..
  obtain ⟨E, er⟩ := ZF.separation_exists_d h φ ρ P
  have rich X : M.mem X E ↔ Nv_rich_d I ω P A X :=
    (er X).trans ⟨fun he => (sat X).mp he.2, fun he => ⟨(hP X).mpr he.1.1, (sat X).mpr he⟩⟩
  obtain ⟨a, ac, e, eb⟩ := ZFC.cardinal_rep_l I Z E
  obtain ⟨u, ub⟩ := pc.2
  obtain ⟨v, vb⟩ := ZF.exists_inverseBijection h I ub
  obtain ⟨w, wb⟩ := ZF.exists_inclusionInjection h I (fun X xe => (er X).mp xe |>.1)
  obtain ⟨s, sc⟩ := ZF.exists_compositionInjection h I wb vb.1
  have small i (ia : M.mem i a) : M.mem i c := by
    rcases ac.eq_or_mem_of_cardinalLessOrEqual h I pc.1
      (ZF.exists_compositionInjection h I eb.1 sc) with eq | lt
    · exact eq ▸ ia
    · balance [pc.1.1.transitive]
  let ψ : BinarySchema 3 := {code := closedₛ (nv_match_step_m (𝒞 := 𝒞)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let η := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push A |>.push e
  have read H B : ψ.denote η H B ↔ Nv_match_step_d I ω A e H B := readₛ nv_match_step_sat_l I h.1 ..
  have row {F i j B} (seq : M.IsRecursiveSequence I (ψ.denote η) F i) (jb : M.PairMember I j B F) :
      ∃ R, M.IsRestrictionOf I R F j ∧ Nv_match_step_d I ω A e R B := by
    obtain ⟨R, rr, step⟩ := seq.2 j ((seq.1.2.2 j).mpr ⟨B, jb⟩) B jb
    exact ⟨R, rr, (read R B).mp step⟩
  obtain ⟨F, seq⟩ := ZFC.transfinite_dependent_choice_l I Z hw ac.1 ψ η (by
    intro i H ia hist
    obtain ⟨X, xe, ix⟩ := eb.1.1.2.2 i ia
    obtain ⟨_, f, ff, hit⟩ := (rich X).mp xe
    obtain ⟨R, rr⟩ := ZF.exists_range_of_setFunction h I hist.1.2.1 hist.1.2.2
    have hf : M.IsSetFunctionFromTo I H i R := ⟨hist.1.2.1, hist.1.2.2, fun k ki =>
      ((hist.1.2.2 k).mp ki).imp fun B kb => ⟨(rr B).mpr ⟨k, kb⟩, kb⟩⟩
    obtain ⟨r, ri⟩ := ZFC.surjection_bound_l I Z hf
      (fun B br => ((rr B).mp br).imp fun k kb => ⟨hf.input_mem_of_pairMember kb, kb⟩)
    have fresh : ∃ B, M.mem B A ∧ ¬ M.mem B R ∧ ¬ Fe_orth_d I ω X B := by
      apply Classical.byContradiction
      intro no
      have sub b B (bB : M.PairMember I b B f) : M.mem B R :=
        Classical.byContradiction fun br => no ⟨B, ff.1.output_mem_of_pairMember bB, br, hit b B bB⟩
      have fR : M.IsSetInjectionFromTo I f P R := ⟨⟨ff.1.1, ff.1.2.1, fun b bp =>
        (ff.1.2.2 b bp).imp fun B hb => ⟨sub b B hb.2, hb.2⟩⟩, ff.2⟩
      obtain ⟨s, si⟩ := ZF.exists_compositionInjection h I fR ri
      have bad := ZF.exists_compositionInjection h I ub.1 si
      balance [ZF.cardinal_not_le_member_l I, pc.1, small]
    obtain ⟨B, ba, fresh, xb⟩ := fresh
    exact ⟨B, (read H B).mpr ⟨ba, fun k kb => fresh ((rr B).mpr ⟨k, kb⟩), i, X, hist.1.2.2, ix, xb⟩⟩)
  have fn : M.IsSetFunctionFromTo I F a A :=
    ⟨seq.1.2.1, seq.1.2.2, fun i ia => ((seq.1.2.2 i).mp ia).imp fun B ib =>
      ⟨(row seq ib).elim fun _ g => g.2.1, ib⟩⟩
  have distinct {i j B} (ij : M.mem i j) (ib : M.PairMember I i B F) (jb : M.PairMember I j B F) : False := by
    obtain ⟨R, rr, data⟩ := row seq jb
    exact data.2.1 i ((rr.2 i B).mpr ⟨ij, ib⟩)
  obtain ⟨t, tt, inverse⟩ := ZF.exists_inverseBijectionWithPairs h I eb
  obtain ⟨f, ff, fr⟩ := ZF.exists_compositionFunction h I tt.1.1 fn
  refine ⟨f, E, rich, ⟨ff, ?_⟩, ?_⟩
  · intro X Y B xb yb
    obtain ⟨_, i, xi, ib⟩ := (fr X B).mp xb
    obtain ⟨_, j, yj, jb⟩ := (fr Y B).mp yb
    rcases ac.1.compare_eq_l h.1 (fn.input_mem_of_pairMember ib) (fn.input_mem_of_pairMember jb) with eq | ij | ji
    · subst j
      exact tt.1.2 X Y i xi yj
    · exact (distinct ij ib jb).elim
    · exact (distinct ji jb ib).elim
  · intro X B xb
    obtain ⟨_, i, xi, ib⟩ := (fr X B).mp xb
    obtain ⟨R, rr, _, _, j, Y, jd, jy, yb⟩ := row seq ib
    have eq := jd.eq h.1 (rr.isDomainOf seq.1.2.2 (ac.1.transitive i (fn.input_mem_of_pairMember ib)))
    have eq' := eb.1.1.1.2 i Y X (eq ▸ jy) ((inverse X i).mp xi)
    exact eq' ▸ yb

end YesMetaZFC.SetTheory.Topology
