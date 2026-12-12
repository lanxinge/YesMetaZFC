import YesMetaZFC.SetTheory.Topology.SelectorMaximal
import YesMetaZFC.SetTheory.Combinatorics.ADDisjointify
import YesMetaZFC.SetTheory.Combinatorics.IntervalWindow
import YesMetaZFC.SetTheory.Combinatorics.Distributivity

/-! # 在整个块列尾部选取共同正交的选择器 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Bl_tail_cut_d / bl_tail_cut_m (ω C D g i k) in M using I :=
  ⟪¬ k ∈ i ∧ ∃ U b, Formula.satisfies_orderedPairMem_iff(i, U, D) ∧
    Formula.satisfies_orderedPairMem_iff(i, b, g) ∧
    ∀ m ∈ ω, ¬ m ∈ k → ∃ x ∈ U, x ∉ b ∧ Bl_point_d(C, m, x)⟫

private set_predicate Bl_diag_fit_d / bl_diag_fit_m (q m i) in M using I :=
  ⟪∃ k, Formula.satisfies_orderedPairMem_iff(i, k, q) ∧ ¬ m ∈ k⟫

private set_predicate Bl_tail_select_d / bl_tail_select_m (C D g q m x) in M using I :=
  ⟪∃ i U b, Bl_diag_fit_d(q, m, i) ∧
    (∀ j, Bl_diag_fit_d(q, m, j) → ¬ i ∈ j) ∧ Formula.satisfies_orderedPairMem_iff(i, U, D) ∧
    Formula.satisfies_orderedPairMem_iff(i, b, g) ∧ x ∈ U ∧ x ∉ b ∧ Bl_point_d(C, m, x)⟫

private set_predicate Bl_tail_index_d / bl_tail_index_m (t m) in M :=
  ⟪¬ m ∈ t⟫

/-- Rodrigues–Ynone 引理 4.1。若块列最终碰到每个列举成员，则从整段尾部取共同正交选择器。 -/
theorem bl_cofinite_selector_l (Z : M.Models ZFC) {ω P N b a C E f} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω)
    (bc : M.IsCardinal I b) (hb : Ev_b_d I ω N b) (ab : M.mem a b)
    (small : M.CardinalLessOrEqual I E a) (blocks : Bl_seq_d I ω P C)
    (ad : Fe_ad_d I ω E) (ff : M.IsSetInjectionFromTo I f ω E)
    (hit : ∀ i A, M.PairMember I i A f → ∃ t, M.mem t ω ∧
      ∀ m, M.mem m ω → ¬ M.mem m t → Bl_trace_d I C A m) :
    ∃ t J v R, M.mem t ω ∧ (∀ m, M.mem m J ↔ M.mem m ω ∧ ¬ M.mem m t) ∧
      Bl_selector_d I ω C J v ∧ M.IsRangeOf I R v ∧ Sp_inf_d I ω R ∧
      ∀ e, M.mem e E → Fe_orth_d I ω R e := by
  classical
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let wo := hw.isOrdinal K
  have join {p q} (pw : M.mem p ω) (qw : M.mem q ω) :
      ∃ r, M.mem r ω ∧ M.MemberSubset p r ∧ M.MemberSubset q r := by
    rcases wo.compare_eq_l h.1 pw qw with eq | pq | qp
    · exact ⟨q, qw, eq ▸ (fun _ => id), fun _ => id⟩
    · exact ⟨q, qw, (wo.mem qw).transitive p pq, fun _ => id⟩
    · exact ⟨p, pw, fun _ => id, (wo.mem pw).transitive q qp⟩
  obtain ⟨D, df, rows, disjoint⟩ := fe_ad_disjointify_l I h hw hP ad ff
  have late e (ee : M.mem e E) : ∃ n, M.mem n ω ∧ ∀ i U, M.PairMember I i U D → ¬ M.mem i n →
      Fe_orth_d I ω U e := by
    by_cases old : ∃ j, M.PairMember I j e f
    · obtain ⟨j, je⟩ := old
      obtain ⟨n, nj, nw⟩ := hw.1.2 j (ff.1.input_mem_of_pairMember je)
      obtain ⟨O, emp⟩ := KP.exists_empty K
      refine ⟨n, nw, fun i U iu ni => ⟨O, ZF.finite_empty_l I h hw emp, fun x xu xe => ?_⟩⟩
      have ji : M.mem j i := ((wo.compare_eq_l h.1 (ff.1.input_mem_of_pairMember je) (df.input_mem_of_pairMember iu)).resolve_left
        (fun eq => ni (eq ▸ nj.predecessor_mem))).resolve_right (fun ij => ni ((nj i).mpr (Or.inl ij)))
      exact (disjoint j i e U ji je iu x xu xe).elim
    · obtain ⟨z, _, zw⟩ := hw.1.1
      refine ⟨z, zw, fun i U iu _ => ?_⟩
      obtain ⟨A, ae, ia⟩ := ff.1.2.2 i (df.input_mem_of_pairMember iu)
      obtain ⟨F, fin, orth⟩ := ad.2 A ae e ee (fun eq => old ⟨i, eq ▸ ia⟩)
      exact ⟨F, fin, fun x xu => orth x ((rows i A U ia iu).1 x xu)⟩
  obtain ⟨g, gn, cut⟩ := fe_diag_bound_l I h hw hP hN df hb bc.1 ab small
  have gf := (hN g).mp gn
  let φ : BinarySchema 4 := {code := closedₛ (bl_tail_cut_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C |>.push D |>.push g
  have sat i k : φ.denote ρ i k ↔ Bl_tail_cut_d I ω C D g i k := readₛ bl_tail_cut_sat_l I ..
  obtain ⟨q, qf, qr⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := ω) (Y := ω) (fun i iw => by
    obtain ⟨A, _, ia⟩ := ff.1.2.2 i iw
    obtain ⟨U, _, iu⟩ := df.2.2 i iw
    obtain ⟨u, uw, gu⟩ := gf.2.2 i iw
    obtain ⟨V, vf, sub⟩ := (rows i A U ia iu).2
    obtain ⟨F, fv⟩ := KP.exists_unionOfTwo K V u
    have fin := ZF.finite_union_l I h hw vf ⟨u, uw, ZF.exists_inclusionInjection h I (fun _ => id)⟩ fv
    obtain ⟨s, sw, away⟩ := bl_finite_avoid_l I h hw blocks fin
    obtain ⟨t, tw, hits⟩ := hit i A ia
    obtain ⟨r, rw, sr, tr⟩ := join sw tw
    obtain ⟨k, kw, rk, ik⟩ := join rw iw
    have ki : ¬ M.mem k i := fun ki => KP.mem_irrefl_d K k (ik k ki)
    refine ⟨k, kw, (sat i k).mpr ⟨ki, U, u, iu, gu, fun m mw mk => ?_⟩⟩
    obtain ⟨B, mb, x, xb, xa⟩ := hits m mw (fun mt => mk (rk m (tr m mt)))
    have nx : ¬ M.mem x F := fun xf => away m mw (fun ms => mk (rk m (sr m ms))) ⟨B, mb, x, xb, xf⟩
    exact ⟨x, (sub x xa).resolve_right (fun xv => nx ((fv x).mpr (Or.inl xv))),
      fun xu => nx ((fv x).mpr (Or.inr xu)), B, mb, xb⟩)
  have ready {i k} (ik : M.PairMember I i k q) := (sat i k).mp (qr i k ik)
  obtain ⟨z, empty, zw⟩ := hw.1.1
  obtain ⟨t, tw, zt⟩ := qf.2.2 z zw
  let ψ : UnarySchema 1 := {code := closedₛ (bl_tail_index_m (.bound 1) .newest)}
  let η : Env M 1 := ⟨fun _ => t, fun _ => t⟩
  obtain ⟨J, jj⟩ := ZF.separation_exists_d h ψ η ω
  have tail m : M.mem m J ↔ M.mem m ω ∧ ¬ M.mem m t :=
    (jj m).trans (and_congr_right fun _ => by exact readₛ bl_tail_index_sat_l ..)
  let χ : BinarySchema 4 := {code := closedₛ (bl_tail_select_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ξ := (⟨fun _ => C, fun _ => C⟩ : Env M 1).push D |>.push g |>.push q
  have view m x : χ.denote ξ m x ↔ Bl_tail_select_d I C D g q m x := readₛ bl_tail_select_sat_l I ..
  obtain ⟨v, vf, vr⟩ := ZFC.uniformize_formula_l I Z χ ξ (X := J) (Y := ω) (fun m mj => by
    obtain ⟨mw, mt⟩ := (tail m).mp mj
    obtain ⟨p, pm, pw⟩ := hw.1.2 m mw
    let θ : UnarySchema 2 := {code := closedₛ (bl_diag_fit_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
    let ζ := (⟨fun _ => q, fun _ => q⟩ : Env M 1).push m
    have fit i : θ.denote ζ i ↔ Bl_diag_fit_d I q m i := readₛ bl_diag_fit_sat_l I ..
    obtain ⟨S, ss⟩ := ZF.separation_exists_d h θ ζ p
    have elig i : M.mem i S ↔ Bl_diag_fit_d I q m i := by
      refine (ss i).trans ⟨fun h => (fit i).mp h.2, fun ⟨k, ik, mk⟩ => ⟨?_, (fit i).mpr ⟨k, ik, mk⟩⟩⟩
      have iw := qf.input_mem_of_pairMember ik
      have kw := qf.output_mem_of_pairMember ik
      have nok := (ready ik).1
      rcases wo.compare_eq_l h.1 iw mw with eq | im | mi
      · exact eq.symm ▸ pm.predecessor_mem
      · exact (pm i).mpr (Or.inl im)
      · exfalso
        exact ((wo.compare_eq_l h.1 kw mw).elim
          (fun eq => nok (eq.symm ▸ mi))
          (fun rel => rel.elim (fun km => nok ((wo.mem iw).transitive m mi k km)) mk))
    obtain ⟨i, is, max⟩ := ZF.finite_max_l I h hw (wo.mem pw)
      (ZF.finite_subset_l I h ⟨p, pw, ZF.exists_inclusionInjection h I (fun _ => id)⟩ (fun x xs => ((ss x).mp xs).1))
      (fun x xs => ((ss x).mp xs).1) ⟨z, (elig z).mpr ⟨t, zt, mt⟩⟩
    obtain ⟨k, ik, mk⟩ := (elig i).mp is
    obtain ⟨_, U, b, iu, gb, row⟩ := ready ik
    obtain ⟨x, xu, xb, B, mb, xB⟩ := row m mw mk
    refine ⟨x, (blocks.2.1 m B mb).1 x xB, (view m x).mpr ⟨i, U, b, ⟨k, ik, mk⟩, ?_, iu, gb, xu, xb, B, mb, xB⟩⟩
    intro j hj ij
    rcases max j ((elig j).mpr hj) with ji | eq
    · exact KP.mem_irrefl_d K i ((wo.mem (qf.input_mem_of_pairMember ik)).transitive j ji i ij)
    · exact KP.mem_irrefl_d K i (eq ▸ ij))
  have sel : Bl_selector_d I ω C J v := ⟨vf, fun m x mx => by
    obtain ⟨_, _, _, _, _, _, _, _, _, point⟩ := (view m x).mp (vr m x mx)
    exact point⟩
  obtain ⟨R, rr⟩ := ZF.exists_range_of_setFunction h I vf.1 vf.2.1
  have ji : ¬ Finite_d I ω J := by
    intro fin
    obtain ⟨n, nw, sub⟩ := (fe_fin_iff_bound_l I h hw (fun m mj => ((tail m).mp mj).1)).mp fin
    obtain ⟨r, rw, nr, tr⟩ := join nw tw
    have rj := (tail r).mpr ⟨rw, fun rt => KP.mem_irrefl_d K r (tr r rt)⟩
    balance [KP.mem_irrefl_d, nr, sub]
  obtain ⟨rb, rw, _⟩ := bl_selector_bij_l I blocks sel rr
  refine ⟨t, J, v, R, tw, tail, sel, rr, ⟨rw, fun ⟨n, nw, r, ri⟩ =>
    ji ⟨n, nw, ZF.exists_compositionInjection h I rb.1 ri⟩⟩, fun e ee => ?_⟩
  obtain ⟨n, nw, orth⟩ := late e ee
  obtain ⟨n', nw', bound⟩ := cut e ee
  obtain ⟨u, uw, nu, n'u⟩ := join nw nw'
  obtain ⟨k, kw, uk⟩ := qf.2.2 u uw
  obtain ⟨W, wf, earlier⟩ := fe_prefix_range_l I h hw kw vf
  exact ⟨W, wf, fun x xr xe => by
    obtain ⟨m, mx⟩ := (rr x).mp xr
    by_cases mk : M.mem m k
    · exact (earlier x).mpr ⟨m, mk, mx⟩
    · obtain ⟨i, U, b', fits, maximal, iu, ib, xu, xb, _⟩ := (view m x).mp (vr m x mx)
      have ui : ¬ M.mem i u := maximal u ⟨k, uk, mk⟩
      exact (xb (bound i U b' (fun hi => ui (n'u i hi)) iu ib (orth i U iu (fun hi => ui (nu i hi))) x xu xe)).elim⟩

end YesMetaZFC.SetTheory.Topology
