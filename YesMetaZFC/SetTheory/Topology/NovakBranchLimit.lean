import YesMetaZFC.SetTheory.Topology.NovakBinary
import YesMetaZFC.SetTheory.Card.Arithmetic.PowerSet

/-! # 可数二叉矩阵在同一后继层产生连续统多个相容节点 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics Descriptive FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Nv_row_index_d / nv_row_index_m (H n i) in M using I :=
  ⟪∃ p f, Formula.satisfies_orderedPairMem_iff(n, p, H) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p, i, f)⟫

private set_predicate Nv_branch_at_d / nv_branch_at_m (H b n i B) in M using I :=
  ⟪∃ p f s, Formula.satisfies_orderedPairMem_iff(n, p, H) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p, i, f) ∧ Formula.satisfies_isRestriction_iff(s, b, n) ∧
    Formula.satisfies_orderedPairMem_iff(s, B, f)⟫

private set_predicate Nv_branch_trace_d / nv_branch_trace_m (H X b n U) in M using I :=
  ⟪∃ i B, Nv_branch_at_d(H, b, n, i, B) ∧ ∀ x, x ∈ U ↔ x ∈ X ∧ x ∈ B⟫

private set_predicate Nv_branch_end_d / nv_branch_end_m (ω H X b C) in M using I :=
  ⟪¬ Fe_orth_d(ω, X, C) ∧ ∀ n i B, Nv_branch_at_d(H, b, n, i, B) → Fe_subset_d(ω, C, B)⟫

/-- 每个无限种子在某层与连续统多个互异成员相容。 -/
theorem nv_level_rich_l (Z : M.Models ZFC) {ω κ P T X} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I κ) (wk : M.mem ω κ) (hP : M.IsPowerSetOf P ω)
    (mat : Nv_refining_matrix_d I ω κ T) (xi : Sp_inf_d I ω X) :
    ∃ j L g, M.PairMember I j L T ∧ M.IsSetInjectionFromTo I g P L ∧
      ∀ b C, M.PairMember I b C g → ¬ Fe_orth_d I ω X C := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let wo := hw.isOrdinal K
  obtain ⟨z, empty, zw⟩ := hw.1.1
  obtain ⟨o, oz, ow⟩ := hw.1.2 z zw
  have zo : z ≠ o := fun eq => empty z (eq.symm ▸ oz.predecessor_mem)
  obtain ⟨D, dd⟩ := KP.exists_pair K z o
  obtain ⟨H, tree⟩ := nv_binary_l I Z hw reg wk mat xi zo dd
    (ZF.exists_inclusionInjection h I (fun x xd => ((dd x).mp xd).elim (fun eq => eq.symm ▸ zw) (fun eq => eq.symm ▸ ow)))
  obtain ⟨G, gg⟩ := ZF.exists_functionSpace h I ω D
  let φ : BinarySchema 1 := {code := closedₛ (nv_row_index_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => H, fun _ => H⟩
  have sat n i : φ.denote ρ n i ↔ Nv_row_index_d I H n i := readₛ nv_row_index_sat_l I ..
  have index {n i} (ni : Nv_row_index_d I H n i) : M.mem i κ := by
    obtain ⟨p, f, np, pp⟩ := ni
    obtain ⟨i', _, A, _, pp', ia, _⟩ := tree.row n p np
    exact (I.injective pp pp').1.symm ▸ (mat.sequence.2.2 i').mpr ⟨A, ia⟩
  obtain ⟨e, ef, ee⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := ω) (target := κ)
    (fun n nw => by
      obtain ⟨p, np⟩ := (tree.sequence.2.2 n).mp nw
      obtain ⟨i, f, _, _, pp, _⟩ := tree.row n p np
      exact ⟨i, (sat n i).mpr ⟨p, f, np, pp⟩⟩)
    (fun n _ i j ni nj => by
      obtain ⟨p, f, np, pp⟩ := (sat n i).mp ni
      obtain ⟨q, g, nq, qq⟩ := (sat n j).mp nj
      have eq := tree.sequence.2.1.2 n p q np nq
      subst q
      exact (I.injective pp qq).1)
    (fun n i _ ni => index ((sat n i).mp ni))
  obtain ⟨j, jk, ej⟩ := ZF.ord_range_bound_l I h reg wk (ZF.exists_inclusionInjection h I (fun _ => id)) ef
  obtain ⟨L, jl⟩ := (mat.sequence.2.2 j).mp jk
  have above {n p i f} (np : M.PairMember I n p H) (code : I.Codes p i f) : M.mem i j :=
    ej.output_mem_of_pairMember ((ee n i).mpr ⟨(tree.sequence.2.2 n).mpr ⟨p, np⟩,
      (sat n i).mpr ⟨p, f, np, code⟩⟩)
  have branch {b n} (bg : M.mem b G) (nw : M.mem n ω) : ∃ i B, Nv_branch_at_d I H b n i B := by
    obtain ⟨p, np⟩ := (tree.sequence.2.2 n).mp nw
    obtain ⟨i, f, A, S, pp, ia, ss, ff, hit⟩ := tree.row n p np
    obtain ⟨s, sf, sb, _⟩ := ds_prefix_l I h hw ((gg b).mp bg) nw
    obtain ⟨B, _, sB⟩ := ff.1.2.2 s ((ss s).mpr sf)
    exact ⟨i, B, p, f, s, np, pp, sb, sB⟩
  have hit {b n i B} (at' : Nv_branch_at_d I H b n i B) :
      ∃ A, M.PairMember I i A T ∧ M.mem B A ∧ ¬ Fe_orth_d I ω X B ∧ M.mem i j := by
    obtain ⟨p, f, s, np, pp, _, sb⟩ := at'
    obtain ⟨a, g, A, S, pp', aa, ss, gf, xb⟩ := tree.row n p np
    obtain ⟨rfl, rfl⟩ := I.injective pp pp'
    exact ⟨A, aa, gf.1.output_mem_of_pairMember sb, xb s B sb, above np pp⟩
  have unique {b n i k B C} (ba : Nv_branch_at_d I H b n i B) (ca : Nv_branch_at_d I H b n k C) : B = C := by
    obtain ⟨p, f, s, np, pp, sb, sf⟩ := ba
    obtain ⟨q, g, t, nq, qq, tb, tg⟩ := ca
    have eq := tree.sequence.2.1.2 n p q np nq
    subst q
    obtain ⟨_, rfl⟩ := I.injective pp qq
    have eq := sb.eq h.1 tb
    subst t
    obtain ⟨a, g, _, _, code, _, _, gf, _⟩ := tree.row n p np
    have eq := (I.injective pp code).2
    subst g
    exact gf.1.1.2 s B C sf tg
  have descent {b n m i k B C} (nm : M.mem n m)
      (ba : Nv_branch_at_d I H b n i B) (ca : Nv_branch_at_d I H b m k C) : Fe_subset_d I ω C B := by
    obtain ⟨p, f, s, np, pp, sb, sf⟩ := ba
    obtain ⟨q, g, t, mq, qq, tb, tg⟩ := ca
    obtain ⟨_, _, _, _, pp', qq', _, lower⟩ := tree.refines n m p q nm np mq
    obtain ⟨_, rfl⟩ := I.injective pp' pp
    obtain ⟨_, rfl⟩ := I.injective qq' qq
    exact lower s B t C sf tg (tb.trans sb ((wo.mem ((tree.sequence.2.2 m).mpr ⟨q, mq⟩)).transitive n nm))
  have endpoint b (bg : M.mem b G) : ∃ C, M.mem C L ∧ Nv_branch_end_d I ω H X b C := by
    let ψ : BinarySchema 3 := {code := closedₛ (nv_branch_trace_m (𝒞 := 𝒞)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
    let η := (⟨fun _ => H, fun _ => H⟩ : Env M 1).push X |>.push b
    have tsat n U : ψ.denote η n U ↔ Nv_branch_trace_d I H X b n U := readₛ nv_branch_trace_sat_l I ..
    obtain ⟨f, ff, fr⟩ := ZF.exists_setFunctionFromTo_of_denote h I ψ η (source := ω) (target := P)
      (fun n nw => by
        obtain ⟨i, B, nb⟩ := branch bg nw
        obtain ⟨U, uu⟩ := KP.intersection_exists_d K X B
        exact ⟨U, (tsat n U).mpr ⟨i, B, nb, uu⟩⟩)
      (fun n _ U V nu nv => by
        obtain ⟨_, B, nb, uu⟩ := (tsat n U).mp nu
        obtain ⟨_, C, nc, vv⟩ := (tsat n V).mp nv
        have eq := unique nb nc
        subst C
        exact h.1.eq_of_same_members U V (fun x => (uu x).trans (vv x).symm))
      (fun n U _ nu => by
        obtain ⟨_, _, _, u⟩ := (tsat n U).mp nu
        exact (hP U).mpr (fun x xu => xi.1 x ((u x).mp xu).1))
    have read n U (nu : M.PairMember I n U f) := (tsat n U).mp ((fr n U).mp nu).2
    obtain ⟨S, sr⟩ := ZF.exists_range_of_setFunction h I ff.1 ff.2.1
    have size := ZF.ordinal_image_bound_l I h wo (ZF.exists_inclusionInjection h I (fun _ => id))
      (⟨ff.1, ff.2.1, fun n nw => (ff.2.2 n nw).imp fun U nu => ⟨(sr U).mpr ⟨n, nu.2⟩, nu.2⟩⟩ :
        M.IsSetFunctionFromTo I f ω S) (fun U us => ((sr U).mp us).imp fun n nu => ⟨ff.input_mem_of_pairMember nu, nu⟩)
    have sets U (us : M.mem U S) : Sp_inf_d I ω U := by
      obtain ⟨n, nu⟩ := (sr U).mp us
      obtain ⟨i, B, nb, uu⟩ := read n U nu
      obtain ⟨_, _, _, xb, _⟩ := hit nb
      exact ⟨fun x xu => xi.1 x ((uu x).mp xu).1, fun fin => xb ((fe_orth_iff_inter_l I h uu).mpr fin)⟩
    have chain U (us : M.mem U S) V (vs : M.mem V S) : Fe_subset_d I ω U V ∨ Fe_subset_d I ω V U := by
      obtain ⟨n, nu⟩ := (sr U).mp us
      obtain ⟨m, mv⟩ := (sr V).mp vs
      have restrict {n m U V} (nm : M.mem n m) (nu : M.PairMember I n U f) (mv : M.PairMember I m V f) :
          Fe_subset_d I ω V U := by
        obtain ⟨i, B, nb, uu⟩ := read n U nu
        obtain ⟨k, C, mc, vv⟩ := read m V mv
        obtain ⟨F, fin, sub⟩ := descent nm nb mc
        exact ⟨F, fin, fun x xv => (sub x ((vv x).mp xv).2).imp_left (fun xb => (uu x).mpr ⟨((vv x).mp xv).1, xb⟩)⟩
      rcases wo.compare_eq_l h.1 (ff.input_mem_of_pairMember nu) (ff.input_mem_of_pairMember mv) with eq | nm | mn
      · subst m
        obtain ⟨O, emp⟩ := KP.exists_empty K
        exact Or.inl ⟨O, ZF.finite_empty_l I h hw emp, fun x xu => Or.inl (ff.1.2 n U V nu mv ▸ xu)⟩
      · exact Or.inr (restrict nm nu mv)
      · exact Or.inl (restrict mn mv nu)
    obtain ⟨p, pf, _, sp, free, _⟩ := fi_almost_chain_filter_l I h hw sets chain
    obtain ⟨Y, yw, yi, low⟩ := fi_countable_pseudointersection_l I h hw hP pf free sp size
    obtain ⟨C, cl, yc⟩ := (mat.level j L jl).2 Y ⟨yw, yi⟩
    have contain n U V (nu : M.PairMember I n U f) (sub : M.MemberSubset U V) : Fe_subset_d I ω Y V := by
      obtain ⟨F, fin, uf⟩ := low U ((sr U).mpr ⟨n, nu⟩)
      exact ⟨F, fin, fun x xy => (uf x xy).imp_left (sub x)⟩
    obtain ⟨U, _, zu⟩ := ff.2.2 z zw
    obtain ⟨_, _, _, uu⟩ := read z U zu
    refine ⟨C, cl, fun xc => yc (fe_orth_almost_left_l I h hw (contain z U X zu (fun x xu => ((uu x).mp xu).1)) xc), ?_⟩
    intro n i B nb
    obtain ⟨A, ia, ba, _, ij⟩ := hit nb
    obtain ⟨V, _, nv⟩ := ff.2.2 n (by obtain ⟨q, _, _, nq, _⟩ := nb; exact (tree.sequence.2.2 n).mpr ⟨q, nq⟩)
    obtain ⟨_, B', nb', vv⟩ := read n V nv
    have eq := unique nb nb'
    subst B'
    obtain ⟨E, ea, ce⟩ := mat.refines i j A L ij ia jl C cl
    have cb : ¬ Fe_orth_d I ω C B := fun cb =>
      yc (fe_orth_almost_left_l I h hw (contain n V B nv (fun x xv => ((vv x).mp xv).2)) (fe_orth_symm_l I cb))
    exact nv_hit_unique_l I h hw (mat.level i A ia).1 ea ba ce cb ▸ ce
  let ψ : BinarySchema 3 := {code := closedₛ (nv_branch_end_m (𝒞 := 𝒞)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let η := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push H |>.push X
  have ends b C : ψ.denote η b C ↔ Nv_branch_end_d I ω H X b C := readₛ nv_branch_end_sat_l I h.1 ..
  obtain ⟨g, gf, gr⟩ := ZFC.uniformize_formula_l I Z ψ η (X := G) (Y := L) (fun b bg =>
    (endpoint b bg).imp fun C hc => ⟨hc.1, (ends b C).mpr hc.2⟩)
  have inj : M.IsSetInjectionFromTo I g G L := ⟨gf, by
    intro b c C bc cc
    apply Classical.byContradiction
    intro ne
    have bf := (gg b).mp (gf.input_mem_of_pairMember bc)
    have cf := (gg c).mp (gf.input_mem_of_pairMember cc)
    obtain ⟨n, x, y, nw, nx, ny, ne'⟩ := ds_differ_l I h.1 bf cf ne
    obtain ⟨m, mn, mw⟩ := hw.1.2 n nw
    obtain ⟨p, mp⟩ := (tree.sequence.2.2 m).mp mw
    obtain ⟨i, f, A, S, pp, ia, ss, ff, _⟩ := tree.row m p mp
    obtain ⟨s, sf, sb, _⟩ := ds_prefix_l I h hw bf mw
    obtain ⟨t, tf, tc, _⟩ := ds_prefix_l I h hw cf mw
    obtain ⟨B, ba, sB⟩ := ff.1.2.2 s ((ss s).mpr sf)
    obtain ⟨D, da, tD⟩ := ff.1.2.2 t ((ss t).mpr tf)
    have cb := ((ends b C).mp (gr b C bc)).2 m i B ⟨p, f, s, mp, pp, sb, sB⟩
    have cd := ((ends c C).mp (gr c C cc)).2 m i D ⟨p, f, t, mp, pp, tc, tD⟩
    have bd := nv_hit_unique_l I h hw (mat.level i A ia).1 ba da cb
      (nv_almost_hit_l I h hw ((mat.level j L jl).1.1 C (gf.output_mem_of_pairMember bc)) cd)
    subst D
    have eq := ff.2 s t B sB tD
    subst t
    exact ne' (sf.1.2 n x y ((sb.2 n x).mpr ⟨mn.predecessor_mem, nx⟩)
      ((tc.2 n y).mpr ⟨mn.predecessor_mem, ny⟩))⟩
  obtain ⟨a, aa⟩ := ZF.equinumerous_powerSet_functionSpace h I hP dd zo gg
  obtain ⟨k, kf, kr⟩ := ZF.exists_compositionFunction h I aa.1.1 gf
  refine ⟨j, L, k, jl, ⟨kf, ?_⟩, fun b C bc => ?_⟩
  · intro b c C bc cc
    obtain ⟨_, u, bu, uC⟩ := (kr b C).mp bc
    obtain ⟨_, v, cv, vC⟩ := (kr c C).mp cc
    exact aa.1.2 b c u bu (inj.2 u v C uC vC ▸ cv)
  · obtain ⟨_, u, _, uC⟩ := (kr b C).mp bc
    exact ((ends u C).mp (gr u C uC)).1

end YesMetaZFC.SetTheory.Topology
