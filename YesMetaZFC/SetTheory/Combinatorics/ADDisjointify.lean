import YesMetaZFC.SetTheory.Combinatorics.PacketSelection

/-! # 可数 AD 列逐项剥离先前成员 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project Ideal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Fe_new_point_d / fe_new_point_m (f i x) in M using I :=
  ⟪(∃ A, Formula.satisfies_orderedPairMem_iff(i, A, f) ∧ x ∈ A) ∧
    ∀ j ∈ i, ∀ B, Formula.satisfies_orderedPairMem_iff(j, B, f) → x ∉ B⟫

private set_predicate Fe_new_row_d / fe_new_row_m (f i U) in M using I :=
  ⟪∀ x, x ∈ U ↔ Fe_new_point_d(f, i, x)⟫

/-- 去掉每项与有限前缀的全部交点，得到余有限子集，并与所有先前原成员不交。 -/
theorem fe_ad_disjointify_l (h : M.Models ZF) {ω P E f} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (ad : Fe_ad_d I ω E) (ff : M.IsSetInjectionFromTo I f ω E) :
    ∃ g, M.IsSetFunctionFromTo I g ω P ∧
      (∀ i A U, M.PairMember I i A f → M.PairMember I i U g → M.MemberSubset U A ∧ Fe_subset_d I ω A U) ∧
      ∀ i j A U, M.mem i j → M.PairMember I i A f → M.PairMember I j U g → ∀ x, M.mem x U → ¬ M.mem x A := by
  let φ : BinarySchema 1 := {code := closedₛ (fe_new_row_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => f, fun _ => f⟩
  have sat i U : φ.denote ρ i U ↔ Fe_new_row_d I f i U := readₛ fe_new_row_sat_l I ..
  have sub {i A x} (ia : M.PairMember I i A f) (px : Fe_new_point_d I f i x) : M.mem x A := by
    obtain ⟨B, ib, xb⟩ := px.1
    exact ff.1.1.2 i B A ib ia ▸ xb
  obtain ⟨g, gf, gr⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := ω) (target := P)
    (fun i iw => by
      let ψ : UnarySchema 2 := {code := closedₛ (fe_new_point_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
      have pt x : ψ.denote (ρ.push i) x ↔ Fe_new_point_d I f i x := readₛ fe_new_point_sat_l I ..
      obtain ⟨U, uu⟩ := ZF.separation_exists_d h ψ (ρ.push i) ω
      exact ⟨U, (sat i U).mpr (fun x => (uu x).trans ⟨fun hx => (pt x).mp hx.2, fun hx => by
        obtain ⟨A, ia, xa⟩ := hx.1
        exact ⟨(ad.1 A (ff.1.output_mem_of_pairMember ia)).1 x xa, (pt x).mpr hx⟩⟩)⟩)
    (fun i _ U V iu iv => h.1.eq_of_same_members U V (fun x =>
      (((sat i U).mp iu) x).trans (((sat i V).mp iv) x).symm))
    (fun i U iw iu => (hP U).mpr (fun x xu => by
      obtain ⟨A, ia, xa⟩ := ((((sat i U).mp iu) x).mp xu).1
      exact (ad.1 A (ff.1.output_mem_of_pairMember ia)).1 x xa))
  have row i U (iu : M.PairMember I i U g) := (sat i U).mp ((gr i U).mp iu).2
  refine ⟨g, gf, fun i A U ia iu => ⟨fun x xu => sub ia (((row i U iu) x).mp xu), ?_⟩,
    fun i j A U ij ia ju x xu => (((row j U ju) x).mp xu).2 i ij A ia⟩
  obtain ⟨S, sf, sr⟩ := fe_prefix_range_l I h hw (ff.1.input_mem_of_pairMember ia) ff.1
  obtain ⟨J, jj, spec⟩ := fe_fin_ideal_l I h hw ω
  have aw := (ad.1 A (ff.1.output_mem_of_pairMember ia)).1
  obtain ⟨V, vj, cover⟩ := id_trace_fin_l I h hw jj sf (X := A) (fun B bs => by
    obtain ⟨j, ji, jb⟩ := (sr B).mp bs
    have ne : A ≠ B := fun eq => KP.mem_irrefl_d (ZF.modelsKP h) i (ff.2 j i B jb (eq ▸ ia) ▸ ji)
    obtain ⟨T, tj, trace⟩ := fe_orth_trace_l I h (fun T tw tf => (spec T).mpr ⟨tw, tf⟩)
      (ad.2 A (ff.1.output_mem_of_pairMember ia) B (ff.1.output_mem_of_pairMember jb) ne)
    exact ⟨T, tj, fun x xa xb => trace x (aw x xa) xa xb⟩)
  refine ⟨V, ((spec V).mp vj).2, fun x xa => (Classical.em (M.mem x V)).elim Or.inr (fun xv =>
    Or.inl (((row i U iu) x).mpr ⟨⟨A, ia, xa⟩, fun j ji B jb xb =>
      xv (cover x xa ⟨B, (sr B).mpr ⟨j, ji, jb⟩, xb⟩)⟩))⟩

end YesMetaZFC.SetTheory.Combinatorics
