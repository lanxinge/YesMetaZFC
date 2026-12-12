import YesMetaZFC.SetTheory.Combinatorics.CanjarAdjunction
import YesMetaZFC.Model.SetTheory.Multiverse.UltrafilterExtension

/-! # Canjar 递归的尾滤子和阶段基数界 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Ev_tail_cut_d / ev_tail_cut_m (ω n T) in M :=
  ⟪∀ k, k ∈ T ↔ k ∈ ω ∧ n ∈ k⟫

/-- 尾滤子的实际基由自然数编号。 -/
theorem ev_tail_base_l (h : M.Models ZF) {ω} (hw : M.IsOmega ω) :
    ∃ p B, IsFilter_d ω p ∧ Proper_d p ∧ Ev_free_d I ω p ∧ Ev_filter_basis_d p B ∧ M.CardinalLessOrEqual I B ω ∧
      ∀ T, M.MemberSubset T ω → (∃ n, M.mem n ω ∧ ∀ i, M.mem i ω → M.mem n i → M.mem i T) → M.mem T p := by
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  obtain ⟨p, hp, proper, spec⟩ := uf_tail_filter_l h hw
  let φ : BinarySchema 1 := {code := closedₛ (ev_tail_cut_m (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have sat n T : φ.denote ρ n T ↔ Ev_tail_cut_d ω n T := readₛ ev_tail_cut_sat_l ..
  obtain ⟨f, hf, read⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := ω) (target := p)
    (fun n nw => by
      let ψ : UnarySchema 1 := {code := closedₛ (.mem (.bound 1) .newest)}
      obtain ⟨T, hT⟩ := ZF.separation_exists_d h ψ (⟨fun _ => n, fun _ => n⟩ : Env M 1) ω
      refine ⟨T, (sat n T).mpr fun k => (hT k).trans ?_⟩
      simp only [ψ, schema_eval, Formula.satisfies_mem_iff]
      rfl)
    (fun n _ U V hu hv => h.1.eq_of_same_members U V (fun k => ((sat n U).mp hu k).trans ((sat n V).mp hv k).symm))
    (fun n T nw ht => (spec T).mpr ⟨fun k hk => (((sat n T).mp ht k).mp hk).1, n, nw,
      fun k kw nk => ((sat n T).mp ht k).mpr ⟨kw, nk⟩⟩)
  obtain ⟨B, hB⟩ := ZF.exists_range_of_setFunction h I hf.1 hf.2.1
  have fn : M.IsSetFunctionFromTo I f ω B := ⟨hf.1, hf.2.1, fun n nw =>
    (hf.2.2 n nw).imp fun T ht => ⟨(hB T).mpr ⟨n, ht.2⟩, ht.2⟩⟩
  refine ⟨p, B, hp, proper, ?_, ⟨fun T ht => ((hB T).mp ht).elim fun n nt => hf.output_mem_of_pairMember nt,
    ?_⟩, ZF.ordinal_image_bound_l I h o (ZF.exists_inclusionInjection h I (fun _ h => h)) fn
      (fun T ht => ((hB T).mp ht).imp fun n nt => ⟨fn.input_mem_of_pairMember nt, nt⟩),
    fun T tw tail => (spec T).mpr ⟨tw, tail⟩⟩
  · intro T tf tp
    obtain ⟨tw, n, nw, tail⟩ := (spec T).mp tp
    obtain ⟨k, kw, bound⟩ := (fe_fin_iff_bound_l I h hw tw).mp tf
    have upper : ∃ j, M.mem j ω ∧ M.mem n j ∧ M.mem k j := by
      rcases o.compare_eq_l h.1 nw kw with rfl | nk | kn
      · obtain ⟨j, jn, jw⟩ := hw.1.2 n nw
        exact ⟨j, jw, jn.predecessor_mem, jn.predecessor_mem⟩
      · obtain ⟨j, jk, jw⟩ := hw.1.2 k kw
        exact ⟨j, jw, (jk n).mpr (Or.inl nk), jk.predecessor_mem⟩
      · obtain ⟨j, jn, jw⟩ := hw.1.2 n nw
        exact ⟨j, jw, jn.predecessor_mem, (jn k).mpr (Or.inl kn)⟩
    obtain ⟨j, jw, nj, kj⟩ := upper
    exact KP.mem_irrefl_d K k ((o.mem kw).transitive j (bound j (tail j jw nj)) k kj)
  · intro T tp
    obtain ⟨_, n, nw, tail⟩ := (spec T).mp tp
    obtain ⟨U, ub, nu⟩ := fn.2.2 n nw
    exact ⟨U, ub, fun k hk => by
      obtain ⟨kw, nk⟩ := ((sat n U).mp ((read n U).mp nu).2 k).mp hk
      exact tail k kw nk⟩

set_predicate Ev_stage_budget_d / ev_stage_budget_m (ω i B) in M using I :=
  ⟪∀ μ, Formula.satisfies_isInfiniteCardinal_iff(ω, μ) → Formula.satisfies_cardinalLessOrEqual_iff(i, μ) →
    Formula.satisfies_cardinalLessOrEqual_iff(B, μ)⟫

/-- 在 d 以内取 max(ω, |i|)，并保留它相对任意阶段界的最小性。 -/
theorem ev_stage_quota_l (h : M.Models ZF) {ω d i} (hw : M.IsOmega ω) (dc : M.IsCardinal I d)
    (wd : M.mem ω d) (id : M.mem i d) :
    ∃ μ, M.mem μ d ∧ M.IsInfiniteCardinal I ω μ ∧ M.CardinalLessOrEqual I i μ ∧ Ev_stage_budget_d I ω i μ := by
  obtain ⟨κ, hc, _⟩ := ZF.ordinalCardinal_existsUnique h I (dc.1.mem id)
  obtain ⟨f, hf⟩ := hc.2
  obtain ⟨g, hg⟩ := ZF.exists_inverseBijection h I hf
  obtain ⟨t, ht⟩ := ZF.exists_inclusionInjection h I (dc.1.transitive i id)
  have kd : M.mem κ d := by
    rcases hc.1.eq_or_mem_of_cardinalLessOrEqual h I dc (ZF.exists_compositionInjection h I hf.1 ht) with e | kd
    · exact (dc.2 i id (e ▸ Exists.intro g hg)).elim
    · exact kd
  have wo := ZF.omega_cardinal_l I h hw
  have wi : M.IsInfiniteCardinal I ω ω := ⟨wo, ZF.exists_inclusionInjection h I (fun _ h => h)⟩
  rcases dc.1.compare_eq_l h.1 kd wd with e | lt | lt
  · exact ⟨ω, wd, wi, e ▸ Exists.intro g hg.1, fun _ ni _ => ni.2⟩
  · obtain ⟨u, hu⟩ := ZF.exists_inclusionInjection h I (wo.1.transitive κ lt)
    exact ⟨ω, wd, wi, ZF.exists_compositionInjection h I hg.1 hu, fun _ ni _ => ni.2⟩
  · exact ⟨κ, kd, ⟨hc.1, ZF.exists_inclusionInjection h I (hc.1.1.transitive ω lt)⟩, ⟨g, hg.1⟩,
      fun _ _ ⟨u, hu⟩ => ZF.exists_compositionInjection h I hf.1 hu⟩

end YesMetaZFC.SetTheory.Combinatorics
