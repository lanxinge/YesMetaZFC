import YesMetaZFC.SetTheory.Combinatorics.FiniteError

/-! # 内部有限块列及其指标迹 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Bl_seq_d / bl_seq_m (ω P C) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(C, ω, P) ∧
    (∀ i B, Formula.satisfies_orderedPairMem_iff(i, B, C) →
      B ⊆ ω ∧ finite_sat_l(ω, B) ∧ ∃ x ∈ B, x ∈ B) ∧
    ∀ i j B D, Formula.satisfies_orderedPairMem_iff(i, B, C) →
      Formula.satisfies_orderedPairMem_iff(j, D, C) → ¬ Formula.satisfies_extensionalEq_iff_eq(i, j) →
      ∀ x ∈ B, ¬ x ∈ D⟫

set_predicate Bl_trace_d / bl_trace_m (C X i) in M using I :=
  ⟪∃ B, Formula.satisfies_orderedPairMem_iff(i, B, C) ∧ ∃ x ∈ B, x ∈ X⟫

set_predicate Bl_inside_d / bl_inside_m (C X i) in M using I :=
  ⟪∃ B, Formula.satisfies_orderedPairMem_iff(i, B, C) ∧ B ⊆ X⟫

set_predicate Bl_point_d / bl_point_m (C i x) in M using I :=
  ⟪∃ B, Formula.satisfies_orderedPairMem_iff(i, B, C) ∧ x ∈ B⟫

/-- 全部块列合成一个实际集合，是 ω 到幂集的函数空间的子集。 -/
theoremₛ bl_space_l (h : M.Models ZF) {ω P N} (nf : M.IsFunctionSpace I N ω P) :
    ∃ T, M.MemberSubset T N ∧ ∀ C, M.mem C T ↔ Bl_seq_d I ω P C := by
  obtainₛ T, tt := ⟪C ∈ N | Bl_seq_d(ω, P, C)⟫ using I
  exact ⟨T, fun C ct => ((tt C).mp ct).1, fun C => (tt C).trans
    ⟨fun k => k.2, fun k => ⟨(nf C).mpr k.1, k⟩⟩⟩

private set_predicate Bl_single_d / bl_single_m (f n U) in M using I :=
  ⟪∃ x, Formula.satisfies_orderedPairMem_iff(n, x, f) ∧
    ∀ y, y ∈ U ↔ Formula.satisfies_extensionalEq_iff_eq(y, x)⟫

/-- 单射的每个值取单点集，得到实际块列。 -/
theoremₛ bl_singletons_l (h) {ω P f} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (ff : M.IsSetInjectionFromTo I f ω ω) :
    ∃ C, Bl_seq_d I ω P C ∧ ∀ n U, M.PairMember I n U C →
      ∃ x, M.PairMember I n x f ∧ ∀ y, M.mem y U ↔ y = x := by
  let K := ZF.modelsKP h
  obtainₛ C, cf, cr := ⟪n ∈ ω ↦ U ∈ P | Bl_single_d(f, n, U)⟫ using I
  case total =>
    intro n nw
    obtain ⟨x, _, nx⟩ := ff.1.2.2 n nw
    obtain ⟨U, uu⟩ := KP.exists_singleton K x
    exact ⟨U, ⟨x, nx, uu⟩⟩
  case unique =>
    intro n _ U V u v
    obtain ⟨x, nx, uu⟩ := u
    obtain ⟨y, ny, vv⟩ := v
    have eq := ff.1.1.2 n x y nx ny
    subst y
    exact h.1.eq_of_same_members U V (fun t => (uu t).trans (vv t).symm)
  case bound =>
    intro n U _ u
    obtain ⟨x, nx, uu⟩ := u
    exact (hP U).mpr (fun y yu => ((uu y).mp yu).symm ▸ ff.1.output_mem_of_pairMember nx)
  have read n U (nu : M.PairMember I n U C) := ((cr n U).mp nu).2
  refine ⟨C, ⟨cf, fun n U nu => ?_, fun m n U V mu nv ne => ?_⟩, read⟩
  · obtain ⟨x, nx, uu⟩ := read n U nu
    obtain ⟨z, ze, zw⟩ := hw.1.1
    obtain ⟨o, oz, ow⟩ := hw.1.2 z zw
    refine ⟨(hP U).mp (cf.output_mem_of_pairMember nu), ⟨o, ow, ?_⟩, x, (uu x).mpr rfl, (uu x).mpr rfl⟩
    obtainₛ g, gf, _ := ⟪U ↦ z⟫ using I via oz.predecessor_mem
    exact ⟨g, gf, fun a b w ag bg => ((uu a).mp (gf.input_mem_of_pairMember ag)).trans
      ((uu b).mp (gf.input_mem_of_pairMember bg)).symm⟩
  · obtain ⟨x, mx, uu⟩ := read m U mu
    obtain ⟨y, ny, vv⟩ := read n V nv
    exact fun t tu tv => ne (ff.2 m n x mx (((vv t).mp tv).symm.trans ((uu t).mp tu) ▸ ny))

theoremₛ bl_trace_exists_l (Z : M.Models ZF) (ω C X : M.Domain) :
    ∃ T, ∀ i, M.mem i T ↔ M.mem i ω ∧ Bl_trace_d I C X i := by
  obtainₛ T, hT := ⟪i ∈ ω | Bl_trace_d(C, X, i)⟫ using I
  exact ⟨T, hT⟩

theoremₛ bl_inside_exists_l (Z ω C X) :
    ∃ T, ∀ i, M.mem i T ↔ M.mem i ω ∧ Bl_inside_d I C X i := by
  obtainₛ T, hT := ⟪i ∈ ω | Bl_inside_d(C, X, i)⟫ using I
  exact ⟨T, hT⟩

private set_predicate Bl_avoid_d / bl_avoid_m (ω C F) in M using I :=
  ⟪∃ k ∈ ω, ∀ i ∈ ω, ¬ i ∈ k → ¬ Bl_trace_d(C, F, i)⟫

/-- 两两不交的块列在有限截断之后完全避开任意给定有限集。 -/
theoremₛ bl_finite_avoid_l (Z) {ω P C F} (hω)
    (hC : Bl_seq_d I ω P C) (hF : Finite_d I ω F) :
    ∃ k, M.mem k ω ∧ ∀ i, M.mem i ω → ¬ M.mem i k → ¬ Bl_trace_d I C F i := by
  let K := ZF.modelsKP Z
  let o := hω.isOrdinal K
  let φ : UnarySchema 2 := {code := closedₛ (bl_avoid_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C
  have read F : φ.denote ρ F ↔ Bl_avoid_d I ω C F := readₛ bl_avoid_sat_l I _ _ _ _
  apply (read F).mp (ZF.finite_ind_l I Z hω φ ρ ?_ ?_ F hF)
  · intro O ho
    obtain ⟨e, _, he⟩ := hω.1.1
    exact (read O).mpr ⟨e, he, fun _ _ _ ⟨_, _, x, _, hx⟩ => ho x hx⟩
  · intro F x E _ ih hE
    obtain ⟨k, hk, hold⟩ := (read F).mp ih
    classical
    by_cases hx : ∃ i B, M.PairMember I i B C ∧ M.mem x B
    · obtain ⟨i, B, hiB, hxB⟩ := hx
      have hi := hC.1.input_mem_of_pairMember hiB
      obtain ⟨m, hm, hkm, him⟩ : ∃ m, M.mem m ω ∧ M.MemberSubset k m ∧ M.mem i m := by
        rcases o.compare_eq_l Z.1 hi hk with h | h | h
        · obtain ⟨m, hm, hmw⟩ := hω.1.2 k hk
          exact ⟨m, hmw, fun y hy => (hm y).mpr (Or.inl hy), h.symm ▸ hm.predecessor_mem⟩
        · exact ⟨k, hk, fun _ h => h, h⟩
        · obtain ⟨m, hm, hmw⟩ := hω.1.2 i hi
          exact ⟨m, hmw, fun y hy => (hm y).mpr (Or.inl ((o.mem hi).transitive k h y hy)), hm.predecessor_mem⟩
      refine (read E).mpr ⟨m, hm, fun j hj hjm ⟨D, hjD, y, hyD, hyE⟩ => ?_⟩
      rcases (hE y).mp hyE with hyF | rfl
      · exact hold j hj (fun hj => hjm (hkm j hj)) ⟨D, hjD, y, hyD, hyF⟩
      · exact hC.2.2 i j B D hiB hjD (fun e => hjm (e ▸ him)) y hxB hyD
    · exact (read E).mpr ⟨k, hk, fun i hi hik ⟨B, hiB, y, hyB, hyE⟩ =>
        ((hE y).mp hyE).elim (fun hyF => hold i hi hik ⟨B, hiB, y, hyB, hyF⟩)
          (fun e => hx ⟨i, B, hiB, e ▸ hyB⟩)⟩

end YesMetaZFC.SetTheory.Combinatorics
