import YesMetaZFC.SetTheory.Combinatorics.Diagonal

/-! # 递减自然数集列的内部伪交 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Pi_point_d / pi_point_m (C i x) in M using I :=
  ⟪i ∈ x ∧ ∃ A, Formula.satisfies_orderedPairMem_iff(i, A, C) ∧ x ∈ A⟫

private set_predicate Pi_min_d / pi_min_m (C i x) in M using I :=
  ⟪Pi_point_d(C, i, x) ∧ ∀ y ∈ x, ¬ Pi_point_d(C, i, y)⟫

/-- 第 i 行取严格大于 i 的最小成员。值域无限，且只从内部有限前缀产生误差。 -/
theorem fe_pseudointersection_l (Z : M.Models ZF) {ω P C} (hω : M.IsOmega ω) (hP : M.IsPowerSetOf P ω)
    (hC : M.IsSetFunctionFromTo I C ω P) (hinf : ∀ i A, M.PairMember I i A C → ¬ Finite_d I ω A)
    (hdec : ∀ i j A B, M.mem i j → M.PairMember I i A C → M.PairMember I j B C → M.MemberSubset B A) :
    ∃ X, M.MemberSubset X ω ∧ ¬ Finite_d I ω X ∧
      ∀ i A, M.PairMember I i A C → Fe_subset_d I ω X A := by
  let K := ZF.modelsKP Z
  let o := hω.isOrdinal K
  let φ : BinarySchema 1 := {code := closedₛ (pi_min_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => C, fun _ => C⟩
  have read i x : φ.denote ρ i x ↔ Pi_min_d I C i x := readₛ pi_min_sat_l I _ _ _ _
  have inω {i x} (h : Pi_point_d I C i x) : M.mem x ω := by
    obtain ⟨_, A, hiA, hx⟩ := h
    exact (hP A).mp (hC.output_mem_of_pairMember hiA) x hx
  obtain ⟨f, hf, spec⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := ω) (by
    intro i hi
    obtain ⟨A, hA, hiA⟩ := hC.2.2 i hi
    obtain ⟨j, hj, hjω⟩ := hω.1.2 i hi
    have hex : ∃ x, Pi_point_d I C i x := Classical.byContradiction fun h =>
      hinf i A hiA ((fe_fin_iff_bound_l I Z hω ((hP A).mp hA)).mpr ⟨j, hjω, fun x hx => by
        rcases o.compare_eq_l Z.1 ((hP A).mp hA x hx) hi with e | e | e
        · exact e.symm ▸ hj.predecessor_mem
        · exact (hj x).mpr (Or.inl e)
        · exact (h ⟨x, e, A, hiA, hx⟩).elim⟩)
    obtain ⟨x, hx⟩ := hex
    let ψ : UnarySchema 2 := {code := closedₛ (pi_point_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
    have r y : ψ.denote (ρ.push i) y ↔ Pi_point_d I C i y := readₛ pi_point_sat_l I _ _ _ _
    obtain ⟨y, _, hy, hmin⟩ := ZF.ordinal_min_l Z ψ (ρ.push i) (o.mem (inω hx)) ((r x).mpr hx)
    exact ⟨y, (read i y).mpr ⟨(r y).mp hy, fun z hz h => hmin z hz ((r z).mpr h)⟩⟩) (by
    intro i _ x y hx hy
    obtain ⟨hx, hxm⟩ := (read i x).mp hx
    obtain ⟨hy, hym⟩ := (read i y).mp hy
    exact (o.compare_eq_l Z.1 (inω hx) (inω hy)).elim id
      (fun h => (h.elim (fun h => hym x h hx) (fun h => hxm y h hy)).elim))
    (fun i y _ h => inω ((read i y).mp h).1)
  obtain ⟨X, ran⟩ := ZF.exists_range_of_setFunction Z I hf.1 hf.2.1
  have hX : M.MemberSubset X ω := fun x hx => ((ran x).mp hx).elim (fun _ h => hf.output_mem_of_pairMember h)
  have point {i x} (h : M.PairMember I i x f) := ((read i x).mp ((spec i x).mp h).2).1
  refine ⟨X, hX, ?_, fun n A hnA => ?_⟩
  · intro h
    obtain ⟨n, hn, bound⟩ := (fe_fin_iff_bound_l I Z hω hX).mp h
    obtain ⟨x, hx, hnx⟩ := hf.2.2 n hn
    exact o.wellOrder.linear.irrefl x hx ((o.mem hx).transitive n (point hnx).1 x (bound x ((ran x).mpr ⟨n, hnx⟩)))
  · have hn := hC.input_mem_of_pairMember hnA
    obtain ⟨k, hk, bound⟩ := fe_prefix_bound_l I Z hω hn hf
    refine (fe_subset_tail_l I Z hω hX).mpr ⟨k, hk, fun x hx h => ?_⟩
    obtain ⟨i, hix⟩ := (ran x).mp hx
    obtain ⟨_, B, hiB, hxB⟩ := point hix
    rcases o.compare_eq_l Z.1 (hf.input_mem_of_pairMember hix) hn with he | he | he
    · subst i
      exact hC.1.2 n B A hiB hnA ▸ hxB
    · exact (h (bound i x he hix)).elim
    · balance [hdec]

end YesMetaZFC.SetTheory.Combinatorics
