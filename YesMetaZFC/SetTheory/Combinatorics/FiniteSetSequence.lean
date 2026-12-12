import YesMetaZFC.SetTheory.Combinatorics.BlockSequence
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.RelationChain

/-! # 有限集列的递增部分与两两不交部分 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Bl_stable_d / bl_stable_m (C J F) in M using I :=
  ⟪∀ x ∈ F, (∀ i ∈ J, Bl_point_d(C, i, x)) ∨ (∀ i ∈ J, ¬ Bl_point_d(C, i, x))⟫

private set_predicate Bl_thin_d / bl_thin_m (ω C F) in M using I :=
  ⟪∀ J, ¬ finite_sat_l(ω, J) → ∃ D, D ⊆ J ∧ ¬ finite_sat_l(ω, D) ∧ Bl_stable_d(C, D, F)⟫

/-- 逐点二分后，有限个点在同一个无限指标集上分别稳定。 -/
theorem bl_stabilize_l (Z : M.Models ZF) {ω C F J} (hω : M.IsOmega ω) (hf : Finite_d I ω F)
    (hj : ¬ Finite_d I ω J) : ∃ D, M.MemberSubset D J ∧ ¬ Finite_d I ω D ∧ Bl_stable_d I C D F := by
  let K := ZF.modelsKP Z
  let φ : UnarySchema 2 := {code := closedₛ (bl_thin_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C
  have r F : φ.denote ρ F ↔ Bl_thin_d I ω C F := readₛ bl_thin_sat_l I Z.1 _ _ _ _
  apply (r F).mp (ZF.finite_ind_l I Z hω φ ρ ?_ ?_ F hf) J hj
  · intro O hO
    exact (r O).mpr (fun J hj => ⟨J, fun _ h => h, hj, fun x hx => (hO x hx).elim⟩)
  · intro F x E _ ih hE
    apply (r E).mpr
    intro J hj
    obtain ⟨B, hBJ, hb, hold⟩ := (r F).mp ih J hj
    let ψ : UnarySchema 2 := {code := closedₛ (bl_point_m (𝒞 := 𝒞) (.bound 2) .newest (.bound 1))}
    let η := (⟨fun _ => C, fun _ => C⟩ : Env M 1).push x
    obtain ⟨T, hT⟩ := ZF.separation_exists_d Z ψ η B
    have ht i : M.mem i T ↔ M.mem i B ∧ Bl_point_d I C i x :=
      (hT i).trans (and_congr_right fun _ => by exact readₛ bl_point_sat_l I _ _ _ _)
    have lift D (hD : M.MemberSubset D B) (hd : ¬ Finite_d I ω D)
        (hx : (∀ i, M.mem i D → Bl_point_d I C i x) ∨ (∀ i, M.mem i D → ¬ Bl_point_d I C i x)) :
        ∃ D, M.MemberSubset D J ∧ ¬ Finite_d I ω D ∧ Bl_stable_d I C D E :=
      ⟨D, fun i hi => hBJ i (hD i hi), hd, fun y hy => ((hE y).mp hy).elim
        (fun h => (hold y h).imp (fun h i hi => h i (hD i hi)) (fun h i hi => h i (hD i hi)))
        (fun e => e.symm ▸ hx)⟩
    classical
    by_cases hf : Finite_d I ω T
    · obtain ⟨D, hD⟩ := KP.difference_exists_d K T B
      apply lift D (fun i hi => ((hD i).mp hi).1) ?_ (Or.inr (fun i hi h =>
        ((hD i).mp hi).2 ((ht i).mpr ⟨((hD i).mp hi).1, h⟩)))
      intro hd
      exact hb (ZF.finite_union_l I Z hω hf hd (fun i => ⟨fun hi =>
        (Classical.em (M.mem i T)).imp id (fun h => (hD i).mpr ⟨hi, h⟩),
        fun h => h.elim (fun hi => ((ht i).mp hi).1) (fun hi => ((hD i).mp hi).1)⟩))
    · exact lift T (fun i hi => ((ht i).mp hi).1) hf (Or.inl (fun i hi => ((ht i).mp hi).2))

private set_predicate Bl_stage_d / bl_stage_m (ω C s) in M using I :=
  ⟪∃ i ∈ ω, ∃ J, OrderedPairConvention.Interpretation.satisfies_code_iff(s, i, J) ∧
    J ⊆ ω ∧ ¬ finite_sat_l(ω, J) ∧ (∀ j ∈ J, i ∈ j) ∧
    ∃ F, Formula.satisfies_orderedPairMem_iff(i, F, C) ∧ Bl_stable_d(C, J, F)⟫

private set_predicate Bl_step_d / bl_step_m (s t) in M using I :=
  ⟪∃ i J j D, OrderedPairConvention.Interpretation.satisfies_code_iff(s, i, J) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(t, j, D) ∧ j ∈ J ∧ D ⊆ J⟫

set_predicate Bl_thin_state_d / bl_thin_state_m (B n i J) in M using I :=
  ⟪∃ s, Formula.satisfies_orderedPairMem_iff(n, s, B) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(s, i, J)⟫

/-- 有限集列的可数抽稀。每条保留尾部同时稳定当前有限集，后续选择全落在此前尾部内。 -/
theorem bl_thinning_l (Z : M.Models ZFC) {ω P C R} (hω : M.IsOmega ω) (hP : M.IsPowerSetOf P ω)
    (hC : M.IsSetFunctionFromTo I C ω R) (hf : ∀ i F, M.PairMember I i F C → Finite_d I ω F) :
    ∃ S B, M.IsSetFunctionFromTo I B ω S ∧
      (∀ n, M.mem n ω → ∃ i J, Bl_thin_state_d I B n i J) ∧
      (∀ n i J, Bl_thin_state_d I B n i J → M.mem i ω ∧ M.MemberSubset J ω ∧ ¬ Finite_d I ω J ∧
        (∀ j, M.mem j J → M.mem i j) ∧ ∀ F, M.PairMember I i F C → Bl_stable_d I C J F) ∧
      ∀ n m i J j D, M.mem n m → Bl_thin_state_d I B n i J → Bl_thin_state_d I B m j D →
        M.mem j J ∧ M.MemberSubset D J := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  obtain ⟨Q, hQ⟩ := ZF.exists_cartesianProduct z I ω P
  let φ : UnarySchema 2 := {code := closedₛ (bl_stage_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C
  obtain ⟨S, hS⟩ := ZF.separation_exists_d z φ ρ Q
  have stage s : M.mem s S ↔ Bl_stage_d I ω C s := by
    have r : φ.denote ρ s ↔ Bl_stage_d I ω C s := readₛ bl_stage_sat_l I Z.1 _ _ _ _
    refine (hS s).trans ⟨fun h => r.mp h.2, fun h => ⟨?_, r.mpr h⟩⟩
    obtain ⟨i, hi, D, code, hd, _⟩ := h
    exact (hQ s).mpr ⟨i, hi, D, (hP D).mpr hd, code⟩
  have extend j J (hj : M.mem j ω) (hJ : M.MemberSubset J ω) (hjinf : ¬ Finite_d I ω J) :
      ∃ t D, M.mem t S ∧ I.Codes t j D ∧ M.MemberSubset D J := by
    obtain ⟨k, hk, hkω⟩ := hω.1.2 j hj
    obtain ⟨Y, hY⟩ := KP.difference_exists_d K k J
    have hy : ¬ Finite_d I ω Y := by
      intro hy
      classical
      obtain ⟨U, hU⟩ := KP.exists_unionOfTwo K k Y
      apply hjinf (ZF.finite_subset_l I z (ZF.finite_union_l I z hω
        ⟨k, hkω, ZF.exists_inclusionInjection z I (fun _ h => h)⟩ hy hU) (fun x hx => (hU x).mpr ?_))
      exact (Classical.em (M.mem x k)).imp_right (fun h => (hY x).mpr ⟨hx, h⟩)
    obtain ⟨F, _, hjF⟩ := hC.2.2 j hj
    obtain ⟨D, hD, hd, stable⟩ := bl_stabilize_l I z hω (hf j F hjF) hy
    have hDJ : M.MemberSubset D J := fun i hi => ((hY i).mp (hD i hi)).1
    obtain ⟨t, ht⟩ := I.total j D
    refine ⟨t, D, (stage t).mpr ⟨j, hj, D, ht, fun i hi => hJ i (hDJ i hi), hd, ?_, F, hjF, stable⟩, ht, hDJ⟩
    intro i hi
    have hn := ((hY i).mp (hD i hi)).2
    exact ((hω.isOrdinal K).compare_eq_l Z.1 hj (hJ i (hDJ i hi))).elim
      (fun e => (hn (e ▸ hk.predecessor_mem)).elim)
      (fun h => h.resolve_right (fun h => hn ((hk i).mpr (Or.inl h))))
  let ψ : BinarySchema 0 := {code := closedₛ (bl_step_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let η : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  have read s t : ψ.denote η s t ↔ Bl_step_d I s t := readₛ bl_step_sat_l I _ _ _
  obtain ⟨g, hg, hg'⟩ := ZFC.uniformize_formula_l I Z ψ η (X := S) (Y := S) (by
    intro s hs
    obtain ⟨i, _, J, hs, hj, hi, _, _⟩ := (stage s).mp hs
    have hne : ∃ j, M.mem j J := Classical.byContradiction fun h => hi
      (ZF.finite_empty_l I z hω (fun x hx => h ⟨x, hx⟩))
    obtain ⟨j, hj'⟩ := hne
    obtain ⟨t, D, ht, hc, hD⟩ := extend j J (hj j hj') hj hi
    exact ⟨t, ht, (read s t).mpr ⟨i, J, j, D, hs, hc, hj', hD⟩⟩)
  obtain ⟨o, _, ho⟩ := hω.1.1
  obtain ⟨s, _, hs, _, _⟩ := extend o ω ho (fun _ h => h)
    (fun ⟨n, hn, h⟩ => ZF.omega_not_le_finite_l I z hω n hn h)
  obtain ⟨B, hB, _, hstep⟩ := ZFC.iterate_l I z hω hg hs
  have later := ZF.rel_chain_l I z ψ η hω hB (by
    intro s t u _ _ _ h g
    obtain ⟨i, J, j, D, hs, ht, hj, hD⟩ := (read s t).mp h
    obtain ⟨j', D', k, E, ht', hu, hk, hE⟩ := (read t u).mp g
    obtain ⟨rfl, rfl⟩ := I.injective ht ht'
    exact (read s u).mpr ⟨i, J, k, E, hs, hu, hD k hk, fun x hx => hD x (hE x hx)⟩)
    (fun i j s t h hs ht => hg' s t (hstep i j s t h hs ht))
  refine ⟨S, B, hB, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨s, hs, hns⟩ := hB.2.2 n hn
    obtain ⟨i, _, J, hc, _⟩ := (stage s).mp hs
    exact ⟨i, J, s, hns, hc⟩
  · rintro n i J ⟨s, hns, hs⟩
    obtain ⟨i', hi, J', hs', hJ, hJi, hlt, F, hiF, h⟩ := (stage s).mp (hB.output_mem_of_pairMember hns)
    obtain ⟨rfl, rfl⟩ := I.injective hs hs'
    exact ⟨hi, hJ, hJi, hlt, fun G hg => hC.1.2 i F G hiF hg ▸ h⟩
  · rintro n m i J j D h ⟨s, hns, hs⟩ ⟨t, hmt, ht⟩
    obtain ⟨i', J', j', D', hs', ht', hj, hd⟩ := (read s t).mp (later n m s t h hns hmt)
    obtain ⟨rfl, rfl⟩ := I.injective hs hs'
    obtain ⟨rfl, rfl⟩ := I.injective ht ht'
    exact ⟨hj, hd⟩

set_predicate Bl_parts_d / bl_parts_m (C B n t) in M using I :=
  ⟪∃ U D i J F, OrderedPairConvention.Interpretation.satisfies_code_iff(t, U, D) ∧ Bl_thin_state_d(B, n, i, J) ∧
    Formula.satisfies_orderedPairMem_iff(i, F, C) ∧
    (∀ x, x ∈ U ↔ x ∈ F ∧ (∀ j ∈ J, Bl_point_d(C, j, x))) ∧
    (∀ x, x ∈ D ↔ x ∈ F ∧ ¬ x ∈ U)⟫

/-- 有限集列的实际抽稀及分拆。每一对分量均为内部集合。 -/
theorem bl_decompose_l (Z : M.Models ZFC) {ω P C R} (hω : M.IsOmega ω) (hP : M.IsPowerSetOf P ω)
    (hC : M.IsSetFunctionFromTo I C ω R)
    (hf : ∀ i F, M.PairMember I i F C → M.MemberSubset F ω ∧ Finite_d I ω F) :
    ∃ S B Q G, M.IsSetFunctionFromTo I B ω S ∧ M.IsCartesianProduct I Q P P ∧ M.IsSetFunctionFromTo I G ω Q ∧
      (∀ n t, M.PairMember I n t G → Bl_parts_d I C B n t) ∧
      (∀ n i J m j J', M.mem n m → Bl_thin_state_d I B n i J → Bl_thin_state_d I B m j J' → M.mem i j) ∧
      ∀ n m u v U D U' D', M.mem n m → M.PairMember I n u G → M.PairMember I m v G →
        I.Codes u U D → I.Codes v U' D' → M.MemberSubset U U' ∧ (∀ x, M.mem x D → ¬ M.mem x D') := by
  let z := ZFC.models_zf_l Z
  obtain ⟨S, B, hB, ht, inv, link⟩ := bl_thinning_l I Z hω hP hC (fun i F h => (hf i F h).2)
  obtain ⟨Q, hQ⟩ := ZF.exists_cartesianProduct z I P P
  let φ : BinarySchema 2 := {code := closedₛ (bl_parts_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => C, fun _ => C⟩ : Env M 1).push B
  have read n t : φ.denote ρ n t ↔ Bl_parts_d I C B n t := readₛ bl_parts_sat_l I _ _ _ _ _
  obtain ⟨G, hG, hg⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ (source := ω) (target := Q) (by
    intro n hn
    obtain ⟨i, J, h⟩ := ht n hn
    obtain ⟨F, _, hiF⟩ := hC.2.2 i (inv n i J h).1
    let ψ : UnarySchema 2 := {code := closedₛ (Formula.forallMem (.bound 1)
      (bl_point_m (𝒞 := 𝒞) (.bound 3) .newest (.bound 1)))}
    let η := (⟨fun _ => C, fun _ => C⟩ : Env M 1).push J
    obtain ⟨U, hU⟩ := ZF.separation_exists_d z ψ η F
    have r x : M.mem x U ↔ M.mem x F ∧ ∀ j, M.mem j J → Bl_point_d I C j x := by
      refine (hU x).trans (and_congr_right fun _ => ?_)
      simp only [ψ, schema_eval, Formula.satisfies_forallMem_iff, bl_point_sat_l I]
      rfl
    obtain ⟨D, hD⟩ := KP.difference_exists_d (ZF.modelsKP z) U F
    obtain ⟨t, ht⟩ := I.total U D
    exact ⟨t, (read n t).mpr ⟨U, D, i, J, F, ht, h, hiF, r, hD⟩⟩) (by
    intro n _ u v h g
    obtain ⟨U, D, i, J, F, hu, ⟨s, hns, hs⟩, hiF, hU, hD⟩ := (read n u).mp h
    obtain ⟨U', D', i', J', F', hv, ⟨s', hns', hs'⟩, hiF', hU', hD'⟩ := (read n v).mp g
    have e := hB.1.2 n s s' hns hns'
    subst s'
    obtain ⟨rfl, rfl⟩ := I.injective hs hs'
    have e := hC.1.2 i F F' hiF hiF'
    subst F'
    have e := Z.1.eq_of_same_members U U' (fun x => (hU x).trans (hU' x).symm)
    subst U'
    have e := Z.1.eq_of_same_members D D' (fun x => (hD x).trans (hD' x).symm)
    subst D'
    exact I.unique hu hv) (by
    intro n t _ h
    obtain ⟨U, D, i, _, F, ht, _, hiF, hU, hD⟩ := (read n t).mp h
    have f := (hf i F hiF).1
    exact (hQ t).mpr ⟨U, (hP U).mpr (fun x hx => f x ((hU x).mp hx).1),
      D, (hP D).mpr (fun x hx => f x ((hD x).mp hx).1), ht⟩)
  have parts n t (h : M.PairMember I n t G) := (read n t).mp ((hg n t).mp h).2
  refine ⟨S, B, Q, G, hB, hQ, hG, parts, fun n i J m j D h hi hj => (inv n i J hi).2.2.2.1 j
    (link n m i J j D h hi hj).1, ?_⟩
  intro n m u v U D U' D' h hu hv cu cv
  obtain ⟨U₀, D₀, i, J, F, cu₀, hi, hiF, hU, hD⟩ := parts n u hu
  obtain ⟨U₁, D₁, j, J', F', cv₀, hj, hjF, hU', hD'⟩ := parts m v hv
  obtain ⟨rfl, rfl⟩ := I.injective cu cu₀
  obtain ⟨rfl, rfl⟩ := I.injective cv cv₀
  obtain ⟨hjJ, ht⟩ := link n m i J j J' h hi hj
  have hit x : Bl_point_d I C j x → M.mem x F' := fun ⟨F₀, h, hx⟩ => hC.1.2 j F₀ F' h hjF ▸ hx
  refine ⟨fun x hx => (hU' x).mpr ⟨hit x (((hU x).mp hx).2 j hjJ), fun k hk => ((hU x).mp hx).2 k (ht k hk)⟩,
    fun x hx hx' => ?_⟩
  have stable := inv n i J hi |>.2.2.2.2 F hiF x ((hD x).mp hx).1
  exact stable.elim (fun h => ((hD x).mp hx).2 ((hU x).mpr ⟨((hD x).mp hx).1, h⟩))
    (fun h => h j hjJ ⟨F', hjF, ((hD' x).mp hx').1⟩)

end YesMetaZFC.SetTheory.Combinatorics
