import YesMetaZFC.SetTheory.Topology.PsiDense
import YesMetaZFC.SetTheory.Topology.Closure
import YesMetaZFC.SetTheory.Combinatorics.FiniteSetSequence
import YesMetaZFC.SetTheory.FunctionCoordinates
import YesMetaZFC.SetTheory.Card.Cofinality.Countable

/-! # 从不交块列到任意有限集列的聚点判据 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Descriptive Combinatorics
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem nat_gt_l (K : M.Models KP) {ω a b} (hω : M.IsOmega ω)
    (ha : M.mem a ω) (hb : M.mem b ω) : ∃ n, M.mem n ω ∧ M.mem a n ∧ M.mem b n := by
  let o := hω.isOrdinal K
  rcases o.compare_eq_l K.1 ha hb with rfl | h | h
  · obtain ⟨n, hn, hw⟩ := hω.1.2 a ha
    exact ⟨n, hw, hn.predecessor_mem, hn.predecessor_mem⟩
  · obtain ⟨n, hn, hw⟩ := hω.1.2 b hb
    exact ⟨n, hw, (hn a).mpr (Or.inl h), hn.predecessor_mem⟩
  · obtain ⟨n, hn, hw⟩ := hω.1.2 a ha
    exact ⟨n, hw, hn.predecessor_mem, (hn b).mpr (Or.inl h)⟩

private set_predicate Tp_event_hits_d / tp_event_hits_m (ω C G) in M using I :=
  ⟪(∀ V ∈ G, ∃ k ∈ ω, ∀ n ∈ ω, k ∈ n → Bl_trace_d(C, V, n)) →
    ∃ k ∈ ω, ∀ n ∈ ω, k ∈ n → ∀ V ∈ G, Bl_trace_d(C, V, n)⟫

private theorem tp_event_hits_l (Z : M.Models ZF) {ω C G} (hω : M.IsOmega ω)
    (hg : Finite_d I ω G) : Tp_event_hits_d I ω C G := by
  let K := ZF.modelsKP Z
  let φ : UnarySchema 2 := {code := closedₛ (tp_event_hits_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C
  have read G : φ.denote ρ G ↔ Tp_event_hits_d I ω C G := readₛ tp_event_hits_sat_l I _ _ _ _
  apply (read G).mp (ZF.finite_ind_l I Z hω φ ρ ?_ ?_ G hg)
  · intro O ho
    obtain ⟨e, _, he⟩ := hω.1.1
    exact (read O).mpr (fun _ => ⟨e, he, fun _ _ _ V hv => (ho V hv).elim⟩)
  · intro B V G _ ih hG
    apply (read G).mpr
    intro h
    obtain ⟨i, hi, hl⟩ := (read B).mp ih (fun U hu => h U ((hG U).mpr (Or.inl hu)))
    obtain ⟨j, hj, hr⟩ := h V ((hG V).mpr (Or.inr rfl))
    obtain ⟨k, hk, hik, hjk⟩ := nat_gt_l K hω hi hj
    refine ⟨k, hk, fun n hn hkn U hu => ?_⟩
    rcases (hG U).mp hu with h | rfl
    · exact hl n hn ((hω.members_areOrdinals K n hn).transitive k hkn i hik) U h
    · exact hr n hn ((hω.members_areOrdinals K n hn).transitive k hkn j hjk)

private set_predicate Tp_decomp_index_d / tp_decomp_index_m (B n i) in M using I :=
  ⟪∃ J, Bl_thin_state_d(B, n, i, J)⟫

private set_predicate Tp_nonempty_at_d / tp_nonempty_at_m (D i) in M using I :=
  ⟪∃ A, Formula.satisfies_orderedPairMem_iff(i, A, D) ∧ ∃ x ∈ A, x ∈ A⟫

/-- 若所有不交块列有聚点，则任意非空有限自然数集列在 Ψ 超空间中有聚点。 -/
theorem psi_finite_seq_acc_l (Z : M.Models ZFC) {ω A X τ H σ P R C} (hω : M.IsOmega ω)
    (hA : Fe_ad_d I ω A) (hΨ : Psi_space_d I ω A X τ) (hτ : Top_d X τ)
    (hH : Vt_space_d X τ H) (hσ : ∀ U, M.mem U σ ↔ Vt_open_d I ω H τ U)
    (hP : M.IsPowerSetOf P ω) (hC : M.IsSetFunctionFromTo I C ω R)
    (hf : ∀ i F, M.PairMember I i F C → M.MemberSubset F ω ∧ Finite_d I ω F ∧ ∃ x, M.mem x F)
    (blocks : ∀ C, Bl_seq_d I ω P C → ∃ L, M.mem L H ∧ Tp_acc_d I ω σ C L) :
    ∃ L, M.mem L H ∧ Tp_acc_d I ω σ C L := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let o := hω.isOrdinal K
  obtain ⟨S, B, Q, G, hB, hQ, hG, part, incr, relation⟩ := bl_decompose_l I Z hω hP hC (fun i F h =>
    ⟨(hf i F h).1, (hf i F h).2.1⟩)
  obtain ⟨U, D, hU, hD, proj⟩ := ZF.function_coords_l I z hG (fun p h => by
    obtain ⟨a, ha, b, hb, h⟩ := (hQ p).mp h
    exact ⟨a, b, ha, hb, h⟩)
  have data n (hn : M.mem n ω) : ∃ i J F V W t, M.PairMember I n t G ∧ I.Codes t V W ∧
      Bl_thin_state_d I B n i J ∧ M.PairMember I i F C ∧ M.IsUnionOfTwo F V W ∧
      M.PairMember I n V U ∧ M.PairMember I n W D := by
    obtain ⟨t, _, ht⟩ := hG.2.2 n hn
    obtain ⟨V, W, i, J, F, h, hn, hiF, hv, hw⟩ := part n t ht
    exact ⟨i, J, F, V, W, t, ht, h, hn, hiF, fun x => ⟨fun hx =>
      (Classical.em (M.mem x V)).imp_right (fun h => (hw x).mpr ⟨hx, h⟩),
      fun h => h.elim (fun h => ((hv x).mp h).1) (fun h => ((hw x).mp h).1)⟩,
      (proj n t V W ht h).1, (proj n t V W ht h).2⟩
  have mono n m V W (h : M.mem n m) (hn : M.PairMember I n V U) (hm : M.PairMember I m W U) : M.MemberSubset V W := by
    obtain ⟨_, _, _, V₀, X₀, t, ht, tc, _, _, _, hV₀, _⟩ := data n (hU.input_mem_of_pairMember hn)
    obtain ⟨_, _, _, V₁, X₁, s, hs, sc, _, _, _, hV₁, _⟩ := data m (hU.input_mem_of_pairMember hm)
    exact hU.1.2 n V₀ V hV₀ hn ▸ hU.1.2 m V₁ W hV₁ hm ▸ (relation n m t s V₀ X₀ V₁ X₁ h ht hs tc sc).1
  have dis n m V W (h : M.mem n m) (hn : M.PairMember I n V D) (hm : M.PairMember I m W D) :
      ∀ x, M.mem x V → ¬ M.mem x W := by
    obtain ⟨_, _, _, V₀, X₀, t, ht, tc, _, _, _, _, hX₀⟩ := data n (hD.input_mem_of_pairMember hn)
    obtain ⟨_, _, _, V₁, X₁, s, hs, sc, _, _, _, _, hX₁⟩ := data m (hD.input_mem_of_pairMember hm)
    exact hD.1.2 n X₀ V hX₀ hn ▸ hD.1.2 m X₁ W hX₁ hm ▸ (relation n m t s V₀ X₀ V₁ X₁ h ht hs tc sc).2
  have finite n W (h : M.PairMember I n W D) : Finite_d I ω W := by
    obtain ⟨i, _, F, _, W', _, _, _, _, hiF, hF, _, hW⟩ := data n (hD.input_mem_of_pairMember h)
    exact ZF.finite_subset_l I z (hf i F hiF).2.1 (fun x hx => (hF x).mpr (Or.inr (hD.1.2 n W W' h hW ▸ hx)))
  let φ : BinarySchema 1 := {code := closedₛ (tp_decomp_index_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => B, fun _ => B⟩
  have ridx n i : φ.denote ρ n i ↔ Tp_decomp_index_d I B n i := readₛ tp_decomp_index_sat_l I _ _ _ _
  obtain ⟨J, hJ, hindex⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ (source := ω) (target := ω) (by
    intro n hn
    obtain ⟨i, D, _, _, _, _, _, _, h, _, _, _, _⟩ := data n hn
    exact ⟨i, (ridx n i).mpr ⟨D, h⟩⟩) (by
    intro n _ i j hi hj
    obtain ⟨_, s, hns, hs⟩ := (ridx n i).mp hi
    obtain ⟨_, t, hnt, ht⟩ := (ridx n j).mp hj
    exact (I.injective hs (hB.1.2 n t s hnt hns ▸ ht)).1) (by
    intro n i hn hi
    obtain ⟨D, h⟩ := (ridx n i).mp hi
    obtain ⟨j, E, _, _, _, _, _, _, hj, hjC, _, _, _⟩ := data n hn
    obtain ⟨s, hns, hs⟩ := h
    obtain ⟨t, hnt, ht⟩ := hj
    exact (I.injective hs (hB.1.2 n t s hnt hns ▸ ht)).1.symm ▸ hC.input_mem_of_pairMember hjC)
  have injective : M.IsSetInjective I J := by
    intro n m i hn' hm'
    have hn := hJ.input_mem_of_pairMember hn'
    have hm := hJ.input_mem_of_pairMember hm'
    obtain ⟨E, hn'⟩ := (ridx n i).mp ((hindex n i).mp hn').2
    obtain ⟨D, hm'⟩ := (ridx m i).mp ((hindex m i).mp hm').2
    exact (o.compare_eq_l z.1 hn hm).elim id (fun h => (h.elim
      (fun h => KP.mem_irrefl_d K i (incr n i E m i D h hn' hm'))
      (fun h => KP.mem_irrefl_d K i (incr m i D n i E h hm' hn'))).elim)
  have index_mono n m i j (h : M.mem n m) (hi : M.PairMember I n i J) (hj' : M.PairMember I m j J) : M.mem i j := by
    obtain ⟨E, he⟩ := (ridx n i).mp ((hindex n i).mp hi).2
    obtain ⟨F, hf⟩ := (ridx m j).mp ((hindex m j).mp hj').2
    balance [incr]
  have above k (hk : M.mem k ω) : ∃ n i, M.PairMember I n i J ∧ M.mem k i := Classical.byContradiction fun h => by
    obtain ⟨s, hs, hsω⟩ := hω.1.2 k hk
    apply ZF.omega_not_le_finite_l I z hω s hsω
    refine ⟨J, ⟨hJ.1, hJ.2.1, fun n hn => ?_⟩, injective⟩
    obtain ⟨i, hi, hni⟩ := hJ.2.2 n hn
    refine ⟨i, (hs i).mpr ?_, hni⟩
    exact (o.compare_eq_l z.1 hi hk).elim (fun e => Or.inr (fun _ => e ▸ Iff.rfl))
      (fun he => Or.inl (he.resolve_right (fun he => h ⟨n, i, hni, he⟩)))
  obtain ⟨R₀, hr⟩ := ZF.exists_range_of_setFunction z I hU.1 hU.2.1
  obtain ⟨Y, hY⟩ := KP.exists_union K R₀
  obtain ⟨L, hl, hYL, hL⟩ := tp_closure_l z hτ (E := Y) (fun x hx => by
    obtain ⟨V, hv, hx⟩ := (hY x).mp hx
    exact (hΨ.1 x).mpr (Or.inl ((hP V).mp (((hr V).mp hv).elim
      (fun n h => hU.output_mem_of_pairMember h)) x hx)))
  let ψ : UnarySchema 1 := {code := closedₛ (tp_nonempty_at_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let η : Env M 1 := ⟨fun _ => D, fun _ => D⟩
  obtain ⟨E, hE⟩ := ZF.separation_exists_d z ψ η ω
  have pos i : M.mem i E ↔ M.mem i ω ∧ Tp_nonempty_at_d I D i :=
    (hE i).trans (and_congr_right fun _ => by exact readₛ tp_nonempty_at_sat_l I _ _ _)
  have subE : M.MemberSubset E ω := fun i hi => ((pos i).mp hi).1
  obtain ⟨N, hN, acc⟩ : ∃ N, Tp_closed_d X τ N ∧ Vt_basic_acc_d I ω τ D N := by
    classical
    by_cases hfin : Finite_d I ω E
    · obtain ⟨b, hb, ht⟩ := (fe_fin_iff_bound_l I z hω subE).mp hfin
      obtain ⟨O, ho⟩ := KP.exists_empty K
      refine ⟨O, ⟨fun x hx => (ho x hx).elim, X, hτ.2.1, fun x => ⟨fun h => ⟨h, ho x⟩, And.left⟩⟩, ?_⟩
      intro V _ G _ _ h k hk
      obtain ⟨i, hi, hki, hbi⟩ := nat_gt_l K hω hk hb
      obtain ⟨W, _, hiW⟩ := hD.2.2 i hi
      have emp x hx : False := o.wellOrder.linear.irrefl i hi ((o.mem hi).transitive b hbi i
        (ht i ((pos i).mpr ⟨hi, W, hiW, x, hx, hx⟩)))
      exact ⟨i, hi, hki, W, hiW, fun x hx => (emp x hx).elim, fun U hu =>
        ((h.2 U hu).elim (fun x hx => ho x hx.1)).elim⟩
    · have co : M.IsCofinalSubset E ω := by
        rcases Structure.bounded_or_cofinalSubset z (hω.isLimitOrdinal K) subE with h | h
        · obtain ⟨_, _, b, hb, hbE⟩ := h
          obtain ⟨c, hc, hcω⟩ := hω.1.2 b hb
          exact (hfin ⟨c, hcω, ZF.exists_inclusionInjection z I (fun x hx => (hc x).mpr
            ((hbE x hx).elim (fun e => Or.inr (fun _ => e ▸ Iff.rfl)) Or.inl))⟩).elim
        · exact h
      obtain ⟨e, _, heω⟩ := hω.1.1
      obtain ⟨a, ha, _⟩ := (co.2.2 e).mp heω
      obtain ⟨e, he, hec, _⟩ := ZF.cc_strict_cofinal_from_l I z hω co (ZF.exists_inclusionInjection z I subE) ha
      have ef : M.IsSetFunctionFromTo I e ω ω := ⟨he.1, he.2.1, fun i hi =>
        (he.2.2 i hi).imp fun j h => ⟨subE j h.1, h.2⟩⟩
      obtain ⟨D', hD', comp⟩ := ZF.exists_compositionFunction z I ef hD
      have block : Bl_seq_d I ω P D' := by
        refine ⟨hD', ?_, ?_⟩
        · intro i W h
          obtain ⟨_, j, hij, hjW⟩ := (comp i W).mp h
          obtain ⟨V, hjV, he⟩ := ((pos j).mp (he.output_mem_of_pairMember hij)).2
          exact ⟨(hP W).mp (hD.output_mem_of_pairMember hjW), finite j W hjW, hD.1.2 j V W hjV hjW ▸ he⟩
        · intro i j V W hi hj ne x hx hw
          obtain ⟨hiω, n, hin, hnV⟩ := (comp i V).mp hi
          obtain ⟨hjω, m, hjm, hmW⟩ := (comp j W).mp hj
          rcases o.compare_eq_l z.1 hiω hjω with h | h | h
          · exact ne h
          · balance [dis, hec.isIncreasing.2]
          · exact dis m n W V (hec.isIncreasing.2 j hjω i hiω h m n hjm hin) hmW hnV x hw hx
      obtain ⟨N, hn, h⟩ := blocks D' block
      have hacc := (vt_acc_iff_basic_l I z hσ (psi_block_mem_l I z hA hΨ hH block) hn).mp h
      refine ⟨N, ((hH N).mp hn).1, fun O ho G hg hG test k hk => ?_⟩
      obtain ⟨T, hT, hcov⟩ := hec.isLimit.2.2
      obtain ⟨j, hj, hkj⟩ := (hcov k).mp hk
      obtain ⟨i, hij⟩ := (hT j).mp hj
      obtain ⟨n, hn, hin, W, hnW, hW⟩ := hacc O ho G hg hG test i (ef.input_mem_of_pairMember hij)
      obtain ⟨_, m, hnm, hmW⟩ := (comp n W).mp hnW
      have hjm := hec.isIncreasing.2 i (ef.input_mem_of_pairMember hij) n hn hin j m hij hnm
      exact ⟨m, ef.output_mem_of_pairMember hnm, (o.mem (ef.output_mem_of_pairMember hnm)).transitive j hjm k hkj, W, hmW, hW⟩
  obtain ⟨M₀, hM₀⟩ := KP.exists_unionOfTwo K L N
  have hclosed := tp_closed_union_l hτ hl hN hM₀
  have ne : ∃ x, M.mem x M₀ := Classical.byContradiction fun h => by
    obtain ⟨e, he⟩ := KP.exists_empty K
    obtain ⟨O, hO⟩ := KP.exists_empty K
    have ho : M.mem O τ := by
      obtain ⟨V, hV, hv⟩ := hτ.2.2.1
      exact (z.1.eq_of_same_members V O (fun x => iff_of_false (hV x) (hO x))) ▸ hv
    have test : Vt_test_d O e N := ⟨fun x hx => (h ⟨x, (hM₀ x).mpr (Or.inr hx)⟩).elim, fun x hx => (he x hx).elim⟩
    obtain ⟨k, _, hk⟩ := hω.1.1
    obtain ⟨n, hn, _, W, hnW, t⟩ := acc O ho e (ZF.finite_empty_l I z hω he) (fun x hx => (he x hx).elim) test k hk
    obtain ⟨i, _, F, V, W', _, _, _, _, hiF, hF, hnV, hnW'⟩ := data n hn
    obtain ⟨x, hx⟩ := (hf i F hiF).2.2
    rcases (hF x).mp hx with hx | hx
    · exact h ⟨x, (hM₀ x).mpr (Or.inl (hYL x ((hY x).mpr ⟨V, (hr V).mpr ⟨n, hnV⟩, hx⟩)))⟩
    · exact hO x (t.1 x (hD.1.2 n W' W hnW' hnW ▸ hx))
  have hM : M.mem M₀ H := (hH M₀).mpr ⟨hclosed, ne.imp (fun _ h => ⟨h, h⟩)⟩
  have block i F (h : M.PairMember I i F C) : M.mem F H :=
    (hH F).mpr ⟨psi_closed_finite_l I z hA hΨ (hf i F h).1 (hf i F h).2.1,
      (hf i F h).2.2.imp (fun _ h => ⟨h, h⟩)⟩
  refine ⟨M₀, hM, (vt_acc_iff_basic_l I z hσ block hM).mpr ?_⟩
  intro O ho G hg hG t k hk
  let θ : UnarySchema 1 := {code := closedₛ (.existsE (.conj (.mem .newest (.bound 2)) (.mem .newest (.bound 1))))}
  let θ' : UnarySchema 1 := {code := closedₛ (.neg θ.code.erase)}
  let ξ : Env M 1 := ⟨fun _ => L, fun _ => L⟩
  obtain ⟨G₁, h₁⟩ := ZF.separation_exists_d z θ ξ G
  have r V : θ.denote ξ V ↔ ∃ x, M.mem x L ∧ M.mem x V := by
    simp only [θ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff]
    rfl
  obtain ⟨G₂, h₂⟩ := ZF.separation_exists_d z θ' ξ G
  have r' V : θ'.denote ξ V ↔ ¬ ∃ x, M.mem x L ∧ M.mem x V := by
    simp only [θ', schema_eval, Formula.satisfies_neg_iff]
    exact not_congr (r V)
  obtain ⟨b, hb, hits⟩ := tp_event_hits_l I z hω (ZF.finite_subset_l I z hg (fun V h => ((h₁ V).mp h).1)) (C := U) (by
    intro V hv
    obtain ⟨h, h'⟩ := (h₁ V).mp hv
    obtain ⟨x, hx, hxV⟩ := (r V).mp h'
    obtain ⟨y, hy, hyV⟩ := ((hL x).mp hx).2 V (hG V h) hxV
    obtain ⟨W, hW, hyW⟩ := (hY y).mp hy
    obtain ⟨i, hiW⟩ := (hr W).mp hW
    exact ⟨i, hU.input_mem_of_pairMember hiW, fun n hn hin => by
      obtain ⟨W', _, hnW'⟩ := hU.2.2 n hn
      exact ⟨W', hnW', y, mono i n W W' hin hiW hnW' y hyW, hyV⟩⟩)
  obtain ⟨n, i, hni, hki⟩ := above k hk
  obtain ⟨j, hj, hb', hn'⟩ := nat_gt_l K hω hb (hJ.input_mem_of_pairMember hni)
  obtain ⟨m, hm, hjm, W, hmW, hWt⟩ := acc O ho G₂ (ZF.finite_subset_l I z hg (fun V hv => ((h₂ V).mp hv).1))
    (fun V hv => hG V ((h₂ V).mp hv).1) ⟨fun x hx => t.1 x ((hM₀ x).mpr (Or.inr hx)), fun V hv => by
      obtain ⟨x, hx, hxV⟩ := t.2 V ((h₂ V).mp hv).1
      exact ⟨x, ((hM₀ x).mp hx).resolve_left (fun h => (r' V).mp ((h₂ V).mp hv).2 ⟨x, h, hxV⟩), hxV⟩⟩ j hj
  obtain ⟨ℓ, J₀, F, V, W', _, _, _, hℓ, hℓF, hF, hmV, hmW'⟩ := data m hm
  have hmℓ := (hindex m ℓ).mpr ⟨hm, (ridx m ℓ).mpr ⟨J₀, hℓ⟩⟩
  have hnm := (o.mem hm).transitive j hjm n hn'
  have hkℓ := (o.mem (hJ.output_mem_of_pairMember hmℓ)).transitive i (index_mono n m i ℓ hnm hni hmℓ) k hki
  have eq := hD.1.2 m W' W hmW' hmW
  subst W'
  refine ⟨ℓ, hJ.output_mem_of_pairMember hmℓ, hkℓ, F, hℓF, fun x hx => ((hF x).mp hx).elim
    (fun hv => t.1 x ((hM₀ x).mpr (Or.inl (hYL x ((hY x).mpr ⟨V, (hr V).mpr ⟨m, hmV⟩, hv⟩)))))
    (hWt.1 x), fun V' hv => ?_⟩
  classical
  by_cases h : ∃ x, M.mem x L ∧ M.mem x V'
  · obtain ⟨V₀, hmV₀, x, hx, hxV⟩ := hits m hm ((o.mem hm).transitive j hjm b hb') V'
      ((h₁ V').mpr ⟨hv, (r V').mpr h⟩)
    exact ⟨x, (hF x).mpr (Or.inl (hU.1.2 m V₀ V hmV₀ hmV ▸ hx)), hxV⟩
  · obtain ⟨x, hx, hxV⟩ := hWt.2 V' ((h₂ V').mpr ⟨hv, (r' V').mpr h⟩)
    exact ⟨x, (hF x).mpr (Or.inr hx), hxV⟩

end YesMetaZFC.SetTheory.Topology
