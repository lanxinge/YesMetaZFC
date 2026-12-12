import YesMetaZFC.SetTheory.Combinatorics.Splitting
import YesMetaZFC.SetTheory.Combinatorics.Pseudointersection
import YesMetaZFC.SetTheory.IndexedChoice
import YesMetaZFC.SetTheory.RelationChain
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.Combinatorics.CofinalCover

/-! # 可数轮未分裂选择 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Sp_state_d / sp_state_m (ω X) in M using I :=
  ⟪¬ finite_sat_l(ω, X)⟫

private set_predicate Sp_step_d / sp_step_m (ω C i X Y) in M using I :=
  ⟪Y ⊆ X ∧ ∀ B, Formula.satisfies_orderedPairMem_iff(i, B, C) →
    ∀ A ∈ B, ¬ Sp_split_d(ω, Y, A)⟫

theorem sp_unsplit_mono_l (Z : M.Models ZF) {ω X Y A} (hω : M.IsOmega ω)
    (hs : Fe_subset_d I ω X Y) (hn : ¬ Sp_split_d I ω Y A) : ¬ Sp_split_d I ω X A := by
  classical
  intro h
  by_cases ho : Fe_orth_d I ω Y A
  · obtain ⟨F, hF, hf⟩ := hs
    obtain ⟨G, hG, hg⟩ := ho
    obtain ⟨U, hu⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) F G
    exact h.1 ⟨U, ZF.finite_union_l I Z hω hF hG hu, fun x hx ha =>
      (hu x).mpr ((hf x hx).elim (fun hy => Or.inr (hg x hy ha)) Or.inl)⟩
  · have ht : Fe_subset_d I ω Y A := Classical.byContradiction (fun h => hn ⟨ho, h⟩)
    balance [h.2, fe_subset_trans_l]

set_predicate Sp_avoid_d / sp_avoid_m (ω F) in M using I :=
  ⟪∀ X, ¬ finite_sat_l(ω, X) → ∃ Y, Y ⊆ X ∧ ¬ finite_sat_l(ω, Y) ∧
    ∀ A ∈ F, ¬ Sp_split_d(ω, Y, A)⟫

/-- 内部有限族可用逐次二分避开，归纳作用于模型内有限性。 -/
theorem sp_finite_unsplit_on_l (Z : M.Models ZF) {ω F} (hω : M.IsOmega ω)
    (hF : Finite_d I ω F) : Sp_avoid_d I ω F := by
  let K := ZF.modelsKP Z
  let φ : UnarySchema 1 := {code := closedₛ (sp_avoid_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have read F : φ.denote ρ F ↔ Sp_avoid_d I ω F := readₛ sp_avoid_sat_l I Z.1 _ _ _
  apply (read F).mp (ZF.finite_ind_l I Z hω φ ρ ?_ ?_ F hF)
  · intro O ho
    exact (read O).mpr (fun X hx => ⟨X, fun _ h => h, hx, fun A h => (ho A h).elim⟩)
  · intro B A C _ ih hC
    apply (read C).mpr
    intro X hx
    obtain ⟨Y, hYX, hy, hY⟩ := (read B).mp ih X hx
    obtain ⟨D, hD⟩ := KP.intersection_exists_d K Y A
    obtain ⟨E, hE⟩ := KP.difference_exists_d K A Y
    obtain ⟨O, ho⟩ := KP.exists_empty K
    have ho' := ZF.finite_empty_l I Z hω ho
    have lift T (hT : M.MemberSubset T Y) (ht : ¬ Finite_d I ω T) (hn : ¬ Sp_split_d I ω T A) :
        ∃ U, M.MemberSubset U X ∧ ¬ Finite_d I ω U ∧ ∀ a, M.mem a C → ¬ Sp_split_d I ω U a :=
      ⟨T, fun x hx => hYX x (hT x hx), ht, fun a ha => ((hC a).mp ha).elim
        (fun ha => sp_unsplit_mono_l I Z hω ⟨O, ho', fun x hx => Or.inl (hT x hx)⟩ (hY a ha))
        (fun e => e.symm ▸ hn)⟩
    classical
    by_cases hd : Finite_d I ω D
    · apply lift E (fun x hx => ((hE x).mp hx).1) ?_ (fun h =>
        h.1 ⟨O, ho', fun x hx ha => (((hE x).mp hx).2 ha).elim⟩)
      intro he
      exact hy (ZF.finite_union_l I Z hω hd he (fun x => ⟨fun hx =>
        (Classical.em (M.mem x A)).imp (fun ha => (hD x).mpr ⟨hx, ha⟩) (fun ha => (hE x).mpr ⟨hx, ha⟩),
        fun h => h.elim (fun hx => ((hD x).mp hx).1) (fun hx => ((hE x).mp hx).1)⟩))
    · exact lift D (fun x hx => ((hD x).mp hx).1) hd (fun h =>
        h.2 ⟨O, ho', fun x hx => Or.inl ((hD x).mp hx).2⟩)

/-- 将每轮的局部未分裂选择沿 ω 递归，再取共同伪交。 -/
theorem sp_fusion_l (Z : M.Models ZFC) {ω P Q C} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hC : M.IsSetFunctionFromTo I C ω Q)
    (step : ∀ i B, M.PairMember I i B C → ∀ X, M.MemberSubset X ω → ¬ Finite_d I ω X →
      ∃ Y, M.MemberSubset Y X ∧ ¬ Finite_d I ω Y ∧ ∀ A, M.mem A B → ¬ Sp_split_d I ω Y A) :
    ∃ X, M.MemberSubset X ω ∧ ¬ Finite_d I ω X ∧
      ∀ i B, M.PairMember I i B C → ∀ A, M.mem A B → ¬ Sp_split_d I ω X A := by
  let z := ZFC.models_zf_l Z
  let ψ : UnarySchema 1 := {code := closedₛ (sp_state_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  obtain ⟨P', hP'⟩ := ZF.separation_exists_d z ψ ρ P
  have state X : M.mem X P' ↔ M.MemberSubset X ω ∧ ¬ Finite_d I ω X := by
    exact (hP' X).trans (and_congr (hP X) (by exact readₛ sp_state_sat_l I Z.1 _ _ _))
  have hw : M.mem ω P' := (state ω).mpr ⟨fun _ h => h, fun ⟨n, hn, h⟩ => ZF.omega_not_le_finite_l I z hω n hn h⟩
  let φ : UnarySchema 4 := {code := closedₛ (sp_step_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let η := ρ.push C
  have sat i X Y : φ.denote ((η.push i).push X) Y ↔ Sp_step_d I ω C i X Y := readₛ sp_step_sat_l I Z.1 _ _ _ _ _ _
  obtain ⟨F, hF, _, hf⟩ := ZFC.indexed_choice_l I Z φ η hω hw (by
    intro i X hi hx
    obtain ⟨B, _, hB⟩ := hC.2.2 i hi
    obtain ⟨hX, hiX⟩ := (state X).mp hx
    obtain ⟨Y, hy, hiy, h⟩ := step i B hB X hX hiX
    exact ⟨Y, (state Y).mpr ⟨fun x hx => hX x (hy x hx), hiy⟩,
      (sat i X Y).mpr ⟨hy, fun B' hB' => hC.1.2 i B B' hB hB' ▸ h⟩⟩)
  have next i j X Y (s : M.SuccessorOf j i) (hx : M.PairMember I i X F) (hy : M.PairMember I j Y F) :=
    (sat i X Y).mp (hf i j X Y s hx hy)
  let θ : BinarySchema 0 := {code := closedₛ Formula.subset .newest (.bound 1)}
  let ξ : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  have sub x y : θ.denote ξ x y ↔ M.MemberSubset y x := readₛ Formula.satisfies_subset_iff _ _ _
  have hdec := ZF.rel_chain_l I z θ ξ hω hF (fun x y t _ _ _ hx hy =>
    (sub x t).mpr (fun a ha => (sub x y).mp hx a ((sub y t).mp hy a ha)))
    (fun i j x y s hx hy => (sub x y).mpr (next i j x y s hx hy).1)
  have f : M.IsSetFunctionFromTo I F ω P := ⟨hF.1, hF.2.1, fun i hi =>
    (hF.2.2 i hi).imp fun X h => ⟨(hP X).mpr ((state X).mp h.1).1, h.2⟩⟩
  obtain ⟨X, hX, hx, h⟩ := fe_pseudointersection_l I z hω hP f
    (fun _ Y hy => ((state Y).mp (hF.output_mem_of_pairMember hy)).2)
    (fun i j A B hi ha hb => (sub A B).mp (hdec i j A B hi ha hb))
  refine ⟨X, hX, hx, fun i B hB A hA => ?_⟩
  have hi := hC.input_mem_of_pairMember hB
  obtain ⟨j, s, hj⟩ := hω.1.2 i hi
  obtain ⟨Y, _, hY⟩ := hF.2.2 i hi
  obtain ⟨U, _, hU⟩ := hF.2.2 j hj
  exact sp_unsplit_mono_l I z hω (h j U hU) ((next i j Y U s hY hU).2 B hB A hA)

/-- 可数并中的每一项若小于分裂数，则此并仍留下共同未分裂集。 -/
theorem sp_countable_union_unsplit_l (Z : M.Models ZFC) {ω P κ Q C} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hκ : M.IsOrdinal κ) (hs : Sp_s_d I ω P κ)
    (hC : M.IsSetFunctionFromTo I C ω Q)
    (small : ∀ i B, M.PairMember I i B C → ∃ a, M.mem a κ ∧ M.CardinalLessOrEqual I B a) :
    ∃ X, M.MemberSubset X ω ∧ ¬ Finite_d I ω X ∧
      ∀ i B, M.PairMember I i B C → ∀ A, M.mem A B → ¬ Sp_split_d I ω X A :=
  sp_fusion_l I Z hω hP hC (fun i B h X hX hx => by
    obtain ⟨a, ha, hba⟩ := small i B h
    exact sp_small_unsplit_on_l I (ZFC.models_zf_l Z) hω hP hκ hs ha hba hX hx)

/-- 共尾 ω 列会把极小分裂族分解为可数个更小的族，与未分裂选择矛盾。 -/
theorem sp_s_no_omega_cofinal_l (Z : M.Models ZFC) {ω P κ} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hs : Sp_s_d I ω P κ) : ¬ M.HasCofinalOrdinalSequence I ω κ := by
  let z := ZFC.models_zf_l Z
  intro ⟨L, hL⟩
  obtain ⟨F, _, hsplit, f, hf⟩ := hs.1
  have seq := hL.isIncreasing.1.1
  have lf : M.IsSetFunctionFromTo I L ω κ := ⟨seq.2.1, seq.2.2, fun i hi =>
    ((seq.2.2 i).mp hi).imp fun a ha => ⟨hL.value_mem hi ha, ha⟩⟩
  obtain ⟨R, hR, hU⟩ := hL.isLimit.2.2
  obtain ⟨_, C, hC, small, cover⟩ := cf_cut_family_l I z lf hf (fun j hj => by
    obtain ⟨a, ha, hja⟩ := (hU j).mp hj
    obtain ⟨i, hia⟩ := (hR a).mp ha
    exact ⟨i, a, hia, hja⟩)
  obtain ⟨X, hX, hiX, unsplit⟩ := sp_countable_union_unsplit_l I Z hω hP hL.1.1 hs hC
    (fun i B h => (small i B h).2)
  obtain ⟨A, hA, h⟩ := hsplit X hX hiX
  obtain ⟨i, B, hiB, hAB⟩ := cover A hA
  balance [unsplit]

/-- 分裂数的任一共尾度见证严格大于 ω。 -/
theorem sp_s_cf_gt_omega_l (Z : M.Models ZFC) {ω P κ cf} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hs : Sp_s_d I ω P κ) (hc : M.IsCofinality I cf κ) : M.mem ω cf := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  obtain ⟨L, hL⟩ := hc.2.1
  have hlim := hL.length_isLimitOrdinal z
  rcases KP.ordinal_trichotomy_l K (hω.isOrdinal K) hlim.1 with he | he | he
  · exact (sp_s_no_omega_cofinal_l I Z hω hP hs ⟨L, he.symm ▸ hL⟩).elim
  · exact he
  · exact ((hω.isOrdinal K).wellOrder.linear.irrefl cf he (hω.subset_limitOrdinal K hlim cf he)).elim

/-- 分裂数是不可数基数。 -/
theorem sp_s_gt_omega_l (Z : M.Models ZFC) {ω P κ} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hκ : M.IsCardinal I κ) (hs : Sp_s_d I ω P κ) : M.mem ω κ := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  rcases KP.ordinal_trichotomy_l K (hω.isOrdinal K) hκ.1 with he | he | he
  · subst κ
    exact (sp_s_no_omega_cofinal_l I Z hω hP hs ((hω.isLimitOrdinal K).hasCofinalOrdinalSequence_self z I)).elim
  · exact he
  · obtain ⟨F, _, h, hsize⟩ := hs.1
    obtain ⟨Y, hy, hy', hn⟩ := sp_finite_unsplit_on_l I z hω ⟨κ, he, hsize⟩ ω
      (fun ⟨n, hn, h⟩ => ZF.omega_not_le_finite_l I z hω n hn h)
    obtain ⟨A, hA, h⟩ := h Y hy hy'
    exact (hn A hA h).elim

/-- 分裂数中的内部可数序数集有界。 -/
theorem sp_s_countable_bounded_l (Z : M.Models ZFC) {ω P κ A} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hκ : M.IsCardinal I κ) (hs : Sp_s_d I ω P κ)
    (hA : M.MemberSubset A κ) (hAc : M.CardinalLessOrEqual I A ω) : M.IsBoundedSubsetOfOrdinal A κ := by
  let z := ZFC.models_zf_l Z
  have hlim := ZF.infiniteCardinal_isLimitOrdinal z I hω (ZF.omega_cardinal_l I z hω)
    ⟨hκ, ZF.exists_inclusionInjection z I (hκ.1.transitive ω (sp_s_gt_omega_l I Z hω hP hκ hs))⟩
  rcases Structure.bounded_or_cofinalSubset z hlim hA with h | h
  · exact h
  · obtain ⟨a, ha⟩ := hlim.2.1
    obtain ⟨b, hb, _⟩ := (h.2.2 a).mp ha
    obtain ⟨L, _, hL, _⟩ := ZF.cc_strict_cofinal_from_l I z hω h hAc hb
    exact (sp_s_no_omega_cofinal_l I Z hω hP hs ⟨L, hL⟩).elim

end YesMetaZFC.SetTheory.Combinatorics
