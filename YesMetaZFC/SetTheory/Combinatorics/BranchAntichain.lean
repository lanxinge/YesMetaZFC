import YesMetaZFC.SetTheory.Combinatorics.TreeRecursion
import YesMetaZFC.SetTheory.Descriptive.Coding.Prefix
import YesMetaZFC.SetTheory.Card.Arithmetic.PowerSet

/-! # 有限分叉在分裂数高度产生的极限反链 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Tr_path_node_d / tr_path_node_m (S J b t) in M using I :=
  ⟪∃ s ∈ S, s ⊆ b ∧ Formula.satisfies_orderedPairMem_iff(s, t, J)⟫

private set_predicate Tr_path_at_d / tr_path_at_m (D J b n t) in M using I :=
  ⟪∃ s, Formula.satisfies_isFunctionFromTo_iff(s, n, D) ∧ Formula.satisfies_isRestriction_iff(s, b, n) ∧
    Formula.satisfies_orderedPairMem_iff(s, t, J)⟫

private set_predicate Tr_path_end_d / tr_path_end_m (S J b U) in M using I :=
  ⟪∀ p, p ∈ U ↔ ∃ t, Tr_path_node_d(S, J, b, t) ∧ p ∈ t⟫

/-- 保持前缀与不可比较性的有限层映射，在分裂数高度延伸为全分支的反链。 -/
theorem tr_branch_antichain_l (Z : M.Models ZFC) {ω P κ D E S B T J} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hκ : M.IsCardinal I κ) (hSplit : Sp_s_d I ω P κ)
    (hS : Fseq_space_d I ω D S) (hB : M.IsFunctionSpace I B ω D)
    (hT : ∀ t, M.mem t T ↔ Tr_node_d I κ E t) (hJ : M.IsSetFunctionFromTo I J S T)
    (mono : ∀ s t u v, M.PairMember I s u J → M.PairMember I t v J → M.MemberSubset s t → M.MemberSubset u v)
    (inc : ∀ s t u v, M.PairMember I s u J → M.PairMember I t v J →
      (¬ M.MemberSubset s t) → (¬ M.MemberSubset t s) → ¬ M.MemberSubset u v ∧ ¬ M.MemberSubset v u) :
    ∃ A, Tr_antichain_d A ∧ M.MemberSubset A T ∧ M.Equinumerous I B A := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let o := hω.isOrdinal K
  have node {s u} (h : M.PairMember I s u J) := (hT u).mp (hJ.output_mem_of_pairMember h)
  have endpoint b (hb : M.mem b B) : ∃ U, M.mem U T ∧ Tr_path_end_d I S J b U := by
    have bf := (hB b).mp hb
    let φ : UnarySchema 3 := {code := closedₛ (tr_path_node_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
    let ρ := ((⟨fun _ => S, fun _ => S⟩ : Env M 1).push J).push b
    obtain ⟨C, hC⟩ := ZF.separation_exists_d z φ ρ T
    have mem t : M.mem t C ↔ Tr_path_node_d I S J b t := by
      have sat : φ.denote ρ t ↔ Tr_path_node_d I S J b t := readₛ tr_path_node_sat_l I _ _ _ _ _
      exact (hC t).trans ⟨fun h => sat.mp h.2, fun ⟨s, hs, hsb, h⟩ =>
        ⟨hJ.output_mem_of_pairMember h, sat.mpr ⟨s, hs, hsb, h⟩⟩⟩
    have chain : Tr_chain_d C := by
      intro u hu v hv
      obtain ⟨s, hs, hsb, hsu⟩ := (mem u).mp hu
      obtain ⟨t, ht, htb, htv⟩ := (mem v).mp hv
      obtain ⟨n, hn, sf⟩ := (hS s).mp hs
      obtain ⟨m, hm, tf⟩ := (hS t).mp ht
      have sr := (ds_restrict_iff_l I sf bf.1).mpr hsb
      have tr := (ds_restrict_iff_l I tf bf.1).mpr htb
      rcases o.compare_eq_l z.1 hn hm with e | h | h
      · subst m
        exact Or.inl (mono s t u v hsu htv (ds_prefix_mono_l I sf tf.1 sr tr (fun _ h => h)))
      · exact Or.inl (mono s t u v hsu htv (ds_prefix_mono_l I sf tf.1 sr tr ((o.mem hm).transitive n h)))
      · exact Or.inr (mono t s v u htv hsu (ds_prefix_mono_l I tf sf.1 tr sr ((o.mem hn).transitive m h)))
    let ψ : BinarySchema 3 := {code := closedₛ (tr_path_at_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
    let η := ((⟨fun _ => D, fun _ => D⟩ : Env M 1).push J).push b
    have read n t : ψ.denote η n t ↔ Tr_path_at_d I D J b n t := readₛ tr_path_at_sat_l I z.1 _ _ _ _ _ _
    obtain ⟨g, hg, hspec⟩ := ZF.exists_setFunctionFromTo_of_denote z I ψ η (source := ω) (target := C) (by
      intro n hn
      obtain ⟨s, sf, sr, _⟩ := ds_prefix_l I z hω bf hn
      obtain ⟨t, _, ht⟩ := hJ.2.2 s ((hS s).mpr ⟨n, hn, sf⟩)
      exact ⟨t, (read n t).mpr ⟨s, sf, sr, ht⟩⟩) (by
      intro n _ u v hu hv
      obtain ⟨s, _, sr, hu⟩ := (read n u).mp hu
      obtain ⟨t, _, tr, hv⟩ := (read n v).mp hv
      have e := sr.eq z.1 tr
      subst t
      exact hJ.1.2 s u v hu hv) (by
      intro n u hn hu
      obtain ⟨s, sf, sr, hu⟩ := (read n u).mp hu
      exact (mem u).mpr ⟨s, (hS s).mpr ⟨n, hn, sf⟩, (ds_restrict_iff_l I sf bf.1).mp sr, hu⟩)
    have onto : M.IsSetSurjectiveOnto I g ω C := fun u hu => by
      obtain ⟨s, hs, hsb, hsu⟩ := (mem u).mp hu
      obtain ⟨n, hn, sf⟩ := (hS s).mp hs
      exact ⟨n, hn, (hspec n u).mpr ⟨hn, (read n u).mpr ⟨s, sf, (ds_restrict_iff_l I sf bf.1).mpr hsb, hsu⟩⟩⟩
    obtain ⟨U, hU, hu⟩ := tr_s_countable_union_l I Z hω hP hκ hSplit chain
      (ZF.ordinal_image_bound_l I z o (ZF.exists_inclusionInjection z I (fun _ h => h)) hg onto)
      (fun t ht' => (hT t).mp ((hC t).mp ht').1)
    exact ⟨U, (hT U).mpr hu, fun p => (hU p).trans (exists_congr fun t => and_congr_left fun _ => mem t)⟩
  have reflect {b c U V} (hb : M.mem b B) (hc : M.mem c B) (hv : M.mem V T)
      (hU : Tr_path_end_d I S J b U) (hV : Tr_path_end_d I S J c V)
      (hUV : M.MemberSubset U V) : b = c := by
    classical
    by_cases ne : b = c
    · exact ne
    · exfalso
      have bf := (hB b).mp hb
      have cf := (hB c).mp hc
      obtain ⟨i, x, y, hi, hx, hy, hxy⟩ := ds_differ_l I z.1 bf cf ne
      obtain ⟨n, hn, hnω⟩ := hω.1.2 i hi
      obtain ⟨s, sf, sr, _⟩ := ds_prefix_l I z hω bf hnω
      obtain ⟨t, tf, tr, _⟩ := ds_prefix_l I z hω cf hnω
      obtain ⟨u, _, hu⟩ := hJ.2.2 s ((hS s).mpr ⟨n, hnω, sf⟩)
      obtain ⟨v, _, hv'⟩ := hJ.2.2 t ((hS t).mpr ⟨n, hnω, tf⟩)
      have d : Tr_diff_d I s t i := ⟨x, y, (sr.2 i x).mpr ⟨hn.predecessor_mem, hx⟩,
        (tr.2 i y).mpr ⟨hn.predecessor_mem, hy⟩, hxy⟩
      obtain ⟨h₁, h₂⟩ := tr_diff_incomp_l I sf.1 tf.1 d
      obtain ⟨a, ha, uf⟩ := node hu
      obtain ⟨b, hb, vf⟩ := node hv'
      obtain ⟨j, _, _, d, _⟩ := tr_first_diff_l I z (hκ.1.mem ha) (hκ.1.mem hb) uf vf
        (inc s t u v hu hv' h₁ h₂).1 (inc s t u v hu hv' h₁ h₂).2
      obtain ⟨p, q, ⟨r, hr, hr'⟩, ⟨w, hw, hw'⟩, hpq⟩ := d
      obtain ⟨_, _, vf'⟩ := (hT V).mp hv
      have rV := hUV r ((hU r).mpr ⟨u, ⟨s, (hS s).mpr ⟨n, hnω, sf⟩, (ds_restrict_iff_l I sf bf.1).mp sr, hu⟩, hr'⟩)
      have wV := (hV w).mpr ⟨v, ⟨t, (hS t).mpr ⟨n, hnω, tf⟩, (ds_restrict_iff_l I tf cf.1).mp tr, hv'⟩, hw'⟩
      exact hpq (vf'.1.2 j p q ⟨r, hr, rV⟩ ⟨w, hw, wV⟩)
  let φ : BinarySchema 2 := {code := closedₛ (tr_path_end_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => S, fun _ => S⟩ : Env M 1).push J
  have read b U : φ.denote ρ b U ↔ Tr_path_end_d I S J b U := readₛ tr_path_end_sat_l I _ _ _ _ _
  obtain ⟨A, hr⟩ := ZF.exists_functionalImageOn z φ ρ B (fun b hb =>
    (endpoint b hb).imp (fun U h => (read b U).mpr h.2)) (by
      intro b _ U V hu hv
      exact z.1.eq_of_same_members U V (fun p => (((read b U).mp hu) p).trans (((read b V).mp hv) p).symm))
  have end_mem {b U} (hb : M.mem b B) (h : φ.denote ρ b U) : M.mem U T := by
    obtain ⟨V, hv, hV⟩ := endpoint b hb
    exact (z.1.eq_of_same_members V U (fun p => (hV p).trans (((read b U).mp h) p).symm)) ▸ hv
  have hAT : M.MemberSubset A T := fun U h => ((hr U).mp h).elim fun b h => end_mem h.1 h.2
  obtain ⟨G, hG, h⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ (source := B) (target := A)
    (fun b hb => (endpoint b hb).imp (fun U h => (read b U).mpr h.2)) (by
      intro b _ U V hu hv
      exact z.1.eq_of_same_members U V (fun p => (((read b U).mp hu) p).trans (((read b V).mp hv) p).symm))
    (fun b U hb h => (hr U).mpr ⟨b, hb, h⟩)
  refine ⟨A, ?_, hAT, G, ⟨hG, ?_⟩, ?_⟩
  · intro U hu V hv sub
    obtain ⟨b, hb, hU⟩ := (hr U).mp hu
    obtain ⟨c, hc, hV⟩ := (hr V).mp hv
    have e := reflect hb hc (hAT V hv) ((read b U).mp hU) ((read c V).mp hV) sub
    subst c
    exact z.1.eq_of_same_members U V (fun p => (((read b U).mp hU) p).trans (((read b V).mp hV) p).symm)
  · intro b c U hb hc
    exact reflect (hG.input_mem_of_pairMember hb) (hG.input_mem_of_pairMember hc)
      (hAT U (hG.output_mem_of_pairMember hc)) ((read b U).mp ((h b U).mp hb).2)
      ((read c U).mp ((h c U).mp hc).2) (fun _ h => h)
  · intro U hU
    obtain ⟨b, hb, hu⟩ := (hr U).mp hU
    exact ⟨b, hb, (h b U).mpr ⟨hb, hu⟩⟩

/-- 二元分叉的极限反链有连续统大小，较小的链覆盖无法用尽其节点。 -/
theorem tr_binary_fresh_l (Z : M.Models ZFC) {ω P κ D E S B T J U μ Q H} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hκ : M.IsCardinal I κ) (hs : Sp_s_d I ω P κ)
    (hD : M.IsOrdinalTwo D) (hS : Fseq_space_d I ω D S) (hB : M.IsFunctionSpace I B ω D)
    (hT : ∀ t, M.mem t T ↔ Tr_node_d I κ E t) (hJ : M.IsSetFunctionFromTo I J S T)
    (mono : ∀ s t u v, M.PairMember I s u J → M.PairMember I t v J → M.MemberSubset s t → M.MemberSubset u v)
    (inc : ∀ s t u v, M.PairMember I s u J → M.PairMember I t v J →
      (¬ M.MemberSubset s t) → (¬ M.MemberSubset t s) → ¬ M.MemberSubset u v ∧ ¬ M.MemberSubset v u)
    (hμ : M.IsOrdinal μ) (hH : M.IsSetFunctionFromTo I H μ Q) (small : ¬ M.CardinalLessOrEqual I P μ)
    (hc : ∀ i C, M.PairMember I i C H → Tr_chain_d C)
    (cover : ∀ s, M.mem s U → ∃ i, Tr_index_d I H s i) : ∃ s, M.mem s T ∧ ¬ M.mem s U := by
  let z := ZFC.models_zf_l Z
  obtain ⟨A, hA, hAT, eq⟩ := tr_branch_antichain_l I Z hω hP hκ hs hS hB hT hJ mono inc
  obtain ⟨a, b, hab, h⟩ := ds_two_l Z.1 hD
  have hPA := (ZF.equinumerous_powerSet_functionSpace z I hP h hab hB).trans z I eq
  have hsize : ¬ M.CardinalLessOrEqual I A μ := fun ⟨g, hg⟩ => by
    obtain ⟨f, hf⟩ := hPA
    exact small (ZF.exists_compositionInjection z I hf.1 hg)
  obtain ⟨s, hs, hu⟩ := tr_fresh_l I z hμ hH hA hsize hc cover
  exact ⟨s, hAT s hs, hu⟩

end YesMetaZFC.SetTheory.Combinatorics
