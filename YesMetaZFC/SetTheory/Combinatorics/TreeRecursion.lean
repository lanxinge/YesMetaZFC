import YesMetaZFC.SetTheory.Combinatorics.SequenceTree
import YesMetaZFC.SetTheory.Combinatorics.SplittingFusion
import YesMetaZFC.SetTheory.Card.Cofinality.Schedule

/-! # 分裂数高度的可数极限与共尾任务列 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Tr_lengths_d / tr_lengths_m (C D a) in M using I :=
  ⟪∃ s ∈ C, Formula.satisfies_isFunctionFromTo_iff(s, a, D)⟫

/-- 分裂数高度的序列树对实际可数前缀链取并封闭。 -/
theorem tr_s_countable_union_l (Z : M.Models ZFC) {ω P κ D C} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hκ : M.IsCardinal I κ) (hs : Sp_s_d I ω P κ)
    (hc : Tr_chain_d C) (hcount : M.CardinalLessOrEqual I C ω)
    (ht : ∀ s, M.mem s C → Tr_node_d I κ D s) : ∃ U, M.IsUnionOf U C ∧ Tr_node_d I κ D U := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let ψ : UnarySchema 2 := {code := closedₛ (tr_lengths_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => C, fun _ => C⟩ : Env M 1).push D
  obtain ⟨A, hA⟩ := ZF.separation_exists_d z ψ ρ κ
  have len a : M.mem a A ↔ M.mem a κ ∧ Tr_lengths_d I C D a :=
    (hA a).trans (and_congr_right fun _ => by exact readₛ tr_lengths_sat_l I Z.1 _ _ _ _)
  let φ : BinarySchema 1 := {code := closedₛ (Formula.isDomain 𝒞 .newest (.bound 1))}
  let η : Env M 1 := ⟨fun _ => D, fun _ => D⟩
  have read s a : φ.denote η s a ↔ M.IsDomainOf I a s := readₛ Formula.satisfies_isDomain_iff I _ _ _
  obtain ⟨f, hf, hs'⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ η (source := C) (target := A)
    (fun s hs => by obtain ⟨a, _, h⟩ := ht s hs; exact ⟨a, (read s a).mpr h.2.1⟩)
    (fun s _ a b ha hb => ((read s a).mp ha).eq Z.1 ((read s b).mp hb)) (by
      intro s a hs ha
      obtain ⟨b, hb, h⟩ := ht s hs
      have he := ((read s a).mp ha).eq Z.1 h.2.1
      subst b
      exact (len a).mpr ⟨hb, s, hs, h⟩)
  have onto : M.IsSetSurjectiveOnto I f C A := fun a ha => by
    obtain ⟨_, s, hs, h⟩ := (len a).mp ha
    exact ⟨s, hs, (hs' s a).mpr ⟨hs, (read s a).mpr h.2.1⟩⟩
  have hcountA := ZF.ordinal_image_bound_l I z (hω.isOrdinal K) hcount hf onto
  obtain ⟨_, _, b, hb, hbA⟩ := sp_s_countable_bounded_l I Z hω hP hκ hs (fun a ha => ((len a).mp ha).1) hcountA
  obtain ⟨U, a, hU, _, hao, hu, da⟩ := tr_chain_union_l I z hκ.1 hc ht
  have hab : M.MemberSubset a b := by
    intro i hi
    obtain ⟨s, hs, x, hx⟩ := (da i).mp hi
    obtain ⟨d, hd, hd'⟩ := ht s hs
    have hdA := (len d).mpr ⟨hd, s, hs, hd'⟩
    have hi := hd'.input_mem_of_pairMember hx
    exact (hbA d hdA).elim (fun he => he ▸ hi) (fun he => (hκ.1.mem hb).transitive d he i hi)
  have ha : M.mem a κ := by
    rcases KP.ordinal_trichotomy_l K hao (hκ.1.mem hb) with he | he | he
    · exact he.symm ▸ hb
    · balance [hκ.1.transitive]
    · exact ((hκ.1.mem hb).wellOrder.linear.irrefl b (hab b he) (hab b he)).elim
  exact ⟨U, hU, a, ha, hu⟩

/-- 链覆盖规模严格小于反链时，反链中有一个新节点。 -/
theorem tr_fresh_l (Z : M.Models ZF) {A T κ P H} (hκ : M.IsOrdinal κ)
    (hH : M.IsSetFunctionFromTo I H κ P) (hA : Tr_antichain_d A) (hsize : ¬ M.CardinalLessOrEqual I A κ)
    (hc : ∀ i C, M.PairMember I i C H → Tr_chain_d C)
    (cover : ∀ s, M.mem s T → ∃ i, Tr_index_d I H s i) : ∃ s, M.mem s A ∧ ¬ M.mem s T :=
  Classical.byContradiction fun h => hsize (tr_chain_cover_bound_l I Z hκ hH hA hc (fun s hs =>
    cover s (Classical.byContradiction (fun ht => h ⟨s, hs, ht⟩))))

/-- 大小不超过无限基数的非空任务集可以让每项在全长上共尾出现。 -/
theorem tr_task_schedule_l (Z : M.Models ZF) {ω κ T} (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal I ω κ) (hT : M.CardinalLessOrEqual I T κ) (hne : ∃ a, M.mem a T) :
    ∃ F, M.IsSetFunctionFromTo I F κ T ∧ ∀ t β, M.mem t T → M.mem β κ →
      ∃ i, M.mem i κ ∧ M.mem β i ∧ M.PairMember I i t F := by
  obtain ⟨g, hg⟩ := hT
  obtain ⟨a, ha⟩ := hne
  obtain ⟨R, hR, h⟩ := ZF.injection_retract_l I Z hg (fun _ h => h) ha
  obtain ⟨S, hS, hr⟩ := ZF.ord_repeat_l I Z hω hκ
  obtain ⟨F, hF, hf⟩ := ZF.exists_compositionFunction Z I hS hR
  refine ⟨F, hF, fun t β ht hβ => ?_⟩
  obtain ⟨κ', hκ', hgt⟩ := hg.1.2.2 t ht
  obtain ⟨i, hi, hbi, hit⟩ := hr κ' β hκ' hβ
  exact ⟨i, hi, hbi, (hf i t).mpr ⟨hi, κ', hit, h t κ' hgt⟩⟩

end YesMetaZFC.SetTheory.Combinatorics
