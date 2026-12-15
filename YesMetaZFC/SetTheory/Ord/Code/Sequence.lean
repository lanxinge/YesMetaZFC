import YesMetaZFC.SetTheory.Ord.Code.Prefix
import YesMetaZFC.SetTheory.Card.FiniteSequenceRecursion
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.Tactic.Witness.Let

/-! # 全部内部有限序数列的规范编码

编码为〈长度，折叠值〉的规范序数配对。长度参与编码，故空列、重复项及不同
长度都能唯一恢复；自然数列的代码仍是自然数。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Oc_seq_d / oc_seq_m (ω F c) in M using I :=
  ⟪∃ n b, n ∈ ω ∧ Formula.satisfies_isOrdinalValuedSequence_iff(F, n) ∧ oc_fold_sat_l(F, n, b) ∧
    Oc_pair_d(n, b, c)⟫

theoremₛ oc_seq_prefix_l {F n} (h : M.IsOrdinalValuedSequence I F n) : Oc_prefix_d I n F := by
  refine ⟨h.1.2.1, fun i hi => ?_⟩
  obtain_dep ⟨a, ha⟩ := (h.1.2.2 i).mp hi
  exact ⟨a, h.2 i hi a ha, ha⟩

theoremₛ oc_seq_exists_l (hZF : M.Models ZF) {ω F n} (hn : M.mem n ω)
    (hf : M.IsOrdinalValuedSequence I F n) : ∃ c, Oc_seq_d I ω F c := by
  obtain_dep ⟨b, hb⟩ := oc_fold_exists_l I hZF hf.1.2.1 hf.1.1
  balance via [oc_pair_exists_l I hZF hf.1.1 (oc_fold_ordinal_l I hZF hb)]

theoremₛ oc_seq_unique_l (hZF) {ω F c d} (h : Oc_seq_d I ω F c) (g : Oc_seq_d I ω F d) : c = d := by
  obtain_dep ⟨n, b, _, hf, hb, hc⟩ := h
  obtain_dep ⟨m, a, _, hg, ha, hd⟩ := g
  have eq := hf.1.length_eq hZF.1 hg.1; subst m
  have eq := oc_fold_unique_l I hZF hf.1.2.1 hb ha; subst a
  balance [oc_pair_unique_l]

theoremₛ oc_seq_injective_l (hZF) {ω F G c} (hω : M.IsOmega ω)
    (h) (g : Oc_seq_d I ω G c) : F = G := by
  obtain_dep ⟨n, b, hn, hf, hb, hc⟩ := h
  obtain_dep ⟨m, a, _, hg, ha, hd⟩ := g
  obtain_dep ⟨rfl, rfl⟩ := oc_pair_injective_l I hZF hc hd
  have same := oc_fold_injective_l I hZF hω n hn F G b (oc_seq_prefix_l I hf) (oc_seq_prefix_l I hg) hb ha
  exact hf.1.2.1.1.eq_of_pairMember_iff hZF.1 hg.1.2.1.1 fun i z =>
    ⟨fun h => (same i ((hf.1.2.2 i).mpr ⟨z, h⟩) z).mp h,
      fun h => (same i ((hg.1.2.2 i).mpr ⟨z, h⟩) z).mpr h⟩

theoremₛ oc_seq_ordinal_l (hZF) {ω F c} (h) : M.IsOrdinal c := by
  obtain_dep ⟨_, _, _, _, _, hc⟩ := h
  exact (oc_pair_types_l I hZF hc).2.2

theoremₛ oc_seq_natural_l (hZF) {ω F n c} (hω)
    (hf : M.IsSetFunctionFromTo I F n ω) (h : Oc_seq_d I ω F c) : M.mem c ω := by
  obtain_dep ⟨m, b, hm, hg, hb, hc⟩ := h
  have hbω := oc_fold_natural_l I hZF hω m hm F b (oc_seq_prefix_l I hg)
    (fun _ _ _ h => hf.output_mem_of_pairMember h) hb
  balance [oc_pair_natural_l]

/-- 空参数列以内部零编码，供零参数定义直接调用。 -/
theoremₛ oc_seq_empty_l (hZF) {ω e} (he : ∀ z, ¬ M.mem z e) (heω : M.mem e ω) : Oc_seq_d I ω e e := by
  have hs := Structure.IsSequenceOfLength.empty I he
  obtain_dep ⟨b, hb⟩ := oc_fold_exists_l I hZF hs.2.1 hs.1
  have eq := hZF.1.eq_of_empty_l (oc_fold_zero_l I he hb) he
  subst b
  exact ⟨e, e, heω, ⟨hs, fun i hi => (he i hi).elim⟩, hb, oc_pair_zero_l I hZF he⟩

/-- 序数 α 的全部有限列，具有同一原公式定义的实际编码与逆解码表。 -/
theoremₛ oc_seq_tables_l (hZF) {ω a S} (hω) (ha : M.IsOrdinal a)
    (hS : Fseq_space_d I ω a S) : ∃ C E D,
      (∀ c, M.mem c C → M.IsOrdinal c) ∧ M.IsSetBijectionFromTo I E S C ∧ M.IsSetBijectionFromTo I D C S ∧
      (∀ F c, M.PairMember I F c E ↔ M.mem F S ∧ Oc_seq_d I ω F c) ∧
      (∀ c F, M.PairMember I c F D ↔ M.mem F S ∧ Oc_seq_d I ω F c) := by
  have total F (hF : M.mem F S) : ∃ c, Oc_seq_d I ω F c := by
    obtain_dep ⟨n, hn, hf⟩ := (hS F).mp hF
    exact oc_seq_exists_l I hZF hn
      ⟨⟨hω.members_areOrdinals (ZF.modelsKP hZF) n hn, hf.1, hf.2.1⟩, fun _ _ _ hz => ha.mem (hf.output_mem_of_pairMember hz)⟩
  letₛ (via [total, oc_seq_unique_l I hZF]) C := ⟪F ∈ S ↦ c | Oc_seq_d(ω, F, c)⟫ using I
  letₛ (via [total, oc_seq_unique_l I hZF]) E := ⟪F ∈ S ↦ c ∈ C | Oc_seq_d(ω, F, c)⟫ using I with hf, he
  · exact fun F c hF hc => (hC c).mpr ⟨F, hF, hc⟩
  have bij : M.IsSetBijectionFromTo I E S C := by
    refine ⟨⟨hf, fun F G c h g => oc_seq_injective_l I hZF hω
      ((he F c).mp h).2 ((he G c).mp g).2⟩, fun c hc => ?_⟩
    obtain_dep ⟨F, hF, hc⟩ := (hC c).mp hc
    exact ⟨F, hF, (he F c).mpr ⟨hF, hc⟩⟩
  obtain_dep ⟨D, hd, inv⟩ := ZF.exists_inverseBijectionWithPairs hZF I bij
  exact ⟨C, E, D, fun c hc => ((hC c).mp hc).elim fun F h => oc_seq_ordinal_l I hZF h.2,
    bij, hd, he, fun c F => (inv c F).trans (he F c)⟩

end YesMetaZFC.SetTheory
