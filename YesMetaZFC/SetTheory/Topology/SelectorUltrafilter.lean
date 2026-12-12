import YesMetaZFC.SetTheory.Topology.SelectorIdeal
import YesMetaZFC.SetTheory.Filter.IdealExtension

/-! # 选择器指标理想的超滤极限判据 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics Descriptive FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 下降链的每个指标集上若无正交选择器，存在自由超滤子使所有选择器遇到指定族。 -/
theorem bl_selector_ultra_l (Z : M.Models ZFC) {ω P C D L S} (hω : M.IsOmega ω)
    (hC : Bl_seq_d I ω P C) (hD : M.MemberSubset D ω)
    (linear : ∀ A, M.mem A S → ∀ B, M.mem B S → M.MemberSubset A B ∨ M.MemberSubset B A)
    (ne : ∃ A, M.mem A S)
    (hit : ∀ A, M.mem A S → M.MemberSubset A D ∧ ¬ Bl_selector_orth_d I ω C L A) :
    ∃ p, Maximal_d ω p ∧ M.mem D p ∧ M.MemberSubset S p ∧
      (∀ E, Finite_d I ω E → ¬ M.mem E p) ∧ Psi_selector_test_d I ω C p L := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨J, hj, read, fin⟩ := bl_selector_ideal_l I h hω hC hD (L := L)
  obtain ⟨p, hp, hdp, sub, avoid⟩ := fi_ideal_chain_l Z hω hD hj linear ne
    (fun A ha => ⟨(hit A ha).1, fun hj => (hit A ha).2 ((read A).mp hj).2⟩)
  have inter E (he : M.mem E p) : ∃ U, M.mem U p ∧ ∀ i, M.mem i U ↔ M.mem i E ∧ M.mem i D := by
    obtain ⟨U, hU⟩ := KP.intersection_exists_d K E D
    exact ⟨U, inter_mem_d hp.1 he hdp hU, hU⟩
  refine ⟨p, hp, hdp, sub, ?_, ?_⟩
  · intro E he hep
    obtain ⟨U, hu, hU⟩ := inter E hep
    exact avoid U (fin U (fun x hx => ((hU x).mp hx).2)
      (ZF.finite_subset_l I h he (fun x hx => ((hU x).mp hx).1))) hu
  · intro E he f W hf hW
    obtain ⟨U, hu, hU⟩ := inter E he
    obtain ⟨g, V, hg, hV, sub⟩ := bl_selector_restrict_l I h hf hW (fun i hi => ((hU i).mp hi).1)
    apply Classical.byContradiction
    intro hn
    apply avoid U _ hu
    refine (read U).mpr ⟨fun i hi => ((hU i).mp hi).2, V, ⟨g, hg, hV⟩, fun a ha => ?_⟩
    obtain ⟨B, hb, orth⟩ : Fe_orth_d I ω W a := Classical.byContradiction (fun ho => hn ⟨a, ha, ho⟩)
    exact ⟨B, hb, fun x hx => orth x (sub x hx)⟩

/-- 在超滤子指标集上有共有限迹的成员，其完整迹属于该超滤子。 -/
theorem bl_trace_positive_l (Z : M.Models ZF) {ω C D a p} (hC : ∀ i, Bl_trace_d I C a i → M.mem i ω)
    (hp : Maximal_d ω p) (free : ∀ E, Finite_d I ω E → ¬ M.mem E p)
    (hd : M.mem D p) {F} (hF : Finite_d I ω F)
    (trace : ∀ i, M.mem i D → ¬ M.mem i F → Bl_trace_d I C a i) : Psi_positive_d I C p a := by
  let K := ZF.modelsKP Z
  obtain ⟨T, hT⟩ := bl_trace_exists_l I Z ω C a
  obtain ⟨E, hE⟩ := KP.intersection_exists_d K F ω
  obtain ⟨V, hV⟩ := KP.difference_exists_d K E ω
  obtain ⟨P, hP⟩ := ZF.exists_powerSet Z ω
  have es : M.MemberSubset E ω := fun x hx => ((hE x).mp hx).2
  have vp := (maximal_decides_d K hP hp es hV).resolve_left
    (free E (ZF.finite_subset_l I Z hF (fun x hx => ((hE x).mp hx).1)))
  obtain ⟨U, hu, ud, uv⟩ := hp.1.2.2.2 D V hd vp
  exact ⟨T, hp.1.2.2.1 U T hu (fun i hi => by
    obtain ⟨hiω, hni⟩ := (hV i).mp (uv i hi)
    exact (hT i).mpr ⟨hiω, trace i (ud i hi) (fun hif => hni ((hE i).mpr ⟨hif, hiω⟩))⟩)
    (fun i hi => ((hT i).mp hi).1), fun i => (hT i).trans ⟨And.right, fun hi => ⟨hC i hi, hi⟩⟩⟩

/-- 选择器遇到的正迹子族已经足以确定整个 AD 族的超滤极限。 -/
theorem psi_selector_acc_l (Z : M.Models ZF) {ω A X τ H σ P C p F} (hω : M.IsOmega ω)
    (hA : Fe_ad_d I ω A) (hΨ : Psi_space_d I ω A X τ) (hτ : Top_d X τ)
    (hH : Vt_space_d X τ H) (hσ : ∀ U, M.mem U σ ↔ Vt_open_d I ω H τ U)
    (hC : Bl_seq_d I ω P C) (hP : M.IsPowerSetOf P ω) (hp : Maximal_d ω p)
    (free : ∀ D, Finite_d I ω D → ¬ M.mem D p) (sub : M.MemberSubset F A)
    (pos : ∀ a, M.mem a F → Psi_positive_d I C p a) (test : Psi_selector_test_d I ω C p F) :
    ∃ L, M.mem L H ∧ Tp_acc_d I ω σ C L := by
  let K := ZF.modelsKP Z
  obtain ⟨L, hL⟩ := psi_positive_set_l I Z A C p
  have testL : Psi_selector_test_d I ω C p L := by
    intro D hd f W hf hW
    obtain ⟨a, ha, orth⟩ := test D hd f W hf hW
    exact ⟨a, (hL a).mpr ⟨sub a ha, pos a ha⟩, orth⟩
  obtain ⟨hl, lim⟩ := (psi_selector_lim_iff_l I Z hω hA hΨ hτ hH hσ hC hP hp free hL).mp testL
  refine ⟨L, hl, fun U hu hlu k hk => ?_⟩
  obtain ⟨D, hd, cover⟩ := lim U hu hlu
  obtain ⟨n, nk, hn⟩ := hω.1.2 k hk
  apply Classical.byContradiction
  intro h
  have bound i (hi : M.mem i D) : M.mem i n := by
    have iw := hp.1.1 D hd i hi
    rcases (hω.isOrdinal K).compare_eq_l Z.1 iw hk with e | ik | ki
    · exact e.symm ▸ nk.predecessor_mem
    · exact (nk i).mpr (Or.inl ik)
    · exact (h ⟨i, iw, ki, cover i hi⟩).elim
  exact free D ⟨n, hn, ZF.exists_inclusionInjection Z I bound⟩ hd

end YesMetaZFC.SetTheory.Topology
