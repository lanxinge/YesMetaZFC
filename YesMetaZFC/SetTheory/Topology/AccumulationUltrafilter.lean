import YesMetaZFC.SetTheory.Topology.SelectorUltrafilter

/-! # 从序列聚点构造内部自由超滤极限 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics Descriptive FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Tp_visit_d / tp_visit_m (C U i) in M using I :=
  ⟪∃ x ∈ U, Formula.satisfies_orderedPairMem_iff(i, x, C)⟫

private set_predicate Tp_local_base_d / tp_local_base_m (ω τ C x D) in M using I :=
  ⟪∃ U ∈ τ, x ∈ U ∧ ∃ n ∈ ω, ∀ i ∈ ω, i ∉ n → Tp_visit_d(C, U, i) → i ∈ D⟫

/-- 邻域的回访指标去掉有限初段，所得滤基延拓为自由超滤子。 -/
theoremₛ tp_acc_ultra_l (Z : M.Models ZFC) {ω B τ C x} (hw : M.IsOmega ω) (top : Top_d B τ)
    (hx : M.mem x B) (acc : Tp_acc_d I ω τ C x) :
    ∃ p, Maximal_d ω p ∧ (∀ D, Finite_d I ω D → ¬ M.mem D p) ∧ Tp_filter_lim_d I p τ C x := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  obtain ⟨e, _, ew⟩ := hw.1.1
  obtainₛ F, read := ⟪D ∈ 𝒫(ω) | Tp_local_base_d(ω, τ, C, x, D)⟫ using I
  have proper : Proper_d F := by
    intro D hd
    obtain ⟨_, U, hu, xu, n, nw, base⟩ := (read D).mp hd
    obtain ⟨i, iw, ni, B, hb, ib⟩ := acc U hu xu n nw
    exact ⟨i, base i iw (fun hn => KP.mem_irrefl_d K n ((o.mem nw).transitive i hn n ni)) ⟨B, hb, ib⟩⟩
  have filt : IsFilter_d ω F := by
    refine ⟨fun D hd => ((read D).mp hd).1,
      (read ω).mpr ⟨fun _ h => h, B, top.2.1, hx, e, ew, fun _ hi _ _ => hi⟩, ?_, ?_⟩
    · intro D E hd sub he
      obtain ⟨_, U, hu, xu, n, nw, base⟩ := (read D).mp hd
      exact (read E).mpr ⟨he, U, hu, xu, n, nw, fun i iw hin hi => sub i (base i iw hin hi)⟩
    · intro D E hd he
      obtain ⟨hd, U, hu, xu, n, nw, bD⟩ := (read D).mp hd
      obtain ⟨_, V, hv, xv, m, mw, bE⟩ := (read E).mp he
      obtain ⟨W, hW, hw⟩ := top.2.2.2.1 U V hu hv
      obtain ⟨k, kw, nk, mk⟩ : ∃ k, M.mem k ω ∧ M.MemberSubset n k ∧ M.MemberSubset m k := by
        rcases o.compare_eq_l h.1 nw mw with rfl | lt | lt
        · exact ⟨n, nw, fun _ h => h, fun _ h => h⟩
        · exact ⟨m, mw, (o.mem mw).transitive n lt, fun _ h => h⟩
        · exact ⟨n, nw, fun _ h => h, (o.mem nw).transitive m lt⟩
      obtainₛ A, hA := ⟪z ∈ D | z ∈ E⟫
      refine ⟨A, (read A).mpr ⟨fun i hi => hd i ((hA i).mp hi).1, W, hw,
        (hW x).mpr ⟨xu, xv⟩, k, kw, fun i iw hik ⟨a, ha, ia⟩ => ?_⟩,
        fun i hi => ((hA i).mp hi).1, fun i hi => ((hA i).mp hi).2⟩
      exact (hA i).mpr ⟨bD i iw (fun hn => hik (nk i hn)) ⟨a, ((hW a).mp ha).1, ia⟩,
        bE i iw (fun hm => hik (mk i hm)) ⟨a, ((hW a).mp ha).2, ia⟩⟩
  obtain ⟨p, hp, sub⟩ := uf_extend_l Z hw filt proper
  refine ⟨p, hp, ?_, ?_⟩
  · intro D df dp
    have ds := hp.1.1 D dp
    obtain ⟨n, nw, dn⟩ := (fe_fin_iff_bound_l I h hw ds).mp df
    obtainₛ E, hE := ⟪z ∈ ω | z ∉ n⟫
    have ef := (read E).mpr ⟨fun i hi => ((hE i).mp hi).1, B, top.2.1, hx, n, nw,
      fun i iw hin _ => (hE i).mpr ⟨iw, hin⟩⟩
    obtain ⟨A, ap, ad, ae⟩ := hp.1.2.2.2 D E dp (sub E ef)
    obtain ⟨i, hi⟩ := hp.2.1 A ap
    exact ((hE i).mp (ae i hi)).2 (dn i (ad i hi))
  · intro U hu xu
    obtainₛ D, spec := ⟪i ∈ ω | Tp_visit_d(C, U, i)⟫ using I
    exact ⟨D, sub D ((read D).mpr ⟨fun i hi => ((spec i).mp hi).1, U, hu, xu, e, ew,
      fun i iw _ hv => (spec i).mpr ⟨iw, hv⟩⟩), fun i hi => ((spec i).mp hi).2⟩

/-- Ψ 超空间的聚点给出由正迹成员组成的选择器命中证书。 -/
theoremₛ psi_acc_selector_l (Z) {ω A X τ H σ P C L} (hω)
    (hA : Fe_ad_d I ω A) (hΨ : Psi_space_d I ω A X τ) (hτ : Top_d X τ)
    (hH : Vt_space_d X τ H) (hσ : ∀ U, M.mem U σ ↔ Vt_open_d I ω H τ U)
    (top : Top_d H σ) (hC : Bl_seq_d I ω P C) (hP : M.IsPowerSetOf P ω)
    (hl : M.mem L H) (acc : Tp_acc_d I ω σ C L) :
    ∃ p, Maximal_d ω p ∧ (∀ D, Finite_d I ω D → ¬ M.mem D p) ∧
      (∀ a, M.mem a L ↔ M.mem a A ∧ Psi_positive_d I C p a) ∧ Psi_selector_test_d I ω C p L := by
  let h := ZFC.models_zf_l Z
  obtain ⟨p, hp, free, lim⟩ := tp_acc_ultra_l I Z hω top hl acc
  have spec := psi_lim_positive_l I h hω hA hΨ hτ hH hσ hC hp.1 hp.2.1 free hl lim
  exact ⟨p, hp, free, spec, (psi_selector_lim_iff_l I h hω hA hΨ hτ hH hσ hC hP hp free spec).mpr ⟨hl, lim⟩⟩

end YesMetaZFC.SetTheory.Topology
