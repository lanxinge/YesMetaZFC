import YesMetaZFC.SetTheory.Combinatorics.UltrafilterProjection
import YesMetaZFC.SetTheory.Combinatorics.CanjarBudget

/-! # Mildenberger 递归的投影分离步骤 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ev_avoid_projection_d / ev_avoid_projection_m (ω U f q) in M using I :=
  ⟪∃ T W C, T ⊆ ω ∧ W ∈ U ∧ Fe_pull_d(f, T, W) ∧ C ∈ q ∧
    ∀ i, i ∈ C ↔ i ∈ ω ∧ i ∉ W⟫

theorem ev_avoid_projection_mono_l {ω U f p q} (sub : M.MemberSubset p q)
    (avoid : Ev_avoid_projection_d I ω U f p) : Ev_avoid_projection_d I ω U f q := by
  obtain ⟨T, W, C, tw, wu, pull, cp, sep⟩ := avoid
  exact ⟨T, W, C, tw, wu, pull, sub C cp, sep⟩

theorem ev_avoid_projection_ne_l (h : M.Models ZF) {ω U f q V V'} (avoid : Ev_avoid_projection_d I ω U f q)
    (proper : Proper_d q) (hq : IsFilter_d ω q)
    (a : Fi_push_d I ω f U V) (b : Fi_push_d I ω f q V') : V ≠ V' := by
  intro eq
  obtain ⟨T, W, C, tw, wu, pull, cq, sep⟩ := avoid
  have tv := (fi_push_mem_l I h a tw pull).mpr wu
  have wq := (fi_push_mem_l I h b tw pull).mp (eq ▸ tv)
  obtain ⟨B, bq, bw, bc⟩ := hq.2.2.2 W C wq cq
  obtain ⟨x, hx⟩ := proper B bq
  exact ((sep x).mp (bc x hx)).2 (bw x hx)

private set_predicate Ev_adjoin_basis_at_d / ev_adjoin_basis_at_m (A T B) in M :=
  ⟪∀ x, x ∈ B ↔ x ∈ T ∧ x ∈ A⟫

/-- 加入一个集合时，旧基逐个与它取交，故无需增大无限基数界。 -/
theorem ev_adjoin_basis_l (h : M.Models ZF) {D p A q B μ} (μo : M.IsOrdinal μ)
    (basis : Ev_filter_basis_d p B) (bs : M.CardinalLessOrEqual I B μ)
    (spec : ∀ T, M.mem T q ↔ M.MemberSubset T D ∧ ∃ S, M.mem S p ∧ ∀ x, M.mem x S → M.mem x A → M.mem x T)
    (ad : M.MemberSubset A D) : ∃ C, Ev_filter_basis_d q C ∧ M.CardinalLessOrEqual I C μ := by
  let K := ZF.modelsKP h
  let φ : BinarySchema 1 := {code := closedₛ (ev_adjoin_basis_at_m (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  have sat T C : φ.denote ρ T C ↔ Ev_adjoin_basis_at_d A T C := readₛ ev_adjoin_basis_at_sat_l ..
  obtain ⟨f, hf, read⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := B) (target := q)
    (fun T _ => (KP.intersection_exists_d K T A).imp fun C hc => (sat T C).mpr hc)
    (fun T _ C W hc hw => h.1.eq_of_same_members C W (fun x => ((sat T C).mp hc x).trans ((sat T W).mp hw x).symm))
    (fun T C ht hc => (spec C).mpr ⟨fun x hx => ad x (((sat T C).mp hc x).mp hx).2, T, basis.1 T ht,
      fun x hx ha => ((sat T C).mp hc x).mpr ⟨hx, ha⟩⟩)
  obtain ⟨C, hC⟩ := ZF.exists_range_of_setFunction h I hf.1 hf.2.1
  have fc : M.IsSetFunctionFromTo I f B C := ⟨hf.1, hf.2.1, fun T ht =>
    (hf.2.2 T ht).imp fun U hu => ⟨(hC U).mpr ⟨T, hu.2⟩, hu.2⟩⟩
  refine ⟨C, ⟨fun U hu => ((hC U).mp hu).elim fun T tu => hf.output_mem_of_pairMember tu, ?_⟩,
    ZF.ordinal_image_bound_l I h μo bs fc (fun U hu => ((hC U).mp hu).imp fun T tu => ⟨hf.input_mem_of_pairMember tu, tu⟩)⟩
  intro T tq
  obtain ⟨_, S, sp, cover⟩ := (spec T).mp tq
  obtain ⟨b, hb, sb⟩ := basis.2 S sp
  obtain ⟨W, wc, bw⟩ := fc.2.2 b hb
  exact ⟨W, wc, fun x hx => by
    obtain ⟨xb, xa⟩ := ((sat b W).mp ((read b W).mp bw).2 x).mp hx
    exact cover x (sb x xb) xa⟩

/-- 低共尾度的固定超滤子，其有限对一投影无法被当前的小滤基决定。 -/
theorem ev_canjar_avoid_l (Z : M.Models ZFC) {ω N d μ δ U H f p B} (hw : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (hd : Ev_d_d I ω N d) (dc : M.IsCardinal I d)
    (wd : M.mem ω d) (μd : M.mem μ d) (δd : M.mem δ d)
    (μo : M.IsOrdinal μ) (hu : Maximal_d ω U) (uf : Ev_free_d I ω U)
    (dom : Ev_mod_dom_d I ω N U H) (hs : M.CardinalLessOrEqual I H δ)
    (fn : M.IsSetFunctionFromTo I f ω ω) (fib : Fi_finite_to_one_d I ω f)
    (hp : IsFilter_d ω p) (proper : Proper_d p) (basis : Ev_filter_basis_d p B) (bs : M.CardinalLessOrEqual I B μ)
    (tails : ∀ T, M.MemberSubset T ω → (∃ n, M.mem n ω ∧ ∀ i, M.mem i ω → M.mem n i → M.mem i T) → M.mem T p) :
    ∃ q C, IsFilter_d ω q ∧ Proper_d q ∧ Ev_free_d I ω q ∧ Ev_filter_basis_d q C ∧
      M.CardinalLessOrEqual I C μ ∧ M.MemberSubset p q ∧ Ev_avoid_projection_d I ω U f q := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨V, vp, vh⟩ := fi_push_ultra_l I h fn hu
  obtain ⟨W, wp, wh, wr⟩ := fi_push_l I h fn hp proper
  obtain ⟨Q, cof, qs⟩ := ev_push_dom_l I Z hw hN fn fib hu.1 vp dom (dc.1.mem δd) hs
  obtain ⟨L, lb, ls⟩ := ev_push_basis_l I h fn hp wp basis μo bs
  have other : ∃ T, M.mem T V ∧ ¬ M.mem T W := by
    apply Classical.byContradiction
    intro no
    have sub : M.MemberSubset V W := fun T ht => Classical.byContradiction (fun hn => no ⟨T, ht, hn⟩)
    have eq := h.1.eq_of_same_members V W (fun T => ⟨sub T, vh.2.2 W wh wr sub T⟩)
    obtain ⟨ν, νd, νi, ⟨a, ha⟩, ⟨b, hb⟩⟩ := ZF.common_cardinal_l I h dc.1 wd μd δd
    obtain ⟨g, hg⟩ := ls
    obtain ⟨k, hk⟩ := qs
    refine ev_small_pi_obstruction_l I Z hw hN hd νd νi (Bases := L) (H := Q) (p := V) ?_
      (ZF.exists_compositionInjection h I hg ha) cof (ZF.exists_compositionInjection h I hk hb)
    have basis : Ev_filter_basis_d V L := eq.symm ▸ lb
    exact ⟨fun T ht => ⟨vh.1.1 T (basis.1 T ht), fun tf => fi_push_free_l I h hw fn fib vp uf tf (basis.1 T ht)⟩,
      fun T ht => (basis.2 T ht).imp fun S ⟨hs, st⟩ => by
        obtain ⟨O, hO⟩ := KP.exists_empty K
        exact ⟨hs, O, ZF.finite_empty_l I h hw hO, fun x hx => Or.inl (st x hx)⟩⟩
  obtain ⟨T, tv, tw⟩ := other
  obtain ⟨te, R, ru, pre⟩ := (vp T).mp tv
  have rp : ¬ M.mem R p := fun hr => tw ((wp T).mpr ⟨te, R, hr, pre⟩)
  obtain ⟨A, hA⟩ := KP.difference_exists_d K R ω
  have aw : M.MemberSubset A ω := fun x hx => ((hA x).mp hx).1
  obtain ⟨P, hP⟩ := ZF.exists_powerSet h ω
  obtain ⟨q, hq, sub, aq, spec⟩ := adjoin_exists_d K hP hp aw
  have comp x : M.mem x R ↔ M.mem x ω ∧ ¬ M.mem x A := by
    refine ⟨fun xr => ⟨hu.1.1 R ru x xr, fun xa => ((hA x).mp xa).2 xr⟩, fun ⟨xw, xa⟩ => ?_⟩
    exact Classical.byContradiction (fun xr => xa ((hA x).mpr ⟨xw, xr⟩))
  have proper' := adjoin_proper_d hp comp spec rp
  obtain ⟨C, cb, cs⟩ := ev_adjoin_basis_l I h μo basis bs spec aw
  refine ⟨q, C, hq, proper', ?_, cb, cs, sub, T, R, A, te, ru, pre, aq, hA⟩
  intro F fin fq
  have fw := hq.1 F fq
  obtain ⟨n, nw, bound⟩ := (fe_fin_iff_bound_l I h hw fw).mp fin
  obtain ⟨E, hE⟩ := KP.difference_exists_d K F ω
  have ep := tails E (fun x hx => ((hE x).mp hx).1) ⟨n, nw, fun i iw ni => (hE i).mpr ⟨iw, fun hi =>
    KP.mem_irrefl_d K n (((hw.isOrdinal K).mem nw).transitive i (bound i hi) n ni)⟩⟩
  obtain ⟨D, dq, df, de⟩ := hq.2.2.2 F E fq (sub E ep)
  obtain ⟨x, hx⟩ := proper' D dq
  exact ((hE x).mp (de x hx)).2 (df x hx)

end YesMetaZFC.SetTheory.Combinatorics
