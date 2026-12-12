import YesMetaZFC.SetTheory.Combinatorics.CanjarHistorySize
import YesMetaZFC.SetTheory.Combinatorics.CanjarAvoid

/-! # Canjar 的支配族长度滤子递归 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem ev_mod_le_mono_l {ω p q f g} (sub : M.MemberSubset p q)
    (le : Ev_mod_le_d I ω p f g) : Ev_mod_le_d I ω q f g :=
  le.imp fun T ⟨ht, cmp⟩ => ⟨sub T ht, cmp⟩

private set_predicate Ev_cof_marked_d / ev_cof_marked_m (ω N e Seed U L F r) in M using I :=
  ⟪Ev_cof_next_d(ω, N, e, Seed, F, r) ∧
    ∀ i p B g t, Formula.satisfies_isDomain_iff(i, F) → Ev_cof_row_d(r, p, B, g) →
      Formula.satisfies_orderedPairMem_iff(i, t, L) → Ev_avoid_projection_d(ω, U, t, p)⟫

/-- Canjar 和 Mildenberger 共用同一条支配递归；后者在加入比较集之前分离指定投影。 -/
private theorem ev_cof_marked_run_l (Z : M.Models ZFC) {ω N d e Seed B₀ U L} (hw : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (dc : M.IsCardinal I d) (hd : Ev_d_d I ω N d)
    (en : M.IsSetFunctionFromTo I e d N) (init : IsFilter_d ω Seed) (proper : Proper_d Seed)
    (free : Ev_free_d I ω Seed) (basis : Ev_filter_basis_d Seed B₀) (bs : M.CardinalLessOrEqual I B₀ ω)
    (prepare : ∀ i μ p B, M.mem i d → M.mem μ d → M.IsInfiniteCardinal I ω μ →
      IsFilter_d ω p → Proper_d p → Ev_free_d I ω p → M.MemberSubset Seed p →
      Ev_filter_basis_d p B → M.CardinalLessOrEqual I B μ →
      ∃ q C, IsFilter_d ω q ∧ Ev_free_d I ω q ∧ M.MemberSubset p q ∧ Ev_filter_basis_d q C ∧
        M.CardinalLessOrEqual I C μ ∧ ∀ t, M.PairMember I i t L → Ev_avoid_projection_d I ω U t q) :
    ∃ F, M.IsRecursiveSequence I (Ev_cof_next_d I ω N e Seed) F d ∧
      ∀ i p B g t, Ev_cof_at_d I F i p B g → M.PairMember I i t L → Ev_avoid_projection_d I ω U t p := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  have wd := ev_d_gt_omega_l I h hw hN dc hd
  let φ : BinarySchema 6 := {code := closedₛ (ev_cof_marked_m (𝒞 := 𝒞)
    (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push N |>.push e |>.push Seed |>.push U |>.push L
  have sat F r : φ.denote ρ F r ↔ Ev_cof_marked_d I ω N e Seed U L F r := readₛ ev_cof_marked_sat_l I h.1 ..
  have read {F i} (seq : M.IsRecursiveSequence I (φ.denote ρ) F i) :
      M.IsRecursiveSequence I (Ev_cof_next_d I ω N e Seed) F i :=
    ⟨seq.1, fun j ji r jr => (seq.2 j ji r jr).imp fun G ⟨hg, hr⟩ => ⟨hg, ((sat G r).mp hr).1⟩⟩
  obtain ⟨F, full⟩ := ZFC.transfinite_dependent_choice_l I Z hw dc.1 φ ρ (by
    intro i F id seq
    obtain ⟨μ, μd, μi, im, least⟩ := ev_stage_quota_l I h hw dc wd id
    obtain ⟨p, hp, pp, pf, un⟩ := ev_cof_filter_union_l I h init proper free (read seq)
    obtain ⟨B, hb, size⟩ := ev_cof_basis_union_l I Z hw μi im basis bs (read seq) un
    obtain ⟨P, C, hP, fp, pp', cb, cs, avoid⟩ := prepare i μ p B id μd μi hp pp pf
      (fun T ht => (un T).mpr (Or.inl ht)) hb size
    obtain ⟨v, hv, vr⟩ := ev_cof_functions_l I h (read seq)
    obtain ⟨Y, hY⟩ := ZF.exists_range_of_setFunction h I hv.1 hv.2.1
    have vy : M.IsSetFunctionFromTo I v i Y := ⟨hv.1, hv.2.1, fun j hj =>
      (hv.2.2 j hj).imp fun g hg => ⟨(hY g).mpr ⟨j, hg.2⟩, hg.2⟩⟩
    have ys := ZF.ordinal_image_bound_l I h μi.1.1 im vy (fun g hg => ((hY g).mp hg).imp fun j jg =>
      ⟨hv.input_mem_of_pairMember jg, jg⟩)
    obtain ⟨f, fn, ef⟩ := en.2.2 i id
    obtain ⟨H, hH⟩ := KP.exists_insert K Y f
    have hn : M.MemberSubset H N := fun g hg => ((hH g).mp hg).elim
      (fun hg => ((hY g).mp hg).elim fun _ jg => hv.output_mem_of_pairMember jg) (fun e => e.symm ▸ fn)
    obtain ⟨q, B', g, hq, proper, qf, lb, ls, pq, gn, inc, dom⟩ :=
      ev_canjar_adjoin_l I Z hw hN hd μd μi hP fp cb cs hn (ZF.infinite_insert_l I h hw μi ys hH)
    obtain ⟨r, code⟩ := ev_cof_code_l I q B' g
    refine ⟨r, (sat F r).mpr ⟨⟨i, q, B', g, seq.1.2.2, code, hq, proper, qf, lb, ?_, gn, inc,
      fun T ht => pq T (pp' T ((un T).mpr (Or.inl ht))), ?_, ?_⟩, ?_⟩⟩
    · intro ν νi iν
      obtain ⟨u, hu⟩ := ls
      obtain ⟨t, ht⟩ := least ν νi iν
      balance [ZF.exists_compositionInjection]
    · intro j p' B' f' row
      exact ⟨fun T tp => pq T (pp' T ((un T).mpr (Or.inr ⟨j, p', B', f', row, tp⟩))),
        dom f' ((hH f').mpr (Or.inl ((hY f').mpr ⟨j, (vr j f').mpr ⟨p', B', row⟩⟩)))⟩
    · intro u eu
      exact dom u ((hH u).mpr (Or.inr (en.1.2 i u f eu ef)))
    · intro j q' B'' g' t jdom row jt
      have eq := jdom.eq h.1 seq.1.2.2
      subst j
      have e := (ev_cof_row_eq_l I code row).1
      exact e ▸ ev_avoid_projection_mono_l I pq (avoid t jt))
  refine ⟨F, read full, fun i p B g t row it => ?_⟩
  have id := ev_cof_index_l I full.1.2.2 row
  obtain ⟨r, ir, data⟩ := row
  obtain ⟨G, hg, next⟩ := full.2 i id r ir
  exact ((sat G r).mp next).2 i p B g t (hg.isDomainOf full.1.2.2 (dc.1.transitive i id)) data it

/-- 支配族和旧阶段函数同时进入下一阶段的比较集。 -/
theorem ev_cof_run_l (Z : M.Models ZFC) {ω N d e Seed B₀} (hw : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (dc : M.IsCardinal I d) (hd : Ev_d_d I ω N d)
    (en : M.IsSetFunctionFromTo I e d N) (init : IsFilter_d ω Seed) (proper : Proper_d Seed)
    (free : Ev_free_d I ω Seed) (basis : Ev_filter_basis_d Seed B₀) (bs : M.CardinalLessOrEqual I B₀ ω) :
    ∃ F, M.IsRecursiveSequence I (Ev_cof_next_d I ω N e Seed) F d := by
  obtain ⟨O, hO⟩ := KP.exists_empty (ZF.modelsKP (ZFC.models_zf_l Z))
  exact (ev_cof_marked_run_l I Z hw hN dc hd en init proper free basis bs (U := Seed) (L := O)
    (fun _ _ p B _ _ _ hp _ pf _ hb bs => ⟨p, B, hp, pf, fun _ h => h, hb, bs,
      fun _ ⟨r, _, hr⟩ => (hO r hr).elim⟩)).imp fun _ h => h.1

/-- 在每个指定的有限对一函数上分离固定超滤子的投影。 -/
theorem ev_mildenberger_run_l (Z : M.Models ZFC) {ω N d δ e Seed B₀ U H L} (hw : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (dc : M.IsCardinal I d) (hd : Ev_d_d I ω N d)
    (δd : M.mem δ d) (en : M.IsSetFunctionFromTo I e d N)
    (hu : Maximal_d ω U) (uf : Ev_free_d I ω U) (dom : Ev_mod_dom_d I ω N U H) (hs : M.CardinalLessOrEqual I H δ)
    (lf : M.IsSetFunction I L) (typed : ∀ i f, M.PairMember I i f L → M.IsSetFunctionFromTo I f ω ω ∧ Fi_finite_to_one_d I ω f)
    (init : IsFilter_d ω Seed) (proper : Proper_d Seed) (free : Ev_free_d I ω Seed)
    (basis : Ev_filter_basis_d Seed B₀) (bs : M.CardinalLessOrEqual I B₀ ω)
    (tails : ∀ T, M.MemberSubset T ω → (∃ n, M.mem n ω ∧ ∀ i, M.mem i ω → M.mem n i → M.mem i T) → M.mem T Seed) :
    ∃ F, M.IsRecursiveSequence I (Ev_cof_next_d I ω N e Seed) F d ∧
      ∀ i p B g t, Ev_cof_at_d I F i p B g → M.PairMember I i t L → Ev_avoid_projection_d I ω U t p := by
  let h := ZFC.models_zf_l Z
  have wd := ev_d_gt_omega_l I h hw hN dc hd
  refine_balance [ev_cof_marked_run_l]
  intro i μ p B id μd μi hp proper free seed basis' bs'
  classical
  by_cases visit : ∃ t, M.PairMember I i t L
  · obtain ⟨t, it⟩ := visit
    obtain ⟨q, C, hq, _, qf, cb, cs, sub, avoid⟩ := ev_canjar_avoid_l I Z hw hN hd dc wd μd δd μi.1.1
      hu uf dom hs (typed i t it).1 (typed i t it).2 hp proper basis' bs' (fun T tw ht => seed T (tails T tw ht))
    exact ⟨q, C, hq, qf, sub, cb, cs, fun s is => lf.2 i t s it is ▸ avoid⟩
  · exact ⟨p, B, hp, free, fun _ h => h, basis', bs', fun t it => (visit ⟨t, it⟩).elim⟩

/-- 只读出 d 的共尾子列，就得到大小至多 cf(d) 的模超滤子支配族。 -/
theorem ev_cof_finish_l (Z : M.Models ZFC) {ω P N d δ e D Seed F} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (cf : M.IsCofinality I δ d)
    (dom : Ev_dom_d I ω N D) (en : M.IsSetSurjectiveOnto I e d D)
    (init : IsFilter_d ω Seed) (proper : Proper_d Seed) (free : Ev_free_d I ω Seed)
    (tails : ∀ T, M.MemberSubset T ω → (∃ n, M.mem n ω ∧ ∀ i, M.mem i ω → M.mem n i → M.mem i T) → M.mem T Seed)
    (seq : M.IsRecursiveSequence I (Ev_cof_next_d I ω N e Seed) F d) :
    ∃ p H, Maximal_d ω p ∧ Ev_free_d I ω p ∧ Ev_mod_dom_d I ω N p H ∧ M.CardinalLessOrEqual I H δ ∧
      ∀ i q B g, Ev_cof_at_d I F i q B g → M.MemberSubset q p := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨V, hv, vp, vf, un⟩ := ev_cof_filter_union_l I h init proper free seq
  obtain ⟨p, hp, sub⟩ := uf_extend_l Z hw hv vp
  have pf : Ev_free_d I ω p := by
    intro T tf tp
    have tw := hp.1.1 T tp
    obtain ⟨n, nw, bound⟩ := (fe_fin_iff_bound_l I h hw tw).mp tf
    obtain ⟨B, hB⟩ := KP.difference_exists_d K T ω
    have bs := tails B (fun i hi => ((hB i).mp hi).1) ⟨n, nw, fun i iw ni => (hB i).mpr
      ⟨iw, fun it => KP.mem_irrefl_d K n (((hw.isOrdinal K).mem nw).transitive i (bound i it) n ni)⟩⟩
    have bp := sub B ((un B).mpr (Or.inl bs))
    obtain ⟨A, ap, aT, ab⟩ := hp.1.2.2.2 T B tp bp
    obtain ⟨i, hi⟩ := hp.2.1 A ap
    exact ((hB i).mp (ab i hi)).2 (aT i hi)
  have extend i q B g (row : Ev_cof_at_d I F i q B g) : M.MemberSubset q p :=
    fun T ht => sub T ((un T).mpr (Or.inr ⟨i, q, B, g, row, ht⟩))
  obtain ⟨L, l⟩ := cf.hasCofinalSequence
  have lfn : M.IsSetFunctionFromTo I L δ d := ⟨l.isIncreasing.1.1.2.1, l.isIncreasing.1.1.2.2, fun k hk =>
    ((l.isIncreasing.1.1.2.2 k).mp hk).imp fun j kj => ⟨l.value_mem hk kj, kj⟩⟩
  obtain ⟨R, hR⟩ := ZF.exists_range_of_setFunction h I lfn.1 lfn.2.1
  have cofinal := l.range_isCofinalSubset h.1 hR
  obtain ⟨v, hv, read⟩ := ev_cof_functions_l I h seq
  obtain ⟨u, hu, comp⟩ := ZF.exists_compositionFunction h I lfn hv
  obtain ⟨H, hH⟩ := ZF.exists_range_of_setFunction h I hu.1 hu.2.1
  have uh : M.IsSetFunctionFromTo I u δ H := ⟨hu.1, hu.2.1, fun k hk =>
    (hu.2.2 k hk).imp fun g hg => ⟨(hH g).mpr ⟨k, hg.2⟩, hg.2⟩⟩
  have size := ZF.ordinal_image_bound_l I h cf.isCardinal.1 (ZF.exists_inclusionInjection h I (fun _ h => h)) uh
    (fun g hg => ((hH g).mp hg).imp fun k kg => ⟨uh.input_mem_of_pairMember kg, kg⟩)
  refine ⟨p, H, hp, pf, ⟨fun g hg => ((hH g).mp hg).elim fun _ kg => hu.output_mem_of_pairMember kg, ?_⟩, size, extend⟩
  intro f fn
  obtain ⟨g, gd, fg⟩ := dom.2 f fn
  obtain ⟨i, id, ig⟩ := en g gd
  obtain ⟨j, jr, ij⟩ := (cofinal.2.2 i).mp id
  obtain ⟨k, kj⟩ := (hR j).mp jr
  have kd := lfn.input_mem_of_pairMember kj
  have jd := lfn.output_mem_of_pairMember kj
  obtain ⟨q, B, a, ir⟩ := ev_cof_at_l I seq id
  obtain ⟨T, U, b, jR⟩ := ev_cof_at_l I seq jd
  have row := ev_cof_read_l I h seq jR
  have gp := ev_mod_le_mono_l I (extend i q B a ir) ((ev_cof_read_l I h seq ir).visit g ig)
  have ab := ev_mod_le_mono_l I (extend j T U b jR) (row.previous i q B a ij ir).2
  have fg' := ev_mod_le_of_eventual_l I h hw hP hp pf ((hN f).mp fn) ((hN g).mp (dom.1 g gd)) fg
  have fa := ev_mod_le_trans_l I h hw hp.1 ((hN a).mp (ev_cof_read_l I h seq ir).func) fg' gp ((hN g).mp (dom.1 g gd)).1
  exact ⟨b, (hH b).mpr ⟨k, (comp k b).mpr ⟨kd, j, kj, (read j b).mpr ⟨T, U, jR⟩⟩⟩,
    ev_mod_le_trans_l I h hw hp.1 ((hN b).mp row.func) fa ab ((hN a).mp (ev_cof_read_l I h seq ir).func).1⟩

/-- Canjar 构造给出一个模超滤子支配族，其大小不超过 cf(d)。 -/
theorem ev_canjar_exists_l (Z : M.Models ZFC) {ω P N d δ} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (dc : M.IsCardinal I d)
    (hd : Ev_d_d I ω N d) (cf : M.IsCofinality I δ d) :
    ∃ p H, Maximal_d ω p ∧ Ev_free_d I ω p ∧ Ev_mod_dom_d I ω N p H ∧ M.CardinalLessOrEqual I H δ := by
  let h := ZFC.models_zf_l Z
  obtain ⟨D, e, dom, en, onto⟩ := ev_dom_enum_l I h hN hd
  have enN : M.IsSetFunctionFromTo I e d N := ⟨en.1, en.2.1, fun i hi =>
    (en.2.2 i hi).imp fun f hf => ⟨dom.1 f hf.1, hf.2⟩⟩
  obtain ⟨Seed, B, init, proper, free, basis, size, tails⟩ := ev_tail_base_l I h hw
  obtain ⟨F, seq⟩ := ev_cof_run_l I Z hw hN dc hd enN init proper free basis size
  obtain ⟨p, H, hp, pf, cof, size, _⟩ := ev_cof_finish_l I Z hw hP hN cf dom onto init proper free tails seq
  exact ⟨p, H, hp, pf, cof, size⟩

end YesMetaZFC.SetTheory.Combinatorics
