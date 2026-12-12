import YesMetaZFC.SetTheory.Topology.PsiFiniteIntersection
import YesMetaZFC.SetTheory.Filter.CenteredPseudointersection
import YesMetaZFC.SetTheory.Topology.BlockCofiniteSelector

/-! # 中心块迹与正交扩张 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Bl_joint_d / bl_joint_m (C F n) in M using I :=
  ⟪∀ A ∈ F, Bl_trace_d(C, A, n)⟫

set_predicate Bl_centered_d / bl_centered_m (ω C B) in M using I :=
  ⟪∀ F, F ⊆ B → finite_sat_l(ω, F) → ∀ n ∈ ω, ∃ m ∈ ω, n ∈ m ∧ Bl_joint_d(C, F, m)⟫

/-- 原迹在实际函数图上形成一族，有限交条件因此可以交给滤基引理。 -/
theorem bl_trace_map_l (h : M.Models ZF) {ω P C B} (hp : M.IsPowerSetOf P ω) :
    ∃ g H, M.IsSetFunctionFromTo I g B H ∧ M.MemberSubset H P ∧ M.IsSetSurjectiveOnto I g B H ∧
      ∀ A T, M.PairMember I A T g → Psi_lower_trace_d I ω C A T := by
  let φ : BinarySchema 2 := {code := closedₛ (psi_lower_trace_m (𝒞 := 𝒞)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C
  have sat A T : φ.denote ρ A T ↔ Psi_lower_trace_d I ω C A T := readₛ psi_lower_trace_sat_l I ..
  obtain ⟨g, gf, gr⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := B) (target := P)
    (fun A _ => (bl_trace_exists_l I h ω C A).imp fun T tt => (sat A T).mpr tt)
    (fun A _ T U at' au => h.1.eq_of_same_members T U (fun x =>
      (((sat A T).mp at') x).trans (((sat A U).mp au) x).symm))
    (fun A T _ ht => (hp T).mpr (fun x hx => ((((sat A T).mp ht) x).mp hx).1))
  obtain ⟨H, hr⟩ := ZF.exists_range_of_setFunction h I gf.1 gf.2.1
  exact ⟨g, H, ⟨gf.1, gf.2.1, fun A ab =>
    (gf.2.2 A ab).imp fun T at' => ⟨(hr T).mpr ⟨A, at'.2⟩, at'.2⟩⟩,
    fun T th => ((hr T).mp th).elim fun _ at' => gf.output_mem_of_pairMember at',
    fun T th => ((hr T).mp th).imp fun A at' => ⟨gf.input_mem_of_pairMember at', at'⟩,
    fun A T at' => (sat A T).mp ((gr A T).mp at').2⟩

/-- 在原族的有限子集上读出实际迹族的有限交。 -/
theorem bl_joint_base_l (h : M.Models ZF) {ω C B g H F} (hw : M.IsOmega ω)
    (gf : M.IsSetFunctionFromTo I g B H) (trace : ∀ A T, M.PairMember I A T g → Psi_lower_trace_d I ω C A T)
    (fh : M.MemberSubset F B) (fin : Finite_d I ω F) :
    ∃ T, Fi_finite_base_d I ω ω H T ∧ ∀ i, M.mem i T ↔ M.mem i ω ∧ Bl_joint_d I C F i := by
  obtain ⟨r, rr⟩ := ZF.exists_restriction h I g F
  have rf := rr.isSetFunctionFromTo gf fh
  obtain ⟨G, gr⟩ := ZF.exists_range_of_setFunction h I rf.1 rf.2.1
  have rG : M.IsSetFunctionFromTo I r F G := ⟨rf.1, rf.2.1, fun A af =>
    (rf.2.2 A af).imp fun T at' => ⟨(gr T).mpr ⟨A, at'.2⟩, at'.2⟩⟩
  have size := ZF.finite_image_l I h hw fin rG
    (fun T tg => ((gr T).mp tg).imp fun A at' => ⟨rf.input_mem_of_pairMember at', at'⟩)
  obtain ⟨T, tt⟩ := fi_meet_l h ω G
  refine ⟨T, ⟨G, fun U ug => ((gr U).mp ug).elim fun _ au => rf.output_mem_of_pairMember au, size, tt⟩, fun i => ?_⟩
  exact (tt i).trans (and_congr_right fun iw => ⟨fun all A af => by
    obtain ⟨U, ug, au⟩ := rG.2.2 A af
    exact (((trace A U ((rr.2 A U).mp au).2) i).mp (all U ug)).2,
    fun all U ug => by
      obtain ⟨A, au⟩ := (gr U).mp ug
      obtain ⟨af, au'⟩ := (rr.2 A U).mp au
      exact ((trace A U au') i).mpr ⟨iw, all A af⟩⟩)

/-- 原族的中心性传给迹像；对有限个迹逐个选取一个原像即可。 -/
theorem bl_trace_centered_l (Z : M.Models ZFC) {ω C B g H} (hw : M.IsOmega ω)
    (onto : M.IsSetSurjectiveOnto I g B H)
    (trace : ∀ A T, M.PairMember I A T g → Psi_lower_trace_d I ω C A T) (center : Bl_centered_d I ω C B) :
    Fi_free_centered_d I ω ω H := by
  let h := ZFC.models_zf_l Z
  let wo := hw.isOrdinal (ZF.modelsKP h)
  intro U base fin
  obtain ⟨G, gh, size, uu⟩ := base
  let φ : BinarySchema 1 := {code := closedₛ (Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 2))}
  let ρ : Env M 1 := ⟨fun _ => g, fun _ => g⟩
  have sat T A : φ.denote ρ T A ↔ M.PairMember I A T g := by
    simp only [φ, schema_eval, Formula.satisfies_orderedPairMem_iff I]
    rfl
  obtain ⟨e, ef, er⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := G) (Y := B) (fun T tg =>
    (onto T (gh T tg)).imp fun A ha => ⟨ha.1, (sat T A).mpr ha.2⟩)
  obtain ⟨F, ff⟩ := ZF.exists_range_of_setFunction h I ef.1 ef.2.1
  have eF : M.IsSetFunctionFromTo I e G F := ⟨ef.1, ef.2.1, fun T tg =>
    (ef.2.2 T tg).imp fun A ta => ⟨(ff A).mpr ⟨T, ta.2⟩, ta.2⟩⟩
  have fB : M.MemberSubset F B := fun A af => ((ff A).mp af).elim fun _ ta => ef.output_mem_of_pairMember ta
  have finite := ZF.finite_image_l I h hw size eF
    (fun A af => ((ff A).mp af).imp fun T ta => ⟨ef.input_mem_of_pairMember ta, ta⟩)
  obtain ⟨n, nw, short⟩ := (fe_fin_iff_bound_l I h hw (fun i iu => ((uu i).mp iu).1)).mp fin
  obtain ⟨m, mw, nm, joint⟩ := center F fB finite n nw
  have mu := (uu m).mpr ⟨mw, fun T tg => by
    obtain ⟨A, af, ta⟩ := eF.2.2 T tg
    exact ((trace A T ((sat T A).mp (er T A ta))) m).mpr ⟨mw, joint A af⟩⟩
  exact KP.mem_irrefl_d (ZF.modelsKP h) m ((wo.mem mw).transitive n nm m (short m mu))

/-- Rodrigues–Ynone 引理 4.3。沿保持中心性的伪交递增重编块列，再取整个尾部的正交选择器。 -/
theorem bl_centered_orth_l (Z : M.Models ZFC) {ω P N b μ A B C} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω)
    (bc : M.IsCardinal I b) (hb : Ev_b_d I ω N b) (mb : M.mem μ b)
    (mi : M.IsInfiniteCardinal I ω μ) (small : M.CardinalLessOrEqual I A μ)
    (ad : Fe_ad_d I ω A) (inside : M.MemberSubset B A) (bi : ¬ Finite_d I ω B)
    (blocks : Bl_seq_d I ω P C) (center : Bl_centered_d I ω C B) :
    ∃ R, Sp_inf_d I ω R ∧ (∀ a, M.mem a A → Fe_orth_d I ω R a) ∧
      ∀ F, M.MemberSubset F B → Finite_d I ω F → ∀ n, M.mem n ω →
        ∃ m, M.mem m ω ∧ M.mem n m ∧ Bl_joint_d I C F m ∧ Bl_trace_d I C R m := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let wo := hw.isOrdinal K
  obtain ⟨d, dc, hd⟩ := ev_d_exists_l I Z hw hN
  have md : M.mem μ d := (ev_b_le_d_l I h hw hN bc dc hb hd).elim
    (fun eq => eq ▸ mb) (fun bd => dc.1.transitive b bd μ mb)
  obtain ⟨κ, kc, e, eb⟩ := ZFC.cardinal_rep_l I Z B
  have wκ : M.MemberSubset ω κ := by
    rcases KP.ordinal_trichotomy_l K wo kc.1 with eq | lt | lt
    · exact eq ▸ (fun _ => id)
    · exact kc.1.transitive ω lt
    · obtain ⟨r, rb⟩ := ZF.exists_inverseBijection h I eb
      exact (bi ⟨κ, lt, r, rb.1⟩).elim
  obtain ⟨j, ji⟩ := ZF.exists_inclusionInjection h I wκ
  obtain ⟨f, fi⟩ := ZF.exists_compositionInjection h I ji eb.1
  obtain ⟨g, H, gf, _, onto, trace⟩ := bl_trace_map_l I h hP (C := C) (B := B)
  obtain ⟨p, ph⟩ := ZF.exists_inclusionInjection h I inside
  obtain ⟨u, ui⟩ := small
  have hs := ZF.ordinal_image_bound_l I h mi.1.1 (ZF.exists_compositionInjection h I ph ui) gf onto
  obtain ⟨v, vf, vr⟩ := ZF.exists_compositionFunction h I fi.1 gf
  obtain ⟨J, jinf, almost, joint⟩ := fi_centered_pseudo_l I Z hw hP hN dc hd md mi hs vf
    (bl_trace_centered_l I Z hw onto trace center)
  obtain ⟨s, sb, inc⟩ := sp_increasing_enum_l I h hw jinf.1 jinf.2
  have sf : M.IsSetFunctionFromTo I s ω ω :=
    ⟨sb.1.1.1, sb.1.1.2.1, fun m mw => (sb.1.1.2.2 m mw).imp fun n hn => ⟨jinf.1 n hn.1, hn.2⟩⟩
  obtain ⟨C', cc, read⟩ := ZF.exists_compositionFunction h I sf blocks.1
  have reindexed : Bl_seq_d I ω P C' := ⟨cc, fun m U mu => by
    obtain ⟨_, n, mn, nu⟩ := (read m U).mp mu
    exact blocks.2.1 n U nu,
    fun i j U V iu jv ne => by
      obtain ⟨_, m, im, mu⟩ := (read i U).mp iu
      obtain ⟨_, n, jn, nv⟩ := (read j V).mp jv
      exact blocks.2.2 m n U V mu nv (fun eq => ne (sb.1.2 i j n (eq ▸ im) jn))⟩
  have fA : M.IsSetInjectionFromTo I f ω A :=
    ⟨⟨fi.1.1, fi.1.2.1, fun i iw => (fi.1.2.2 i iw).imp fun E ie => ⟨inside E ie.1, ie.2⟩⟩, fi.2⟩
  have hits i E (ie : M.PairMember I i E f) :
      ∃ t, M.mem t ω ∧ ∀ m, M.mem m ω → ¬ M.mem m t → Bl_trace_d I C' E m := by
    have iw := fi.1.input_mem_of_pairMember ie
    obtain ⟨T, _, et⟩ := gf.2.2 E (fi.1.output_mem_of_pairMember ie)
    have it := (vr i T).mpr ⟨iw, E, ie, et⟩
    obtain ⟨n, nw, lower⟩ := (fe_subset_tail_l I h hw jinf.1).mp (almost i T it)
    obtain ⟨x, xj, nx⟩ : ∃ x, M.mem x J ∧ ¬ M.mem x n :=
      Classical.byContradiction fun no => jinf.2 ((fe_fin_iff_bound_l I h hw jinf.1).mpr
        ⟨n, nw, fun x xj => Classical.byContradiction fun xn => no ⟨x, xj, xn⟩⟩)
    obtain ⟨t, tw, tx⟩ := sb.2 x xj
    refine ⟨t, tw, fun m mw mt => ?_⟩
    obtain ⟨y, yj, my⟩ := sb.1.1.2.2 m mw
    have ny : ¬ M.mem y n := by
      rcases wo.compare_eq_l h.1 mw tw with eq | lt | gt
      · subst m
        exact sb.1.1.1.2 t x y tx my ▸ nx
      · exact (mt lt).elim
      · exact fun yn => nx ((wo.mem nw).transitive y yn x (inc t m x y gt tx my))
    obtain ⟨U, yu, z, zu, ze⟩ := ((trace E T et y).mp (lower y yj ny)).2
    exact ⟨U, (read m U).mpr ⟨mw, y, my, yu⟩, z, zu, ze⟩
  obtain ⟨t, M', p', R, tw, tail, sel, ran, ri, orth⟩ :=
    bl_cofinite_selector_l I Z hw hP hN bc hb mb ⟨u, ui⟩ reindexed ad fA hits
  obtain ⟨_, _, trace'⟩ := bl_selector_bij_l I reindexed sel ran
  obtain ⟨W, finite, earlier⟩ := fe_prefix_range_l I h hw tw sf
  have ww : M.MemberSubset W ω := fun x xw =>
    ((earlier x).mp xw).elim fun _ hx => sf.output_mem_of_pairMember hx.2
  refine ⟨R, ri, orth, fun F fB fin n nw => ?_⟩
  obtain ⟨T, base, common⟩ := bl_joint_base_l I h hw gf trace fB fin
  obtain ⟨u, uw, bound⟩ := (fe_fin_iff_bound_l I h hw ww).mp finite
  obtain ⟨m, mj, mt, nm, um⟩ : ∃ m, M.mem m J ∧ M.mem m T ∧ M.mem n m ∧ M.mem u m := by
    apply Classical.byContradiction
    intro no
    obtain ⟨v, vw, max⟩ : ∃ v, M.mem v ω ∧
        ∀ m, M.mem m ω → ¬ M.mem m v → M.mem n m ∧ M.mem u m := by
      have upper : ∃ k, M.mem k ω ∧ (n = k ∨ M.mem n k) ∧ (u = k ∨ M.mem u k) := by
        rcases wo.compare_eq_l h.1 nw uw with eq | lt | gt
        · exact ⟨u, uw, Or.inl eq, Or.inl rfl⟩
        · exact ⟨u, uw, Or.inr lt, Or.inl rfl⟩
        · exact ⟨n, nw, Or.inl rfl, Or.inr gt⟩
      obtain ⟨k, kw, nk, uk⟩ := upper
      obtain ⟨v, vk, vw⟩ := hw.1.2 k kw
      refine ⟨v, vw, fun m mw mv => ?_⟩
      have km := ((wo.compare_eq_l h.1 kw mw).resolve_left (fun eq => mv (eq ▸ vk.predecessor_mem))).resolve_right
        (fun mk => mv ((vk m).mpr (Or.inl mk)))
      exact ⟨nk.elim (fun eq => eq.symm ▸ km) ((wo.mem mw).transitive k km n),
        uk.elim (fun eq => eq.symm ▸ km) ((wo.mem mw).transitive k km u)⟩
    exact joint T base ⟨v, ⟨v, vw, ZF.exists_inclusionInjection h I (fun _ => id)⟩, fun m mj mt =>
      Classical.byContradiction fun mv => no ⟨m, mj, mt, max m (jinf.1 m mj) mv⟩⟩
  obtain ⟨i, iw, im⟩ := sb.2 m mj
  have it : ¬ M.mem i t := fun it => KP.mem_irrefl_d K m
    ((wo.mem (jinf.1 m mj)).transitive u um m (bound m ((earlier m).mpr ⟨i, it, im⟩)))
  obtain ⟨U, uC, x, xu, xr⟩ := (trace' i).mpr ((tail i).mpr ⟨iw, it⟩)
  obtain ⟨_, m', im', mu⟩ := (read i U).mp uC
  have eq := sf.1.2 i m' m im' im
  exact ⟨m, jinf.1 m mj, nm, ((common m).mp mt).2, U, eq ▸ mu, x, xu, xr⟩

end YesMetaZFC.SetTheory.Topology
