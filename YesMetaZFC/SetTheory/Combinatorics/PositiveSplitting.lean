import YesMetaZFC.SetTheory.Combinatorics.PositivePackets
import YesMetaZFC.SetTheory.Combinatorics.Splitting

/-! # 正分裂族：把完整有限包夹进递增区间 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project Ideal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Sp_cap_d / sp_cap_m (D n b) in M using I :=
  ⟪n ∈ b ∧ ∀ i T, Ev_ord_le_d(i, n) → Formula.satisfies_orderedPairMem_iff(i, T, D) → T ⊆ b⟫

private set_predicate Sp_cap_min_d / sp_cap_min_m (D n b) in M using I :=
  ⟪Sp_cap_d(D, n, b) ∧ ∀ c ∈ b, ¬ Sp_cap_d(D, n, c)⟫

private set_predicate Sp_cap_out_d / sp_cap_out_m (ω D n b) in M using I :=
  ⟪b ∈ ω ∧ Sp_cap_min_d(D, n, b)⟫

/-- 由有限初段的全部包产生单调且严格高于自身的右端点。 -/
private theorem sp_cap_l (Z : M.Models ZF) {ω P D} (hω : M.IsOmega ω) (hP : M.IsPowerSetOf P ω)
    (hD : M.IsSetFunctionFromTo I D ω P) (fin : ∀ i T, M.PairMember I i T D → Finite_d I ω T) :
    ∃ f, M.IsSetFunctionFromTo I f ω ω ∧ Ev_nondec_d I f ∧
      ∀ i b, M.PairMember I i b f → Sp_cap_d I D i b := by
  let K := ZF.modelsKP Z
  let o := hω.isOrdinal K
  let φ : BinarySchema 2 := {code := closedₛ (sp_cap_out_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push D
  have read i b : φ.denote ρ i b ↔ Sp_cap_out_d I ω D i b := readₛ sp_cap_out_sat_l I Z.1 ..
  obtain ⟨f, hf, ff⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := ω) (by
    intro i hi
    obtain ⟨j, hj, hjw⟩ := hω.1.2 i hi
    obtain ⟨S, hs, h⟩ := fe_prefix_range_l I Z hω hjw hD
    obtain ⟨U, hU, hu, cover⟩ := fe_finite_cover_l I Z hω hs (fun T ht => by
      obtain ⟨k, _, hkT⟩ := (h T).mp ht
      exact ⟨(hP T).mp (hD.output_mem_of_pairMember hkT), fin k T hkT⟩)
    obtain ⟨b, hb, bound⟩ := (fe_fin_iff_bound_l I Z hω hU).mp hu
    have exists_bound : ∃ c, M.mem c ω ∧ Sp_cap_d I D i c := by
      have hm : ∃ t, M.mem t ω ∧ Ev_ord_le_d i t ∧ M.MemberSubset b t := by
        rcases o.compare_eq_l Z.1 hi hb with rfl | h | h
        · exact ⟨i, hi, Or.inr rfl, fun _ h => h⟩
        · exact ⟨b, hb, Or.inl h, fun _ h => h⟩
        · exact ⟨i, hi, Or.inr rfl, (o.mem hi).transitive b h⟩
      obtain ⟨t, ht, hit, hbt⟩ := hm
      obtain ⟨c, hc, hcw⟩ := hω.1.2 t ht
      have hic : M.mem i c := (hc i).mpr (hit.elim Or.inl (fun (e : i = t) => Or.inr (fun x => e ▸ Iff.rfl)))
      refine ⟨c, hcw, hic,
        fun k T hki hkT x hx => ?_⟩
      have hkj : M.mem k j := (hj k).mpr (hki.elim Or.inl (fun (e : k = i) => Or.inr (fun x => e ▸ Iff.rfl)))
      exact (hc x).mpr (Or.inl (hbt x (bound x (cover T ((h T).mpr ⟨k, hkj, hkT⟩) x hx))))
    let ψ : UnarySchema 2 := {code := closedₛ (sp_cap_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
    let η := (⟨fun _ => D, fun _ => D⟩ : Env M 1).push i
    have sat c : ψ.denote η c ↔ Sp_cap_d I D i c := readₛ sp_cap_sat_l I Z.1 ..
    obtain ⟨c, hc, h⟩ := exists_bound
    obtain ⟨d, od, hd, min⟩ := ZF.ordinal_min_l Z ψ η (o.mem hc) ((sat c).mpr h)
    have hdw : M.mem d ω := by
      rcases KP.ordinal_trichotomy_l K od (o.mem hc) with e | h' | h'
      · exact e.symm ▸ hc
      · balance [o.transitive]
      · exact (min c h' ((sat c).mpr h)).elim
    exact ⟨d, (read i d).mpr ⟨hdw, (sat d).mp hd, fun k hk h => min k hk ((sat k).mpr h)⟩⟩) (by
    intro i _ b c hb hc
    have bdata := (read i b).mp hb
    have cdata := (read i c).mp hc
    rcases o.compare_eq_l Z.1 bdata.1 cdata.1 with e | h | h
    · exact e
    · exact (cdata.2.2 b h bdata.2.1).elim
    · exact (bdata.2.2 c h cdata.2.1).elim) (fun i b _ h => ((read i b).mp h).1)
  have cap i b (h : M.PairMember I i b f) := ((read i b).mp ((ff i b).mp h).2).2
  refine ⟨f, hf, fun i j b c hij hi hj => ?_, fun i b hi => (cap i b hi).1⟩
  have hc := (cap j c hj).1
  have hbw := hf.output_mem_of_pairMember hi
  have hcw := hf.output_mem_of_pairMember hj
  have wt := (o.mem (hf.input_mem_of_pairMember hj)).transitive
  have ok : Sp_cap_d I D i c := ⟨(o.mem hcw).transitive j hc.1 i hij, fun k T hki hkT =>
    hc.2 k T (Or.inl (hki.elim (fun h => wt i hij k h) (fun e => e.symm ▸ hij))) hkT⟩
  exact (o.compare_eq_l Z.1 hbw hcw).elim Or.inr
    (fun h => Or.inl (h.resolve_right (fun h => (cap i b hi).2 c h ok)))

private set_predicate Sp_window_d / sp_window_m (q i a b) in M using I :=
  ⟪∃ j, Formula.satisfies_isSuccessor_iff(j, i) ∧ Formula.satisfies_orderedPairMem_iff(i, a, q) ∧
    Formula.satisfies_orderedPairMem_iff(j, b, q)⟫

private set_predicate Sp_interval_d / sp_interval_m (a b T) in M :=
  ⟪∀ x ∈ T, Ev_ord_le_d(a, x) ∧ x ∈ b⟫

private set_predicate Sp_good_d / sp_good_m (q D i) in M using I :=
  ⟪∃ a b n T, Sp_window_d(q, i, a, b) ∧ Formula.satisfies_orderedPairMem_iff(n, T, D) ∧
    Sp_interval_d(a, b, T)⟫

private set_predicate Sp_cut_point_d / sp_cut_point_m (q A x) in M using I :=
  ⟪∃ i ∈ A, ∃ a b, Sp_window_d(q, i, a, b) ∧ Ev_ord_le_d(a, x) ∧ x ∈ b⟫

private set_predicate Sp_cut_d / sp_cut_m (ω q A U) in M using I :=
  ⟪∀ x, x ∈ U ↔ x ∈ ω ∧ Sp_cut_point_d(q, A, x)⟫

private set_predicate Sp_indexed_cut_d / sp_indexed_cut_m (ω p U) in M using I :=
  ⟪∃ q A, OrderedPairConvention.Interpretation.satisfies_code_iff(p, q, A) ∧ Sp_cut_d(ω, q, A, U)⟫



/-- 严格递增的内部 ω 函数在每个坐标至少达到该坐标。 -/
private theorem sp_incr_ge_l (Z : M.Models ZF) {ω q i a} (hω : M.IsOmega ω)
    (hq : M.IsSetFunctionFromTo I q ω ω) (inc : Ev_incr_d I q) (hia : M.PairMember I i a q) :
    Ev_ord_le_d i a := by
  let K := ZF.modelsKP Z
  let o := hω.isOrdinal K
  have hi := hq.input_mem_of_pairMember hia
  have ha := hq.output_mem_of_pairMember hia
  refine (o.compare_eq_l Z.1 hi ha).elim Or.inr (fun h => Or.inl (h.resolve_right (fun h => ?_)))
  obtain ⟨r, hr⟩ := ZF.exists_restriction Z I q i
  have rf := hr.isSetFunctionFromTo hq (o.transitive i hi)
  have inj : M.IsSetInjective I r := by
    intro x y b hx hy
    have ⟨hxi, hx⟩ := (hr.2 x b).mp hx
    have ⟨hyi, hy⟩ := (hr.2 y b).mp hy
    rcases (o.mem hi).compare_eq_l Z.1 hxi hyi with e | h | h
    · exact e
    · exact (KP.mem_irrefl_d K b (inc x y b b h hx hy)).elim
    · exact (KP.mem_irrefl_d K b (inc y x b b h hy hx)).elim
  exact ZF.finite_ordinal_not_le_l I Z hω i hi a h ⟨r,
    ⟨rf.1, rf.2.1, fun j hj => (rf.2.2 j hj).imp fun b hb =>
      ⟨inc j i b a hj ((hr.2 j b).mp hb.2).2 hia, hb.2⟩⟩, inj⟩

/-- 同一严格递增函数的不同半开区间没有公共点。 -/
private theorem sp_window_unique_l (Z : M.Models ZF) {ω q i j a b c d x} (hω : M.IsOmega ω)
    (hq : M.IsSetFunctionFromTo I q ω ω) (inc : Ev_incr_d I q)
    (h : Sp_window_d I q i a b) (g : Sp_window_d I q j c d)
    (hx : Ev_ord_le_d a x) (hxb : M.mem x b) (hy : Ev_ord_le_d c x) (hxd : M.mem x d) : i = j := by
  let K := ZF.modelsKP Z
  let o := hω.isOrdinal K
  have gap {i j a b c d} (hij : M.mem i j) (h : Sp_window_d I q i a b) (g : Sp_window_d I q j c d)
      (hx : M.mem x b) (hy : Ev_ord_le_d c x) : False := by
    obtain ⟨s, hs, _, hsb⟩ := h
    obtain ⟨_, _, hjc, _⟩ := g
    have sj : Ev_ord_le_d s j := (o.compare_eq_l Z.1 (hq.input_mem_of_pairMember hsb)
      (hq.input_mem_of_pairMember hjc)).elim Or.inr (fun h => Or.inl (h.resolve_right (fun h =>
      ((hs j).mp h).elim
        (fun h => KP.mem_irrefl_d K j ((o.mem (hq.input_mem_of_pairMember hjc)).transitive i hij j h))
        (fun h => KP.mem_irrefl_d K i (Z.1.eq_of_same_members j i h ▸ hij)))))
    have xc : M.mem x c := sj.elim (fun h => (o.mem (hq.output_mem_of_pairMember hjc)).transitive b
      (inc s j b c h hsb hjc) x hx) (fun e => hq.1.2 j b c (e ▸ hsb) hjc ▸ hx)
    exact hy.elim (fun h => KP.mem_irrefl_d K c ((o.mem (hq.output_mem_of_pairMember hjc)).transitive x xc c h))
      (fun e => KP.mem_irrefl_d K c (e.symm ▸ xc))
  have hi : M.PairMember I i a q := h.elim fun _ h => h.2.1
  have hj : M.PairMember I j c q := g.elim fun _ h => h.2.1
  exact (o.compare_eq_l Z.1 (hq.input_mem_of_pairMember hi) (hq.input_mem_of_pairMember hj)).elim id
    (fun hl => (hl.elim (fun h' => gap h' h g hxb hy) (fun h' => gap h' g h hxd hx)).elim)

/-- 无界的递增函数族中有一条函数，其无穷多个相邻区间各含一个完整包。 -/
private theorem sp_good_intervals_l (Z : M.Models ZFC) {ω W P J E D N H} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω)
    (hH : M.MemberSubset H N) (unb : ¬ Ev_bound_d I ω N H) (pack : Sp_spread_d I ω W P J E D) :
    ∃ q G, M.mem q H ∧ ¬ Finite_d I ω G ∧ ∀ i, M.mem i G ↔ M.mem i ω ∧ Sp_good_d I q D i := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let o := hω.isOrdinal K
  obtain ⟨f, hf, mono, cap⟩ := sp_cap_l I z hω hP pack.graph (fun i T h => (pack.finite i T h).1)
  obtain ⟨g, hg, dom⟩ := ev_iter_dom_l I Z hω hN hf mono (fun i a h => (cap i a h).1)
  apply Classical.byContradiction
  intro no
  refine unb ⟨g, hg, fun q hq => dom q (hH q hq) ?_⟩
  have qf := (hN q).mp (hH q hq)
  let φ : UnarySchema 2 := {code := closedₛ (sp_good_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => q, fun _ => q⟩ : Env M 1).push D
  obtain ⟨G, hG⟩ := ZF.separation_exists_d z φ ρ ω
  have gg i : M.mem i G ↔ M.mem i ω ∧ Sp_good_d I q D i :=
    (hG i).trans (and_congr_right fun _ => by exact readₛ sp_good_sat_l I z.1 ..)
  have fin : Finite_d I ω G := Classical.byContradiction (fun h => no ⟨q, G, hq, h, gg⟩)
  obtain ⟨t, ht, bound⟩ := (fe_fin_iff_bound_l I z hω (fun i hi => ((gg i).mp hi).1)).mp fin
  refine ⟨t, ht, fun i hi hit j a b c hj hia hjb hac => ?_⟩
  have hc := hf.output_mem_of_pairMember hac
  have hb := qf.output_mem_of_pairMember hjb
  rcases o.compare_eq_l z.1 hc hb with e | h | h
  · obtain ⟨T, _, haT⟩ := pack.graph.2.2 a (qf.output_mem_of_pairMember hia)
    exact (hit (bound i ((gg i).mpr ⟨hi, a, b, a, T, ⟨j, hj, hia, hjb⟩, haT, fun x hx =>
      ⟨(o.compare_eq_l z.1 (qf.output_mem_of_pairMember hia)
        ((hP T).mp (pack.graph.output_mem_of_pairMember haT) x hx)).elim Or.inr
          (fun h => Or.inl (h.resolve_right (pack.late a T haT x hx))),
        e ▸ (cap a c hac).2 a T (Or.inr rfl) haT x hx⟩⟩))).elim
  · obtain ⟨T, _, haT⟩ := pack.graph.2.2 a (qf.output_mem_of_pairMember hia)
    exact (hit (bound i ((gg i).mpr ⟨hi, a, b, a, T, ⟨j, hj, hia, hjb⟩, haT, fun x hx =>
      ⟨(o.compare_eq_l z.1 (qf.output_mem_of_pairMember hia)
        ((hP T).mp (pack.graph.output_mem_of_pairMember haT) x hx)).elim Or.inr
          (fun h => Or.inl (h.resolve_right (pack.late a T haT x hx))),
        (o.mem hb).transitive c h x ((cap a c hac).2 a T (Or.inr rfl) haT x hx)⟩⟩))).elim
  · exact h

/-- 无限多个区间拾到的包在包列中有无界指标。 -/
private theorem sp_good_positive_l (Z : M.Models ZF) {ω W P J E D q S X} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (qf : M.IsSetFunctionFromTo I q ω ω) (inc : Ev_incr_d I q)
    (pack : Sp_spread_d I ω W P J E D) (hX : M.MemberSubset X W)
    (hS : M.MemberSubset S ω) (inf : ¬ Finite_d I ω S)
    (hits : ∀ i a b n T, M.mem i S → Sp_window_d I q i a b →
      M.PairMember I n T D → Sp_interval_d a b T → M.MemberSubset T X)
    (good : ∀ i, M.mem i S → Sp_good_d I q D i) : ¬ Id_fin_extend_d I ω W J E X := by
  let K := ZF.modelsKP Z
  let o := hω.isOrdinal K
  apply pack.positive X hX
  intro b hb
  obtain ⟨R, hr, hR⟩ := fe_prefix_range_l I Z hω hb pack.graph
  obtain ⟨U, hU, hu, cover⟩ := fe_finite_cover_l I Z hω hr (fun T ht => by
    obtain ⟨i, _, hiT⟩ := (hR T).mp ht
    exact ⟨(hP T).mp (pack.graph.output_mem_of_pairMember hiT), (pack.finite i T hiT).1⟩)
  obtain ⟨c, hc, bound⟩ := (fe_fin_iff_bound_l I Z hω hU).mp hu
  have ne : ∃ i, M.mem i S ∧ ¬ M.mem i c := Classical.byContradiction fun h =>
    inf ((fe_fin_iff_bound_l I Z hω hS).mpr ⟨c, hc, fun x hx => Classical.byContradiction
      (fun hxc => h ⟨x, hx, hxc⟩)⟩)
  obtain ⟨i, hi, hic⟩ := ne
  obtain ⟨l, u, n, T, win, hnT, inside⟩ := good i hi
  have cl : Ev_ord_le_d c l := by
    obtain ⟨_, _, hil, _⟩ := win
    rcases o.compare_eq_l Z.1 hc (hS i hi) with e | h | h
    · exact e ▸ sp_incr_ge_l I Z hω qf inc hil
    · exact (sp_incr_ge_l I Z hω qf inc hil).elim
        (fun h' => Or.inl ((o.mem (qf.output_mem_of_pairMember hil)).transitive i h' c h))
        (fun e => Or.inl (e ▸ h))
    · exact (hic h).elim
  refine ⟨n, T, fun h => ?_, hnT, hits i l u n T hi win hnT inside⟩
  obtain ⟨x, hx⟩ := (pack.finite n T hnT).2
  have hxc := bound x (cover T ((hR T).mpr ⟨n, h, hnT⟩) x hx)
  have hlw : M.mem l ω := win.elim fun _ h => qf.output_mem_of_pairMember h.2.1
  have hxl : M.mem x l := cl.elim (fun h => (o.mem hlw).transitive c h x hxc)
    (fun e => e ▸ hxc)
  exact (inside x hx).1.elim (fun h => KP.mem_irrefl_d K x
    ((o.mem ((hP T).mp (pack.graph.output_mem_of_pairMember hnT) x hx)).transitive l h x hxl))
    (fun e => KP.mem_irrefl_d K x (e ▸ hxl))



/-- 引理 4.3：同一个至多 κ 大小的割集族，对两种理想及任意旧 AD 族都能正分裂。 -/
theorem sp_positive_split_family_l (Z : M.Models ZFC) {ω P N b s κ} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω)
    (bOrd : M.IsOrdinal b) (hb : Ev_b_d I ω N b) (hs : Sp_s_d I ω P s)
    (hκ : M.IsInfiniteCardinal I ω κ) (hbκ : M.CardinalLessOrEqual I b κ) (hsκ : M.CardinalLessOrEqual I s κ) :
    ∃ H, M.MemberSubset H P ∧ M.CardinalLessOrEqual I H κ ∧
      ∀ W B J E Y, Sp_cut_mode_d I ω W B J → M.MemberSubset W ω →
        Id_base_d W J → (∀ X, M.MemberSubset X W → Finite_d I ω X → M.mem X J) →
        Fe_ad_d I ω E → M.MemberSubset Y W → ¬ Id_fin_extend_d I ω W J E Y →
        ∃ A X U, M.mem A H ∧
          (∀ x, M.mem x X ↔ M.mem x Y ∧ M.mem x A) ∧ (∀ x, M.mem x U ↔ M.mem x Y ∧ ¬ M.mem x A) ∧
          ¬ Id_fin_extend_d I ω W J E X ∧ ¬ Id_fin_extend_d I ω W J E U := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let o := hω.isOrdinal K
  obtain ⟨Q, hQN, unb, hQb, inc⟩ := ev_incr_unbounded_l I Z hω hN bOrd hb
  obtain ⟨S, _, split, hSs⟩ := hs.1
  obtain ⟨Ω, hΩ⟩ := ZF.exists_cartesianProduct z I Q S
  let φ : BinarySchema 1 := {code := closedₛ (sp_indexed_cut_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have read p U : φ.denote ρ p U ↔ Sp_indexed_cut_d I ω p U := readₛ sp_indexed_cut_sat_l I z.1 ..
  obtain ⟨g, hg, map⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ (source := Ω) (target := P) (by
    intro p hp
    obtain ⟨q, _, A, _, h⟩ := (hΩ p).mp hp
    let ψ : UnarySchema 2 := {code := closedₛ (sp_cut_point_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
    let η := (⟨fun _ => q, fun _ => q⟩ : Env M 1).push A
    obtain ⟨U, hu⟩ := ZF.separation_exists_d z ψ η ω
    exact ⟨U, (read p U).mpr ⟨q, A, h, fun x => (hu x).trans
      (and_congr_right fun _ => by exact readₛ sp_cut_point_sat_l I z.1 ..)⟩⟩) (by
    intro p _ U V hU hV
    obtain ⟨q, A, hp, hU⟩ := (read p U).mp hU
    obtain ⟨q', A', hp', hV⟩ := (read p V).mp hV
    obtain ⟨rfl, rfl⟩ := I.injective hp hp'
    exact z.1.eq_of_same_members U V (fun x => (hU x).trans (hV x).symm))
    (fun p U _ h => (hP U).mpr (fun x hx => h.elim fun q h => h.elim fun A h =>
      ((h.2 x).mp hx).1))
  obtain ⟨H, hH⟩ := ZF.exists_range_of_setFunction z I hg.1 hg.2.1
  have gr : M.IsSetFunctionFromTo I g Ω H := ⟨hg.1, hg.2.1, fun p hp =>
    (hg.2.2 p hp).imp fun U h => ⟨(hH U).mpr ⟨p, h.2⟩, h.2⟩⟩
  obtain ⟨_, fQ⟩ := hQb
  obtain ⟨_, fb⟩ := hbκ
  obtain ⟨_, fS⟩ := hSs
  obtain ⟨_, fs⟩ := hsκ
  have small := ZF.ordinal_image_bound_l I z hκ.1.1
    (ZF.infinite_product_l I z hω hκ (ZF.exists_compositionInjection z I fQ fb)
      (ZF.exists_compositionInjection z I fS fs) hΩ) gr (fun U hU =>
    ((hH U).mp hU).imp fun p h => ⟨hg.input_mem_of_pairMember h, h⟩)
  refine ⟨H, fun U hU => ((hH U).mp hU).elim fun p h => hg.output_mem_of_pairMember h, small, ?_⟩
  intro W B J E Y mode hW hJ hfin ad hY pos
  obtain ⟨D, pack, sub⟩ := sp_positive_packets_l I Z hω hP mode hW hJ hfin ad hY pos
  obtain ⟨q, G, hq, hG, good⟩ := sp_good_intervals_l I Z hω hP hN hQN unb pack
  have hGω i (hi : M.mem i G) := ((good i).mp hi).1
  obtain ⟨A, hA, splitA⟩ := split G hGω hG
  obtain ⟨p, hp⟩ := I.total q A
  obtain ⟨T, _, hpT⟩ := hg.2.2 p ((hΩ p).mpr ⟨q, hq, A, hA, hp⟩)
  obtain ⟨q', A', hp', cut⟩ := (read p T).mp ((map p T).mp hpT).2
  obtain ⟨eq, eq'⟩ := I.injective hp' hp
  subst q'
  subst A'
  obtain ⟨X, hX⟩ := KP.intersection_exists_d K Y T
  obtain ⟨U, hU⟩ := KP.difference_exists_d K T Y
  obtain ⟨G₁, g₁⟩ := KP.intersection_exists_d K G A
  obtain ⟨G₀, g₀⟩ := KP.difference_exists_d K A G
  have f := (hN q).mp (hQN q hq)
  refine ⟨T, X, U, (hH T).mpr ⟨p, hpT⟩, hX, hU, ?_, ?_⟩
  · refine sp_good_positive_l I z hω hP f (inc q hq) pack (fun x hx => hY x ((hX x).mp hx).1)
      (fun i hi => hGω i ((g₁ i).mp hi).1) (fun h => splitA.1 ((fe_orth_iff_inter_l I z g₁).mpr h))
      (fun i a b n V hi win hnV band x hx => ?_) (fun i hi => ((good i).mp ((g₁ i).mp hi).1).2)
    exact (hX x).mpr ⟨sub n V hnV x hx, (cut x).mpr
      ⟨hW x (hY x (sub n V hnV x hx)), i, ((g₁ i).mp hi).2, a, b, win, band x hx⟩⟩
  · refine sp_good_positive_l I z hω hP f (inc q hq) pack (fun x hx => hY x ((hU x).mp hx).1)
      (fun i hi => hGω i ((g₀ i).mp hi).1) (fun h => splitA.2 ((fe_subset_iff_diff_l I z g₀).mpr h))
      (fun i a b n V hi win hnV band x hx => ?_) (fun i hi => ((good i).mp ((g₀ i).mp hi).1).2)
    refine (hU x).mpr ⟨sub n V hnV x hx, fun h => ?_⟩
    obtain ⟨_, j, hj, c, d, win', hcx, hxd⟩ := (cut x).mp h
    have eq := sp_window_unique_l I z hω f (inc q hq) win win' (band x hx).1 (band x hx).2 hcx hxd
    exact ((g₀ i).mp hi).2 (eq.symm ▸ hj)


end YesMetaZFC.SetTheory.Combinatorics
