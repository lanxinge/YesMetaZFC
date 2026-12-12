import YesMetaZFC.SetTheory.Combinatorics.FinitePackets
import YesMetaZFC.SetTheory.Combinatorics.IntervalGrowth
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # 任一无限子列保持理想正性的有限包 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project Ideal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 空块族用于普通自然数集；非空块族使用统一块宽界。 -/
def Sp_cut_mode_d (ω W B J : M.Domain) : Prop :=
  ((∀ V, ¬ M.mem V B) ∧ (∀ X, M.mem X J ↔ M.MemberSubset X W ∧ Finite_d I ω X)) ∨
  ((∃ V, M.mem V B) ∧ Bl_family_d I ω W B ∧
    (∀ X, M.mem X J ↔ M.MemberSubset X W ∧ Bl_width_d I ω B X))

set_predicate Sp_big_d / sp_big_m (B n T) in M using I :=
  ⟪(∃ x, x ∈ T) ∧ ((∀ V, V ∉ B) ∨ ¬ Bl_bound_d(B, T, n))⟫

private set_predicate Sp_hit_d / sp_hit_m (Y J e) in M :=
  ⟪∃ X, X ∉ J ∧ ∀ x, x ∈ X ↔ x ∈ Y ∧ x ∈ e⟫

private set_predicate Sp_demand_d / sp_demand_m (ω B Z F n b i T) in M using I :=
  ⟪finite_sat_l(ω, T) ∧ Sp_big_d(B, n, T) ∧ ∀ x ∈ T, x ∈ Z ∧ x ∉ b ∧ x ∉ n ∧
    ∀ e, Formula.satisfies_orderedPairMem_iff(i, e, F) → x ∈ e⟫

private set_predicate Sp_packet_stage_d / sp_packet_stage_m (ω B Z F n T) in M using I :=
  ⟪finite_sat_l(ω, T) ∧ Sp_big_d(B, n, T) ∧ (∀ x ∈ T, x ∈ Z ∧ x ∉ n) ∧
    ∀ i e, Ev_ord_le_d(i, n) → Formula.satisfies_orderedPairMem_iff(i, e, F) →
      ∃ U, U ⊆ T ∧ U ⊆ e ∧ Sp_big_d(B, n, U)⟫

private set_predicate Sp_packet_step_d / sp_packet_step_m (ω B Z F s T) in M using I :=
  ⟪∃ n ∈ ω, Formula.satisfies_isDomain_iff(n, s) ∧ Sp_packet_stage_d(ω, B, Z, F, n, T) ∧
    ∀ i U, Formula.satisfies_orderedPairMem_iff(i, U, s) → ∀ x ∈ U, ∀ y ∈ T, x ∈ y⟫

/-- 模有限避让的同时保留本阶段要求的大小。 -/
theorem sp_big_pick_l (Z : M.Models ZF) {ω W B J X n b} (hω : M.IsOmega ω)
    (mode : Sp_cut_mode_d I ω W B J) (hJ : Id_base_d W J)
    (hf : ∀ R, M.MemberSubset R W → Finite_d I ω R → M.mem R J)
    (hn : M.mem n ω) (hb : M.mem b ω) (hX : M.MemberSubset X W) (pos : ¬ M.mem X J) :
    ∃ T, Finite_d I ω T ∧ Sp_big_d I B n T ∧ ∀ x, M.mem x T → M.mem x X ∧ ¬ M.mem x b := by
  let K := ZF.modelsKP Z
  obtain ⟨R, hR⟩ := KP.intersection_exists_d K W b
  have rJ := hf R (fun x hx => ((hR x).mp hx).1)
    ⟨b, hb, ZF.exists_inclusionInjection Z I (fun x hx => ((hR x).mp hx).2)⟩
  rcases mode with ⟨empty, _⟩ | ⟨_, B, w⟩
  · have ne : ∃ x, M.mem x X ∧ ¬ M.mem x b := Classical.byContradiction fun h =>
      pos (hJ.2.2.1 R X rJ (fun x hx => (hR x).mpr ⟨hX x hx,
        Classical.byContradiction (fun hxb => h ⟨x, hx, hxb⟩)⟩))
    obtain ⟨x, hx, hxb⟩ := ne
    obtain ⟨T, hT⟩ := KP.exists_singleton K x
    obtain ⟨o, ho, _⟩ := hω.1.1
    exact ⟨T, ZF.finite_insert_l I Z hω (a := x) (ZF.finite_empty_l I Z hω ho)
      (fun y => (hT y).trans ⟨Or.inr, fun h => h.resolve_left (ho y)⟩),
      ⟨⟨x, (hT x).mpr rfl⟩, Or.inl empty⟩, fun y hy => ((hT y).mp hy).symm ▸ And.intro hx hxb⟩
  · obtain ⟨O, hO⟩ := KP.exists_empty K
    have hp : ¬ Id_fin_extend_d I ω W J O X := by
      rintro ⟨_, F, _, f, U, hU, cover⟩
      exact pos (hJ.2.2.1 U X hU (fun x hx =>
        (cover x hx).resolve_right (fun ⟨e, he, _⟩ => hO e (f e he))))
    obtain ⟨V, T, hV, hnT, ht⟩ := bl_pos_packet_l I Z hn hJ w hX hp
      (ZF.finite_empty_l I Z hω hO) (fun _ h => h) rJ
    have sub x (hx : M.mem x T) : M.mem x V := ((ht x).mp hx).2.1
    have ne : ∃ x, M.mem x T := Classical.byContradiction fun h =>
      hnT (ZF.exists_inclusionInjection Z I (fun x hx => (h ⟨x, hx⟩).elim))
    refine ⟨T, ZF.finite_subset_l I Z (B.2.2 V hV).2.1 sub, ⟨ne, Or.inr (fun h => ?_)⟩,
      fun x hx => ⟨((ht x).mp hx).1, fun hxb => ((ht x).mp hx).2.2.1
        ((hR x).mpr ⟨hX x ((ht x).mp hx).1, hxb⟩)⟩⟩
    obtain ⟨U, hU, _, h⟩ := h V hV
    obtain ⟨_, hsub⟩ := ZF.exists_inclusionInjection Z I (fun x hx => (hU x).mpr ⟨hx, sub x hx⟩)
    balance [hnT, ZF.exists_compositionInjection]

private theorem sp_big_mono_l (Z : M.Models ZF) {B n T U} (h : Sp_big_d I B n T)
    (sub : M.MemberSubset T U) : Sp_big_d I B n U := by
  refine ⟨h.1.imp (fun x hx => sub x hx), h.2.imp_right (fun h hu => ?_)⟩
  apply h
  intro V hv
  obtain ⟨A, hA, _, ha⟩ := hu V hv
  obtain ⟨D, hD⟩ := KP.intersection_exists_d (ZF.modelsKP Z) T V
  obtain ⟨_, hsub⟩ := ZF.exists_inclusionInjection Z I (fun x hx =>
    (hA x).mpr (((hD x).mp hx).imp_left (sub x)))
  exact ⟨D, hD, ZF.exists_compositionInjection Z I hsub ha⟩

/-- 阶段 n 同时实现前 n+1 项需求，取整个有限包放到此前所有点之后。 -/
private theorem sp_packet_run_l (Z : M.Models ZFC) {ω W B P J V F} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (mode : Sp_cut_mode_d I ω W B J)
    (hW : M.MemberSubset W ω) (hJ : Id_base_d W J)
    (hfin : ∀ U, M.MemberSubset U W → Finite_d I ω U → M.mem U J)
    (hV : M.MemberSubset V W) (vpos : ¬ M.mem V J) (hF : M.IsSetFunction I F)
    (need : ∀ i e, M.PairMember I i e F → Sp_hit_d V J e) :
    ∃ D, M.IsSetFunctionFromTo I D ω P ∧ (∀ n T, M.PairMember I n T D → Sp_packet_stage_d I ω B V F n T) ∧
      ∀ i j T U, M.mem i j → M.PairMember I i T D → M.PairMember I j U D → ∀ x, M.mem x T →
        ∀ y, M.mem y U → M.mem x y := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let o := hω.isOrdinal K
  let ρ := (((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push B).push V).push F
  have stage n b (hn : M.mem n ω) (hb : M.mem b ω) :
      ∃ T, Sp_packet_stage_d I ω B V F n T ∧ ∀ x, M.mem x T → ¬ M.mem x b := by
    obtain ⟨j, hj, hjω⟩ := hω.1.2 n hn
    have mx : ∃ k, M.mem k ω ∧ M.MemberSubset b k ∧ M.MemberSubset n k := by
      rcases o.compare_eq_l z.1 hb hn with rfl | h | h
      · exact ⟨b, hb, fun _ h => h, fun _ h => h⟩
      · exact ⟨n, hn, (o.mem hn).transitive b h, fun _ h => h⟩
      · exact ⟨b, hb, fun _ h => h, (o.mem hb).transitive n h⟩
    obtain ⟨k, hk, hbk, hnk⟩ := mx
    classical
    by_cases empty : ∀ i e, ¬ M.PairMember I i e F
    · obtain ⟨T, ft, large, st⟩ := sp_big_pick_l I z hω mode hJ hfin hn hk hV vpos
      exact ⟨T, ⟨ft, large, fun x hx => ⟨(st x hx).1, fun h => (st x hx).2 (hnk x h)⟩,
        fun i e _ h => (empty i e h).elim⟩, fun x hx h => (st x hx).2 (hbk x h)⟩
    · let ψ : BinarySchema 6 := {code := closedₛ (sp_demand_m (𝒞 := 𝒞)
        (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
      let η := (ρ.push n).push b
      have sat i T : ψ.denote η i T ↔ Sp_demand_d I ω B V F n b i T := readₛ sp_demand_sat_l I z.1 ..
      obtain ⟨L, h, hh⟩ := ZFC.uniformize_formula_l I Z ψ η (X := j) (Y := P) (by
        intro i hi
        classical
        by_cases e : ∃ e, M.PairMember I i e F
        · obtain ⟨e, hie⟩ := e
          obtain ⟨X, hp, hx⟩ := need i e hie
          obtain ⟨T, hf, hT, s⟩ := sp_big_pick_l I z hω mode hJ hfin hn hk
            (fun x h => hV x ((hx x).mp h).1) hp
          exact ⟨T, (hP T).mpr (fun x hx' => hW x (hV x ((hx x).mp (s x hx').1).1)),
            (sat i T).mpr ⟨hf, hT, fun x h => ⟨((hx x).mp (s x h).1).1,
              fun h' => (s x h).2 (hbk x h'), fun h' => (s x h).2 (hnk x h'),
              fun u hiu => hF.2 i e u hie hiu ▸ ((hx x).mp (s x h).1).2⟩⟩⟩
        · obtain ⟨T, hf, hT, s⟩ := sp_big_pick_l I z hω mode hJ hfin hn hk hV vpos
          exact ⟨T, (hP T).mpr (fun x hx => hW x (hV x (s x hx).1)),
            (sat i T).mpr ⟨hf, hT, fun x hx => ⟨(s x hx).1, fun h => (s x hx).2 (hbk x h),
              fun h => (s x hx).2 (hnk x h), fun u hiu => (e ⟨u, hiu⟩).elim⟩⟩⟩)
      have row i T (hi : M.PairMember I i T L) := (sat i T).mp (hh i T hi)
      obtain ⟨R, hR⟩ := ZF.exists_range_of_setFunction z I h.1 h.2.1
      obtain ⟨T, hT⟩ := KP.exists_union K R
      have lr : M.IsSetFunctionFromTo I L j R := ⟨h.1, h.2.1, fun i hi =>
        (h.2.2 i hi).imp fun T h => ⟨(hR T).mpr ⟨i, h.2⟩, h.2⟩⟩
      have rf := ZF.finite_image_l I z hω ⟨j, hjω, ZF.exists_inclusionInjection z I (fun _ h => h)⟩ lr
        (fun A hA => ((hR A).mp hA).imp fun i hi => ⟨lr.input_mem_of_pairMember hi, hi⟩)
      obtain ⟨U, _, hu, cov⟩ := fe_finite_cover_l I z hω rf (fun A ha => by
        obtain ⟨i, hi⟩ := (hR A).mp ha
        exact ⟨(hP A).mp (h.output_mem_of_pairMember hi), (row i A hi).1⟩)
      have fin := ZF.finite_subset_l I z hu (fun x hx => ((hT x).mp hx).elim fun A h => cov A h.1 x h.2)
      have sub A (i : M.Domain) (hi : M.PairMember I i A L) :
          M.MemberSubset A T := fun x hx => (hT x).mpr ⟨A, (hR A).mpr ⟨i, hi⟩, hx⟩
      obtain ⟨A, _, hA⟩ := h.2.2 n hj.predecessor_mem
      refine ⟨T, ⟨fin, sp_big_mono_l I z (row n A hA).2.1 (sub A n hA), ?_, ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨A, hr, hx⟩ := (hT x).mp hx
        obtain ⟨i, hi⟩ := (hR A).mp hr
        have p := (row i A hi).2.2 x hx
        exact ⟨p.1, p.2.2.1⟩
      · intro i e hni hie
        have hi : M.mem i j := by
          rcases (show M.mem i n ∨ i = n from hni) with h | rfl
          · exact (hj i).mpr (Or.inl h)
          · exact hj.predecessor_mem
        obtain ⟨U, _, hiU⟩ := h.2.2 i hi
        exact ⟨U, sub U i hiU, fun x hx => (row i U hiU).2.2 x hx |>.2.2.2 e hie, (row i U hiU).2.1⟩
      · intro x hx
        obtain ⟨A, hA, hx⟩ := (hT x).mp hx
        obtain ⟨i, hi⟩ := (hR A).mp hA
        exact ((row i A hi).2.2 x hx).2.1
  let φ : BinarySchema 4 := {code := closedₛ (sp_packet_step_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat s T : φ.denote ρ s T ↔ Sp_packet_step_d I ω B V F s T := readₛ sp_packet_step_sat_l I z.1 ..
  obtain ⟨D, d, hd⟩ := ZFC.transfinite_dependent_choice_l I Z hω o φ ρ (by
    intro n s hn ⟨hs, rec⟩
    obtain ⟨R, hR⟩ := ZF.exists_range_of_setFunction z I hs.2.1 hs.2.2
    have toR : M.IsSetFunctionFromTo I s n R := ⟨hs.2.1, hs.2.2, fun i hi =>
      ((hs.2.2 i).mp hi).imp fun T h => ⟨(hR T).mpr ⟨i, h⟩, h⟩⟩
    have rf := ZF.finite_image_l I z hω ⟨n, hn, ZF.exists_inclusionInjection z I (fun _ h => h)⟩ toR
      (fun A hA => ((hR A).mp hA).imp fun i hi => ⟨toR.input_mem_of_pairMember hi, hi⟩)
    obtain ⟨U, hU, hu, cov⟩ := fe_finite_cover_l I z hω rf (fun T hT => by
      obtain ⟨i, hi⟩ := (hR T).mp hT
      obtain ⟨p, _, h⟩ := rec i (toR.input_mem_of_pairMember hi) T hi
      obtain ⟨j, _, _, h, _⟩ := (sat p T).mp h
      exact ⟨fun x hx => hW x (hV x (h.2.2.1 x hx).1), h.1⟩)
    obtain ⟨b, hb, hUb⟩ := (fe_fin_iff_bound_l I z hω hU).mp hu
    -- 块情形把截断推到所有已遇到的块之后。
    have later : ∃ c, M.mem c ω ∧ M.MemberSubset b c := by
      rcases mode with ⟨_, _⟩ | ⟨_, blocks, _⟩
      · exact ⟨b, hb, fun _ h => h⟩
      · obtain ⟨c, hc, block_bound⟩ := bl_touch_bound_l I z hω blocks hb
        have bound' : ∃ d, M.mem d ω ∧ M.MemberSubset b d ∧ M.MemberSubset c d := by
          rcases o.compare_eq_l z.1 hb hc with rfl | h | h
          · exact ⟨b, hb, fun _ h => h, fun _ h => h⟩
          · exact ⟨c, hc, (o.mem hc).transitive b h, fun _ h => h⟩
          · exact ⟨b, hb, fun _ h => h, (o.mem hb).transitive c h⟩
        exact bound'.imp fun d h => ⟨h.1, h.2.1⟩
    obtain ⟨c, hc, hbc⟩ := later
    obtain ⟨T, hT, hcT⟩ := stage n c hn hc
    have ht y (hy : M.mem y T) (h : M.mem y b) : False := hcT y hy (hbc y h)
    refine ⟨T, (sat s T).mpr ⟨n, hn, hs.2.2, hT, fun i A hi x hx y hy => ?_⟩⟩
    have xb := hUb x (cov A ((hR A).mpr ⟨i, hi⟩) x hx)
    have xo := hU x (cov A ((hR A).mpr ⟨i, hi⟩) x hx)
    have yo := hW y (hV y (hT.2.2.1 y hy).1)
    rcases o.compare_eq_l z.1 xo yo with e | h | h
    · exact (ht y hy (e ▸ xb)).elim
    · exact h
    · exact (ht y hy ((o.mem hb).transitive x xb y h)).elim)
  have read i T (hi : M.PairMember I i T D) : ∃ p, M.IsRestrictionOf I p D i ∧
      Sp_packet_stage_d I ω B V F i T ∧
      ∀ j U, M.PairMember I j U p → ∀ x, M.mem x U → ∀ y, M.mem y T → M.mem x y := by
    have hiω := (d.2.2 i).mpr ⟨T, hi⟩
    obtain ⟨p, hp, h⟩ := hd i hiω T hi
    obtain ⟨j, _, hj, h, suc⟩ := (sat p T).mp h
    have e := hj.eq z.1 (hp.isDomainOf d.2.2 (o.transitive i hiω))
    subst j
    exact ⟨p, hp, h, suc⟩
  exact ⟨D, ⟨d.2.1, d.2.2, fun i hi => ((d.2.2 i).mp hi).imp fun T hi =>
    ⟨(hP T).mpr (fun x hx => hW x (hV x ((read i T hi).elim fun _ h => (h.2.1.2.2.1 x hx).1))), hi⟩⟩,
    fun i T hi => (read i T hi).elim fun _ h => h.2.1, fun i j T U hij hi hj =>
      (read j U hj).elim fun p h => h.2.2 i T ((h.1.2 i T).mpr ⟨hij, hi⟩)⟩


/-- 共尾地包含足够大的包，会排除原理想的有限界或块宽界。 -/
theorem sp_packets_positive_l (Z : M.Models ZF) {ω W B J X} (hω : M.IsOmega ω)
    (mode : Sp_cut_mode_d I ω W B J) (hW : M.MemberSubset W ω) (hX : M.MemberSubset X W)
    (many : ∀ b, M.mem b ω → ∃ n T, M.mem n ω ∧ ¬ M.mem n b ∧
      M.MemberSubset T X ∧ Sp_big_d I B n T ∧ ∀ x, M.mem x T → ¬ M.mem x n) :
    ¬ M.mem X J := by
  let K := ZF.modelsKP Z
  let o := hω.isOrdinal K
  have ge {b n} (hb : M.mem b ω) (hn : M.mem n ω) (h : ¬ M.mem n b) : M.MemberSubset b n :=
    (o.compare_eq_l Z.1 hb hn).elim (fun e => e ▸ fun _ h => h)
      (fun h' => (o.mem hn).transitive b (h'.resolve_right h))
  intro hx
  rcases mode with ⟨_, fin⟩ | ⟨⟨A, hA⟩, _, w⟩
  · obtain ⟨b, hb, bound⟩ := (fe_fin_iff_bound_l I Z hω (fun x hx => hW x (hX x hx))).mp ((fin X).mp hx).2
    obtain ⟨n, T, hn, hnb, hTX, ⟨⟨x, hx⟩, _⟩, h⟩ := many b hb
    exact h x hx (ge hb hn hnb x (bound x (hTX x hx)))
  · obtain ⟨b, hb, bound⟩ := ((w X).mp hx).2
    obtain ⟨n, T, hn, hnb, hTX, big, _⟩ := many b hb
    have large := (sp_big_mono_l I Z big hTX).2.resolve_left (fun h => h A hA)
    obtain ⟨_, hbn⟩ := ZF.exists_inclusionInjection Z I (ge hb hn hnb)
    exact large (fun V hv => (bound V hv).elim fun R ⟨hR, _, h⟩ =>
      ⟨R, hR, ZF.exists_compositionInjection Z I h hbn⟩)

/-- 这个实际包列的任一无界子列都迫使包含它的集合为扩张理想正集。 -/
structure Sp_spread_d (ω W P J E D : M.Domain) : Prop where
  graph : M.IsSetFunctionFromTo I D ω P
  finite : ∀ n T, M.PairMember I n T D → Finite_d I ω T ∧ ∃ x, M.mem x T
  late : ∀ n T, M.PairMember I n T D → ∀ x, M.mem x T → ¬ M.mem x n
  successive : ∀ i j T U, M.mem i j → M.PairMember I i T D → M.PairMember I j U D →
    ∀ x, M.mem x T → ∀ y, M.mem y U → M.mem x y
  positive : ∀ X, M.MemberSubset X W →
    (∀ b, M.mem b ω → ∃ n T, ¬ M.mem n b ∧ M.PairMember I n T D ∧ M.MemberSubset T X) →
    ¬ Id_fin_extend_d I ω W J E X

/-- 按 Y 上正迹的旧成员只有有限多个或有无限多个这两种情形建包列。 -/
theorem sp_positive_packets_l (Z : M.Models ZFC) {ω W B Y E P J} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (mode : Sp_cut_mode_d I ω W B J)
    (hW : M.MemberSubset W ω) (hJ : Id_base_d W J)
    (hfin : ∀ X, M.MemberSubset X W → Finite_d I ω X → M.mem X J)
    (ad : Fe_ad_d I ω E) (hY : M.MemberSubset Y W)
    (pos : ¬ Id_fin_extend_d I ω W J E Y) :
    ∃ D, Sp_spread_d I ω W P J E D ∧ ∀ n T, M.PairMember I n T D → M.MemberSubset T Y := by
  classical
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let o := hω.isOrdinal K
  let φ : UnarySchema 2 := {code := closedₛ (sp_hit_m (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => Y, fun _ => Y⟩ : Env M 1).push J
  obtain ⟨H, hH⟩ := ZF.separation_exists_d z φ ρ E
  have hh e : M.mem e H ↔ M.mem e E ∧ Sp_hit_d Y J e :=
    (hH e).trans (and_congr_right fun _ => by exact readₛ sp_hit_sat_l ..)
  have small_trace {X e} (h : Id_trace_small_d J X e) : ¬ Sp_hit_d X J e := by
    obtain ⟨U, hu, h⟩ := h
    rintro ⟨T, ht, hT⟩
    exact ht (hJ.2.2.1 U T hu (fun x hx => h x ((hT x).mp hx).1 ((hT x).mp hx).2))
  have finite_cover {X F} (hX : M.MemberSubset X W) (hF : Finite_d I ω F)
      (hFE : M.MemberSubset F E) (cover : Id_cover_d J F X) :=
    id_fin_support_l I z hω hJ hX hF hFE cover
      (fun e a he ha ne => fe_orth_trace_l I z hfin (ad.2 e he a ha ne))
  have finish {D V F} (hD : M.IsSetFunctionFromTo I D ω P) (sub : M.MemberSubset V Y)
      (row : ∀ n T, M.PairMember I n T D → Sp_packet_stage_d I ω B V F n T)
      (inc : ∀ i j T U, M.mem i j → M.PairMember I i T D → M.PairMember I j U D →
        ∀ x, M.mem x T → ∀ y, M.mem y U → M.mem x y)
      (p : ∀ X, M.MemberSubset X W →
        (∀ b, M.mem b ω → ∃ n T, ¬ M.mem n b ∧ M.PairMember I n T D ∧ M.MemberSubset T X) →
        ¬ Id_fin_extend_d I ω W J E X) :
      ∃ D, Sp_spread_d I ω W P J E D ∧ ∀ n T, M.PairMember I n T D → M.MemberSubset T Y :=
    ⟨D, ⟨hD, fun n T hn => ⟨(row n T hn).1, (row n T hn).2.1.1⟩,
      fun n T hn x hx => ((row n T hn).2.2.1 x hx).2, inc, p⟩,
      fun n T hn x hx => sub x ((row n T hn).2.2.1 x hx).1⟩
  by_cases fin : Finite_d I ω H
  · obtain ⟨U, hU⟩ := KP.exists_union K H
    obtain ⟨V, hV⟩ := KP.difference_exists_d K U Y
    have sub x (hx : M.mem x V) : M.mem x Y := ((hV x).mp hx).1
    have hw x (hx : M.mem x V) := hY x (sub x hx)
    have vp (h : M.mem V J) : False := by
      apply pos ⟨hY, H, fin, fun e he => ((hh e).mp he).1, V, h, fun x hx => ?_⟩
      exact (Classical.em (M.mem x U)).elim (fun hu => Or.inr ((hU x).mp hu))
        (fun hu => Or.inl ((hV x).mpr ⟨hx, hu⟩))
    obtain ⟨O, hO⟩ := KP.exists_empty K
    obtain ⟨D, hD, row, inc⟩ := sp_packet_run_l I Z hω hP mode hW hJ hfin hw vp
      ⟨fun y hy => (hO y hy).elim, fun i x y ⟨p, _, hp⟩ => (hO p hp).elim⟩
      (fun i e ⟨p, _, hp⟩ => (hO p hp).elim)
    refine_balance [finish]
    intro X hX many h
    obtain ⟨T, hT⟩ := KP.intersection_exists_d K X V
    have hTW x (hx : M.mem x T) := hX x ((hT x).mp hx).1
    have no : ¬ M.mem T J := sp_packets_positive_l I z hω mode hW hTW (by
      intro b hb
      obtain ⟨n, A, hnb, hnA, hAX⟩ := many b hb
      have r := row n A hnA
      exact ⟨n, A, hD.input_mem_of_pairMember hnA, hnb,
        (fun x hx => (hT x).mpr ⟨hAX x hx, (r.2.2.1 x hx).1⟩), r.2.1, fun x hx => (r.2.2.1 x hx).2⟩)
    obtain ⟨_, F, hf, hFE, cover⟩ := h
    have cov : Id_cover_d J F T := cover.elim fun R ⟨hr, h⟩ => ⟨R, hr, fun x hx => h x ((hT x).mp hx).1⟩
    obtain ⟨S, hs, _, _, R, hr, cover⟩ := finite_cover hTW hf hFE cov
    have traces e (he : M.mem e E) : Id_trace_small_d J T e := by
      by_cases heH : M.mem e H
      · obtain ⟨Z, _, hZ⟩ := hJ.2.1
        exact ⟨Z, hZ, fun x hx hxe =>
          (((hV x).mp ((hT x).mp hx).2).2 ((hU x).mpr ⟨e, heH, hxe⟩)).elim⟩
      · obtain ⟨Z, hZ⟩ := KP.intersection_exists_d K Y e
        have hz : M.mem Z J := Classical.byContradiction (fun h => heH ((hh e).mpr ⟨he, Z, h, hZ⟩))
        exact ⟨Z, hz, fun x hx hxe => (hZ x).mpr ⟨sub x ((hT x).mp hx).2, hxe⟩⟩
    exact no (hJ.2.2.1 R T hr (fun x hx => (cover x hx).resolve_right (fun ⟨e, he, _⟩ =>
      ((hs e).mp he).2 (traces e ((hs e).mp he).1))))
  · obtain ⟨κ, hκ, eq⟩ := ZFC.cardinal_rep_l I Z H
    have sub : M.MemberSubset ω κ := by
      rcases KP.ordinal_trichotomy_l K o hκ.1 with rfl | h | h
      · exact fun _ h => h
      · exact hκ.1.transitive ω h
      · obtain ⟨_, g⟩ := eq.symm z I
        exact (fin ⟨κ, h, _, g.1⟩).elim
    obtain ⟨_, inj⟩ := ZF.exists_inclusionInjection z I sub
    obtain ⟨_, g⟩ := eq
    obtain ⟨F, hf⟩ := ZF.exists_compositionInjection z I inj g.1
    have yp : ¬ M.mem Y J := by
      intro h
      obtain ⟨O, hO⟩ := KP.exists_empty K
      exact pos ⟨hY, O, ZF.finite_empty_l I z hω hO, fun x hx => (hO x hx).elim,
        Y, h, fun _ hx => Or.inl hx⟩
    obtain ⟨D, hD, row, inc⟩ := sp_packet_run_l I Z hω hP mode hW hJ hfin hY yp hf.1.1
      (fun i e hi => ((hh e).mp (hf.1.output_mem_of_pairMember hi)).2)
    apply finish hD (fun _ h => h) row inc
    intro X hX many ⟨_, G, hg, hGE, cover⟩
    obtain ⟨S, hs, _, fs, _⟩ := finite_cover hX hg hGE cover
    have hFS e (he : M.mem e H) (hfe : ∃ i, M.PairMember I i e F) : M.mem e S := by
      obtain ⟨i, hfi⟩ := hfe
      have hi := hf.1.input_mem_of_pairMember hfi
      obtain ⟨T, hT⟩ := KP.intersection_exists_d K X e
      have hTW x (hx : M.mem x T) := hX x ((hT x).mp hx).1
      have no : ¬ M.mem T J := sp_packets_positive_l I z hω mode hW hTW (by
        intro b hb
        have max : ∃ j, M.mem j ω ∧ M.MemberSubset b j ∧ M.MemberSubset i j := by
          rcases o.compare_eq_l z.1 hb hi with rfl | h | h
          · exact ⟨b, hb, fun _ h => h, fun _ h => h⟩
          · exact ⟨i, hi, (o.mem hi).transitive b h, fun _ h => h⟩
          · exact ⟨b, hb, fun _ h => h, (o.mem hb).transitive i h⟩
        obtain ⟨j, hj, hbj, hij⟩ := max
        obtain ⟨n, A, hn', hnA, hAX⟩ := many j hj
        have hn := hD.input_mem_of_pairMember hnA
        have hin : Ev_ord_le_d i n := (o.compare_eq_l z.1 hi hn).elim Or.inr
          (fun h => Or.inl (h.resolve_right (fun h => hn' (hij n h))))
        obtain ⟨U, hUA, hUe, big⟩ := (row n A hnA).2.2.2 i e hin hfi
        exact ⟨n, U, hn, fun h => hn' (hbj n h),
          (fun x hx => (hT x).mpr ⟨hAX x (hUA x hx), hUe x hx⟩),
          big, fun x hx => ((row n A hnA).2.2.1 x (hUA x hx)).2⟩)
      exact (hs e).mpr ⟨((hh e).mp he).1, fun h => small_trace h ⟨T, no, hT⟩⟩
    have fS : M.IsSetInjectionFromTo I F ω S :=
      ⟨⟨hf.1.1, hf.1.2.1, fun i hi => (hf.1.2.2 i hi).imp fun e ⟨he, hie⟩ =>
        ⟨hFS e he ⟨i, hie⟩, hie⟩⟩, hf.2⟩
    obtain ⟨n, hn, _, g⟩ := fs
    balance [ZF.omega_not_le_finite_l, ZF.exists_compositionInjection]


end YesMetaZFC.SetTheory.Combinatorics

