import YesMetaZFC.SetTheory.Combinatorics.NextPoint
import YesMetaZFC.SetTheory.Combinatorics.BlockGrid
import YesMetaZFC.SetTheory.Combinatorics.GreedyColor
import YesMetaZFC.SetTheory.Combinatorics.SplittingFusion
import YesMetaZFC.SetTheory.Card.SmallBound

/-! # 有界块宽避让中的图与颜色类 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project Ideal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Bg_edge_d / bg_edge_m (F e i n) in M using I :=
  ⟪i ∈ n ∧ ∃ x ∈ e, Bg_point_d(F, n, i, x)⟫

private set_predicate Bg_witness_d / bg_witness_m (F e n i x) in M using I :=
  ⟪x ∈ e ∧ Bg_point_d(F, n, i, x)⟫

private set_predicate Bg_min_d / bg_min_m (F e n i x) in M using I :=
  ⟪Bg_witness_d(F, e, n, i, x) ∧ ∀ y ∈ x, ¬ Bg_witness_d(F, e, n, i, y)⟫

set_predicate Bg_color_d / bg_color_m (ω F e f) in M using I :=
  ⟪∃ k ∈ ω, Formula.satisfies_isFunctionFromTo_iff(f, ω, k) ∧ ∀ i n c,
    Bg_edge_d(F, e, i, n) → Formula.satisfies_orderedPairMem_iff(i, c, f) →
    ¬ Formula.satisfies_orderedPairMem_iff(n, c, f)⟫

/-- 每条在前边在相应列中有一个见证点；不同列的见证点互异。 -/
theorem bg_color_l (Z : M.Models ZF) {ω W B Q F C e X} (hω : M.IsOmega ω)
    (hB : Bl_family_d I ω W B) (layout : Bg_layout_d I ω Q B F C)
    (hX : ∀ x, M.mem x X ↔ M.mem x Q ∧ M.mem x e) (small : Bl_width_d I ω B X) :
    ∃ f, Bg_color_d I ω F e f := by
  let K := ZF.modelsKP Z
  let o := hω.isOrdinal K
  obtain ⟨m, hm, bound⟩ := small
  obtain ⟨k, hk, hkω⟩ := hω.1.2 m hm
  let φ : BinarySchema 2 := {code := closedₛ (bg_edge_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => F, fun _ => F⟩ : Env M 1).push e
  have sat i n : φ.denote ρ i n ↔ Bg_edge_d I F e i n := readₛ bg_edge_sat_l I ..
  obtain ⟨G, _, hG⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ ω
  obtain ⟨f, hf, proper⟩ := gc_greedy_l I Z hω hm hk (G := G) (by
    intro n hn
    let ψ : UnarySchema 3 := {code := closedₛ (bg_edge_m (𝒞 := 𝒞) (.bound 3) (.bound 2) .newest (.bound 1))}
    obtain ⟨A, hA⟩ := ZF.separation_exists_d Z ψ (ρ.push n) n
    have aa i : M.mem i A ↔ Bg_edge_d I F e i n := by
      have r : ψ.denote (ρ.push n) i ↔ Bg_edge_d I F e i n := readₛ bg_edge_sat_l I ..
      exact (hA i).trans ⟨fun h => r.mp h.2, fun h => ⟨h.1, r.mpr h⟩⟩
    obtain ⟨V, hVB, hV⟩ := layout.blocks.1.2.2 n hn
    obtain ⟨T, hT, hTm⟩ := bound V hVB
    let χ : BinarySchema 3 := {code := closedₛ (bg_min_m (𝒞 := 𝒞)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
    let η := ρ.push n
    have read i x : χ.denote η i x ↔ Bg_min_d I F e n i x := readₛ bg_min_sat_l I ..
    have nat i x (hx : Bg_witness_d I F e n i x) : M.mem x ω :=
      hB.1 x ((hB.2.2 V hVB).1 x (bg_point_read_l I layout hV hx.2).2.1)
    obtain ⟨_, hAT⟩ := ZF.exists_setInjectionFromTo_of_denote Z I χ η (source := A) (target := T) (by
      intro i hi
      obtain ⟨_, x, he, hx⟩ := (aa i).mp hi
      let θ : UnarySchema 4 := {code := closedₛ (bg_witness_m (𝒞 := 𝒞)
        (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
      have r y : θ.denote (η.push i) y ↔ Bg_witness_d I F e n i y := readₛ bg_witness_sat_l I ..
      obtain ⟨y, _, hy, hmin⟩ := ZF.ordinal_min_l Z θ (η.push i) (o.mem (nat i x ⟨he, hx⟩))
        ((r x).mpr ⟨he, hx⟩)
      exact ⟨y, (read i y).mpr ⟨(r y).mp hy, fun z hz h => hmin z hz ((r z).mpr h)⟩⟩) (by
      intro i _ x y hx hy
      obtain ⟨hx, hxm⟩ := (read i x).mp hx
      obtain ⟨hy, hym⟩ := (read i y).mp hy
      rcases o.compare_eq_l Z.1 (nat i x hx) (nat i y hy) with e | h | h
      · exact e
      · exact (hym x h hx).elim
      · exact (hxm y h hy).elim)
      (fun i x _ h => by
        have ⟨he, hx⟩ := ((read i x).mp h).1
        have ⟨hq, hv, _⟩ := bg_point_read_l I layout hV hx
        exact (hT x).mpr ⟨(hX x).mpr ⟨hq, he⟩, hv⟩)
      (fun i j x _ _ hi hj => (bg_point_read_l I layout hV ((read i x).mp hi).1.2).2.2 j
        ((read j x).mp hj).1.2)
    obtain ⟨_, hg⟩ := hTm
    refine ⟨A, ZF.exists_compositionInjection Z I hAT hg, fun i => (aa i).trans ?_⟩
    exact ⟨fun h => ⟨h.1, (hG i n).mpr ⟨o.transitive n hn i h.1, hn, (sat i n).mpr h⟩⟩,
      fun h => (sat i n).mp ((hG i n).mp h.2).2.2⟩)
  refine ⟨f, k, hkω, hf, fun i n c h hi hn => ?_⟩
  exact proper i n c h.1 ((hG i n).mpr ⟨o.transitive n (hf.input_mem_of_pairMember hn) i h.1,
    hf.input_mem_of_pairMember hn, (sat i n).mpr h⟩) hi hn

set_predicate Bg_fiber_d / bg_fiber_m (f c A) in M using I :=
  ⟪∀ i, i ∈ A ↔ Formula.satisfies_orderedPairMem_iff(i, c, f)⟫

private set_predicate Bg_class_d / bg_class_m (D e c A) in M using I :=
  ⟪∃ f, Formula.satisfies_orderedPairMem_iff(e, f, D) ∧ Bg_fiber_d(f, c, A)⟫

private set_predicate Bg_family_d / bg_family_m (ω E D A) in M using I :=
  ⟪∃ e ∈ E, ∃ c ∈ ω, Bg_class_d(D, e, c, A)⟫

private set_predicate Bg_family_index_d / bg_family_index_m (D p A) in M using I :=
  ⟪∃ e c, OrderedPairConvention.Interpretation.satisfies_code_iff(p, e, c) ∧ Bg_class_d(D, e, c, A)⟫

/-- 收集所有颜色类；证书给出从 E×ω 到该族的模型内满射。 -/
theorem bg_family_l (Z : M.Models ZF) {ω E D P Ω K} (hP : M.IsPowerSetOf P ω)
    (hD : M.IsSetFunctionFromTo I D E K) (hΩ : M.IsCartesianProduct I Ω E ω)
    (hd : ∀ e f, M.PairMember I e f D → ∀ i c, M.PairMember I i c f → M.mem i ω) :
    ∃ H g, M.MemberSubset H P ∧ M.IsSetFunctionFromTo I g Ω H ∧ M.IsSetSurjectiveOnto I g Ω H ∧
      ∀ e f c, M.PairMember I e f D → M.mem c ω → ∃ A, M.mem A H ∧ Bg_fiber_d I f c A := by
  let φ : UnarySchema 3 := {code := closedₛ (bg_family_m (𝒞 := 𝒞)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push E).push D
  obtain ⟨H, hH⟩ := ZF.separation_exists_d Z φ ρ P
  have hh A : M.mem A H ↔ M.mem A P ∧ Bg_family_d I ω E D A :=
    (hH A).trans (and_congr_right fun _ => by exact readₛ bg_family_sat_l I ..)
  have fiber f c (h : ∀ i, M.PairMember I i c f → M.mem i ω) : ∃ A, Bg_fiber_d I f c A := by
    let θ : UnarySchema 2 := {code := closedₛ (Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 2))}
    let η := (⟨fun _ => f, fun _ => f⟩ : Env M 1).push c
    have sat i : θ.denote η i ↔ M.PairMember I i c f := readₛ Formula.satisfies_orderedPairMem_iff I ..
    obtain ⟨A, hA⟩ := ZF.separation_exists_d Z θ η ω
    exact ⟨A, fun i => (hA i).trans ⟨fun h => sat i |>.mp h.2, fun hx => ⟨h i hx, (sat i).mpr hx⟩⟩⟩
  let ψ : BinarySchema 1 := {code := closedₛ (bg_family_index_m (𝒞 := 𝒞)
    (.bound 2) (.bound 1) .newest)}
  let η : Env M 1 := ⟨fun _ => D, fun _ => D⟩
  have sat p A : ψ.denote η p A ↔ Bg_family_index_d I D p A :=
    readₛ bg_family_index_sat_l I ..
  obtain ⟨g, hg, map⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ η (source := Ω) (target := H) (by
    intro p hp
    obtain ⟨e, he, c, hcw, hp⟩ := (hΩ p).mp hp
    obtain ⟨f, _, hf⟩ := hD.2.2 e he
    obtain ⟨A, hA⟩ := fiber f c (fun i h => hd e f hf i c h)
    exact ⟨A, (sat p A).mpr ⟨e, c, hp, f, hf, hA⟩⟩) (by
    intro p _ A B hA hB
    obtain ⟨e, c, hp, f, hf, hA⟩ := (sat p A).mp hA
    obtain ⟨e', c', hp', g, hg, hB⟩ := (sat p B).mp hB
    obtain ⟨rfl, rfl⟩ := I.injective hp hp'
    have e := hD.1.2 _ f g hf hg
    subst g
    exact Z.1.eq_of_same_members A B (fun i => (hA i).trans (hB i).symm)) (by
    intro p A hp h
    obtain ⟨e, c, hp', f, hf, hA⟩ := (sat p A).mp h
    obtain ⟨e', he', c', hc', hp⟩ := (hΩ p).mp hp
    obtain ⟨rfl, rfl⟩ := I.injective hp' hp
    exact (hh A).mpr ⟨(hP A).mpr (fun i hi => hd e f hf i c ((hA i).mp hi)),
      e, he', c, hc', f, hf, hA⟩)
  refine ⟨H, g, fun A hA => ((hh A).mp hA).1, hg, fun A hA => ?_, fun e f c hf hc => ?_⟩
  · obtain ⟨_, e, he, c, hc, f, hf, h⟩ := (hh A).mp hA
    obtain ⟨p, hp⟩ := I.total e c
    have hpΩ := (hΩ p).mpr ⟨e, he, c, hc, hp⟩
    exact ⟨p, hpΩ, (map p A).mpr ⟨hpΩ, (sat p A).mpr ⟨e, c, hp, f, hf, h⟩⟩⟩
  · obtain ⟨A, hA⟩ := fiber f c (fun i h => hd e f hf i c h)
    exact ⟨A, (hh A).mpr ⟨(hP A).mpr (fun i hi => hd e f hf i c ((hA i).mp hi)),
      e, hD.input_mem_of_pairMember hf, c, hc, f, hf, hA⟩, hA⟩

/-- 未被有限染色的任何颜色类分裂的无限集，最终落在其中一个类内。 -/
theorem bg_mono_l (Z : M.Models ZF) {ω S k f} (hω : M.IsOmega ω)
    (hS : M.MemberSubset S ω) (inf : ¬ Finite_d I ω S) (hk : M.mem k ω)
    (hf : M.IsSetFunctionFromTo I f ω k)
    (unsplit : ∀ c A, M.mem c k → Bg_fiber_d I f c A → ¬ Sp_split_d I ω S A) :
    ∃ c A, M.mem c k ∧ Bg_fiber_d I f c A ∧ Fe_subset_d I ω S A := by
  let K := ZF.modelsKP Z
  apply Classical.byContradiction
  intro no
  obtain ⟨P, hP⟩ := ZF.exists_powerSet Z ω
  let θ : UnarySchema 2 := {code := closedₛ (Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 2))}
  let η : Env M 1 := ⟨fun _ => f, fun _ => f⟩
  have fiber c : ∃ A, Bg_fiber_d I f c A := by
    have sat i : θ.denote (η.push c) i ↔ M.PairMember I i c f := readₛ Formula.satisfies_orderedPairMem_iff I ..
    obtain ⟨A, hA⟩ := ZF.separation_exists_d Z θ (η.push c) ω
    exact ⟨A, fun i => (hA i).trans ⟨fun h => (sat i).mp h.2, fun h => ⟨hf.input_mem_of_pairMember h, (sat i).mpr h⟩⟩⟩
  let φ : BinarySchema 1 := {code := closedₛ (bg_fiber_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  have read c A : φ.denote η c A ↔ Bg_fiber_d I f c A := readₛ bg_fiber_sat_l I ..
  let ψ : UnarySchema 2 := {code := closedₛ (Formula.existsMem (.bound 1)
    (bg_fiber_m (𝒞 := 𝒞) (.bound 3) .newest (.bound 1)))}
  obtain ⟨H, hH⟩ := ZF.separation_exists_d Z ψ (η.push k) P
  have hh A : M.mem A H ↔ ∃ c, M.mem c k ∧ Bg_fiber_d I f c A := by
    have r : ψ.denote (η.push k) A ↔ ∃ c, M.mem c k ∧ Bg_fiber_d I f c A := by
      simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, bg_fiber_sat_l I]
      rfl
    exact (hH A).trans ⟨fun h => r.mp h.2, fun h => ⟨(hP A).mpr (fun i hi => by
      obtain ⟨c, _, h⟩ := h
      exact hf.input_mem_of_pairMember ((h i).mp hi)), r.mpr h⟩⟩
  have hfin := ZF.finite_defined_image_l I Z hω
    (⟨k, hk, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ : Finite_d I ω k) φ η
    (fun c _ => (fiber c).imp fun A h => (read c A).mpr h)
    (fun c _ A B hA hB => Z.1.eq_of_same_members A B (fun i => (((read c A).mp hA) i).trans
      ((((read c B).mp hB) i).symm)))
    (fun A => (hh A).trans (exists_congr fun c => and_congr_right fun _ => (read c A).symm))
  obtain ⟨J, hJ, hj⟩ := fe_fin_ideal_l I Z hω ω
  obtain ⟨U, hU, cov⟩ := id_trace_fin_l I Z hω hJ hfin (X := S) (by
    intro A hA
    obtain ⟨c, hc, h⟩ := (hh A).mp hA
    have orth : Fe_orth_d I ω S A := Classical.byContradiction fun ho =>
      unsplit c A hc h ⟨ho, fun hs => no ⟨c, A, hc, h, hs⟩⟩
    obtain ⟨V, hv, h⟩ := fe_orth_trace_l I Z (D := ω) (J := J)
      (fun X hx hX => (hj X).mpr ⟨hx, hX⟩) orth
    exact ⟨V, hv, fun i hi ha => h i (hS i hi) hi ha⟩)
  apply inf (ZF.finite_subset_l I Z ((hj U).mp hU).2 ?_)
  intro i hi
  obtain ⟨c, hc, hic⟩ := hf.2.2 i (hS i hi)
  obtain ⟨A, hA⟩ := fiber c
  exact cov i hi ⟨A, (hh A).mpr ⟨c, hc, hA⟩, (hA i).mpr hic⟩


private set_predicate Bg_hop_d / bg_hop_m (S i k) in M :=
  ⟪∃ j, Bg_next_d(S, i, j) ∧ Bg_next_d(S, j, k)⟫

/-- 在未分裂集合中，每次跨两步；左端列具有实际的共尾递增枚举。 -/
private theorem bg_pair_l (Z : M.Models ZFC) {ω S} (hω : M.IsOmega ω)
    (hS : M.MemberSubset S ω) (inf : ¬ Finite_d I ω S) :
    ∃ H, M.IsSetFunctionFromTo I H ω S ∧ ∀ b, M.mem b ω →
      ∃ l i, M.PairMember I l i H ∧ ¬ M.mem i b := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let o := hω.isOrdinal K
  let φ : BinarySchema 1 := {code := closedₛ (bg_hop_m (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => S, fun _ => S⟩
  have sat i k : φ.denote ρ i k ↔ Bg_hop_d S i k := readₛ bg_hop_sat_l ..
  obtain ⟨G, hG, move⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := S) (Y := S) (by
    intro i hi
    obtain ⟨j, hj⟩ := bg_next_l I z hω hS inf i (hS i hi)
    obtain ⟨k, hk⟩ := bg_next_l I z hω hS inf j (hS j hj.1)
    exact ⟨k, hk.1, (sat i k).mpr ⟨j, hj, hk⟩⟩)
  obtain ⟨o₀, _, ho⟩ := hω.1.1
  obtain ⟨r, hr⟩ := bg_next_l I z hω hS inf o₀ ho
  obtain ⟨i, hi, _⟩ := KP.mem_minimal_exists_d K ⟨r, hr.1⟩
  obtain ⟨H, hH, _, step⟩ := ZFC.iterate_l I z hω hG hi
  let η : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  have lt i j : (RelationSchema.membership : BinarySchema 0).denote η i j ↔ M.mem i j := by
    simp only [RelationSchema.membership, schema_eval, Formula.satisfies_mem_iff]
    rfl
  have inc := ZF.rel_chain_l I z RelationSchema.membership η hω hH
    (fun i j k _ _ hk ij jk => (lt i k).mpr ((o.mem (hS k hk)).transitive j ((lt j k).mp jk) i ((lt i j).mp ij)))
    (fun n m i j nm ni mj => by
      obtain ⟨k, hk, hj⟩ := (sat i j).mp (move i j (step n m i j nm ni mj))
      exact (lt i j).mpr ((o.mem (hS j hj.1)).transitive k hj.2.1 i hk.2.1))
  have inj : M.IsSetInjective I H := by
    intro n m i hni hmi
    rcases o.compare_eq_l z.1 (hH.input_mem_of_pairMember hni) (hH.input_mem_of_pairMember hmi) with h | h | h
    · exact h
    · exact (KP.mem_irrefl_d K i ((lt i i).mp (inc n m i i h hni hmi))).elim
    · exact (KP.mem_irrefl_d K i ((lt i i).mp (inc m n i i h hmi hni))).elim
  refine ⟨H, hH, fun b hb => ?_⟩
  apply Classical.byContradiction
  intro no
  apply ZF.omega_not_le_finite_l I z hω b hb
  exact ⟨H, ⟨hH.1, hH.2.1, fun l hl => (hH.2.2 l hl).imp fun i hi =>
    ⟨Classical.byContradiction (fun h => no ⟨l, i, hi.2, h⟩), hi.2⟩⟩, inj⟩

private set_predicate Bg_select_d / bg_select_m (F H S x) in M using I :=
  ⟪∃ l i j, Formula.satisfies_orderedPairMem_iff(l, i, H) ∧ Bg_next_d(S, i, j) ∧ Bg_point_d(F, j, i, x)⟫

/-- 引理 4.2：先对每个窄迹贪心染色，再从共同未分裂集的成对坐标取整列包。 -/
theorem bl_bounded_avoid_l (Z : M.Models ZFC) {ω W B Q E P κ a} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hκ : M.IsCardinal I κ) (hs : Sp_s_d I ω P κ)
    (ha : M.mem a κ) (hE : M.CardinalLessOrEqual I E a) (hB : Bl_family_d I ω W B)
    (hQ : M.MemberSubset Q W) (wide : ¬ Bl_width_d I ω B Q)
    (narrow : ∀ e, M.mem e E → ∃ X, Bl_width_d I ω B X ∧ ∀ x, M.mem x X ↔ M.mem x Q ∧ M.mem x e) :
    ∃ r, M.MemberSubset r Q ∧ ¬ Bl_width_d I ω B r ∧ ∀ e, M.mem e E → Fe_orth_d I ω r e := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let o := hω.isOrdinal K
  obtain ⟨F, C, layout⟩ := bg_layout_l I Z hω hB hQ wide
  let φ : BinarySchema 2 := {code := closedₛ (bg_color_m (𝒞 := 𝒞)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push F
  have sat e f : φ.denote ρ e f ↔ Bg_color_d I ω F e f := readₛ bg_color_sat_l I z.1 ..
  obtain ⟨_, D, hD, d⟩ := ZFC.collect_choice_l I Z φ ρ E (by
    intro e he
    obtain ⟨X, small, hX⟩ := narrow e he
    exact (bg_color_l I z hω hB layout hX small).imp fun f h => (sat e f).mpr h)
  have color e f (hf : M.PairMember I e f D) := (sat e f).mp (d e f hf)
  obtain ⟨Ω, hΩ⟩ := ZF.exists_cartesianProduct z I E ω
  obtain ⟨H, g, HP, hg, onto, fibers⟩ := bg_family_l I z hP hD hΩ (by
    intro e f hf i c hic
    obtain ⟨k, _, f, _⟩ := color e f hf
    exact f.input_mem_of_pairMember hic)
  have wκ := sp_s_gt_omega_l I Z hω hP hκ hs
  obtain ⟨ν, hν, νinf, hαν, _⟩ := ZF.common_cardinal_l I z hκ.1 wκ ha wκ
  obtain ⟨_, fE⟩ := hE
  obtain ⟨_, fν⟩ := hαν
  have small := ZF.ordinal_image_bound_l I z νinf.1.1
    (ZF.infinite_product_l I z hω νinf (ZF.exists_compositionInjection z I fE fν) νinf.2 hΩ) hg onto
  obtain ⟨S, hS, inf, unsplit⟩ := sp_small_unsplit_l I hs hν HP small
  obtain ⟨L, hL, cofinal⟩ := bg_pair_l I Z hω hS inf
  let ψ : UnarySchema 3 := {code := closedₛ (bg_select_m (𝒞 := 𝒞)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  let η := ((⟨fun _ => F, fun _ => F⟩ : Env M 1).push L).push S
  obtain ⟨r, hr⟩ := ZF.separation_exists_d z ψ η Q
  have rr x : M.mem x r ↔ M.mem x Q ∧ Bg_select_d I F L S x :=
    (hr x).trans (and_congr_right fun _ => by exact readₛ bg_select_sat_l I ..)
  refine ⟨r, fun x hx => ((rr x).mp hx).1, ?_, ?_⟩
  · rintro ⟨n, hn, bound⟩
    obtain ⟨l, i, hli, hin⟩ := cofinal n hn
    have hi := hS i (hL.output_mem_of_pairMember hli)
    obtain ⟨j, hj⟩ := bg_next_l I z hω hS inf i hi
    have hjn : M.mem n j := by
      rcases o.compare_eq_l z.1 hn hi with e | h | h
      · exact e ▸ hj.2.1
      · exact (o.mem (hS j hj.1)).transitive i hj.2.1 n h
      · exact (hin h).elim
    obtain ⟨V, hVB, hV⟩ := layout.blocks.1.2.2 j (hS j hj.1)
    obtain ⟨T, hT, tt⟩ := bg_cell_l I z layout hV hj.2.1
    obtain ⟨U, hU, _, hu⟩ := bound V hVB
    obtain ⟨_, g⟩ := hT
    obtain ⟨_, hTU⟩ := ZF.exists_inclusionInjection z I (fun x hx => by
      have p := (tt x).mp hx
      have info := bg_point_read_l I layout hV p
      exact (hU x).mpr ⟨(rr x).mpr ⟨info.1, l, i, j, hli, hj, p⟩, info.2.1⟩)
    obtain ⟨_, hJU⟩ := ZF.exists_compositionInjection z I g.1 hTU
    balance [ZF.finite_ordinal_not_le_l, hS, hj.1, ZF.exists_compositionInjection]
  · intro e he
    obtain ⟨f, _, hf⟩ := hD.2.2 e he
    obtain ⟨k, hk, cf, proper⟩ := color e f hf
    obtain ⟨c, A, hc, hA, U, hU, trim⟩ := bg_mono_l I z hω hS inf hk cf (by
      intro c A hc hA
      obtain ⟨T, hT, ht⟩ := fibers e f c hf (hω.transitive K k hk c hc)
      have eq := z.1.eq_of_same_members A T fun i => (hA i).trans (ht i).symm
      exact eq.symm ▸ unsplit T hT)
    obtain ⟨T, hT⟩ := KP.intersection_exists_d K U ω
    have fin := ZF.finite_subset_l I z hU (fun x hx => ((hT x).mp hx).1)
    obtain ⟨b, hb, bound⟩ := (fe_fin_iff_bound_l I z hω (fun x hx => ((hT x).mp hx).2)).mp fin
    obtain ⟨s, hs⟩ := bg_next_l I z hω hS inf b hb
    obtain ⟨m, hm, hmω⟩ := hω.1.2 s (hS s hs.1)
    obtain ⟨V, hV, vv⟩ := fe_prefix_range_l I z hω hmω layout.blocks.1
    obtain ⟨R, _, hR, cov⟩ := fe_finite_cover_l I z hω hV (fun T hTV => by
      obtain ⟨i, _, hiT⟩ := (vv T).mp hTV
      have h := hB.2.2 T (layout.blocks.1.output_mem_of_pairMember hiT)
      exact ⟨fun x hx => hB.1 x (h.1 x hx), h.2.1⟩)
    refine ⟨R, hR, fun x hx hxe => ?_⟩
    obtain ⟨_, l, i, j, hli, hj, hp⟩ := (rr x).mp hx
    have hiS := hL.output_mem_of_pairMember hli
    have hi := hS i hiS
    have hjω := hS j hj.1
    have hib : M.mem i b := Classical.byContradiction (fun hib => by
      have hjb : ¬ M.mem j b := fun hjb => hib ((o.mem hb).transitive j hjb i hj.2.1)
      have hit t (ht : M.mem t S) (h : ¬ M.mem t b) : M.PairMember I t c f :=
        (hA t).mp ((trim t ht).resolve_right (fun h' => h (bound t ((hT t).mpr ⟨h', hS t ht⟩))))
      exact proper i j c ⟨hj.2.1, x, hxe, hp⟩ (hit i hiS hib) (hit j hj.1 hjb))
    have his := (o.mem (hS s hs.1)).transitive b hs.2.1 i hib
    have hjm : M.mem j m := by
      rcases o.compare_eq_l z.1 hjω (hS s hs.1) with e | h | h
      · exact e.symm ▸ hm.predecessor_mem
      · exact (hm j).mpr (Or.inl h)
      · exact (hj.2.2 s hs.1 his h).elim
    obtain ⟨U, _, hjU⟩ := layout.blocks.1.2.2 j hjω
    exact cov U ((vv U).mpr ⟨j, hjm, hjU⟩) x (bg_point_read_l I layout hjU hp).2.1


end YesMetaZFC.SetTheory.Combinatorics

