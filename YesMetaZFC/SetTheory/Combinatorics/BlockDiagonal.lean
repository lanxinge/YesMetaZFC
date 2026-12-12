import YesMetaZFC.SetTheory.Combinatorics.BlockWidth
import YesMetaZFC.SetTheory.Combinatorics.PacketSelection

/-! # 递减块宽正集的对角抽取

先在每行保留一个余有限的共同正交尾部，再挑选该行足够宽的一块。
伪交的有限误差由内部有限前缀的有限并给出。
-/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project Ideal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Bl_pick_d / bl_pick_m (B C R i T) in M using I :=
  ⟪∃ A V, Formula.satisfies_orderedPairMem_iff(i, A, C) ∧ V ∈ B ∧
    ¬ Formula.satisfies_cardinalLessOrEqual_iff(T, i) ∧ (∀ x, x ∈ T ↔ x ∈ A ∧ x ∈ R ∧ x ∈ V)⟫

private set_predicate Bl_point_d / bl_point_m (B C R i x) in M using I :=
  ⟪∃ T, Bl_pick_d(B, C, R, i, T) ∧ x ∈ T⟫

private set_predicate Bl_min_pick_d / bl_min_pick_m (B C R i T) in M using I :=
  ⟪Bl_pick_d(B, C, R, i, T) ∧ ∃ x ∈ T, ∀ y ∈ x, ¬ Bl_point_d(B, C, R, i, y)⟫

private set_predicate Bl_hit_d / bl_hit_m (ω F x) in M using I :=
  ⟪∃ i ∈ ω, ∃ T, Formula.satisfies_orderedPairMem_iff(i, T, F) ∧ x ∈ T⟫

/-- 逐行取共同正交尾部中的完整包，再用递减目标列估计早期误差。 -/
private theorem bl_diag_take_l (Z : M.Models ZF) {ω W B P C Y R E} (hω : M.IsOmega ω)
    (hBF : ∀ A, M.mem A B → Finite_d I ω A)
    (hBD : ∀ A V, M.mem A B → M.mem V B → A ≠ V → ∀ x, M.mem x A → ¬ M.mem x V)
    (hP : M.IsPowerSetOf P ω) (hC : M.IsSetFunctionFromTo I C ω P)
    (hY : M.IsSetFunctionFromTo I Y ω P)
    (sub : ∀ i X A, M.PairMember I i X C → M.PairMember I i A Y → M.MemberSubset X A)
    (hw : ∀ i A, M.PairMember I i A Y → M.MemberSubset A W)
    (hdec : ∀ i j A A', M.mem i j → M.PairMember I i A Y → M.PairMember I j A' Y → M.MemberSubset A' A)
    (hnat : M.MemberSubset R ω) (ho : ∀ e, M.mem e E → Fe_orth_d I ω R e)
    (packet : ∀ i, M.mem i ω → ∃ T, Bl_pick_d I B C R i T) :
    ∃ Q, M.MemberSubset Q W ∧ ¬ Bl_width_d I ω B Q ∧
      (∀ i A, M.PairMember I i A Y → Fe_subset_d I ω Q A) ∧
      ∀ e, M.mem e E → Fe_orth_d I ω Q e := by
  let K := ZF.modelsKP Z
  let φ : BinarySchema 3 := {code := closedₛ (bl_min_pick_m (𝒞 := 𝒞)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => B, fun _ => B⟩ : Env M 1).push C).push R
  have read i T : φ.denote ρ i T ↔ Bl_min_pick_d I B C R i T := readₛ bl_min_pick_sat_l I Z.1 _ _ _ _ _ _
  have nat {i T} (h : Bl_pick_d I B C R i T) : M.MemberSubset T ω := by
    obtain ⟨_, _, _, _, _, ht⟩ := h
    exact fun x hx => hnat x ((ht x).mp hx).2.1
  obtain ⟨F, FF, hf⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := P) (by
    intro i hi
    obtain ⟨T, ht⟩ := packet i hi
    have hn : ¬ M.CardinalLessOrEqual I T i := by
      obtain ⟨_, _, _, _, h, _⟩ := ht
      exact h
    have hne : ∃ x, M.mem x T := Classical.byContradiction fun h => hn
      (ZF.exists_inclusionInjection Z I (fun x hx => (h ⟨x, hx⟩).elim))
    obtain ⟨x, hx⟩ := hne
    let θ : UnarySchema 4 := {code := closedₛ (bl_point_m (𝒞 := 𝒞)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
    have sat y : θ.denote (ρ.push i) y ↔ Bl_point_d I B C R i y := readₛ bl_point_sat_l I Z.1 _ _ _ _ _ _
    obtain ⟨D, hD⟩ := ZF.separation_exists_d Z θ (ρ.push i) ω
    have hD' y := (hD y).trans (and_congr_right fun _ => sat y)
    obtain ⟨y, hy, hm⟩ := KP.mem_minimal_exists_d K ⟨x, (hD' x).mpr ⟨nat ht x hx, T, ht, hx⟩⟩
    obtain ⟨hyω, S, hs, hyS⟩ := (hD' y).mp hy
    exact ⟨S, (read i S).mpr ⟨hs, y, hyS, fun z hz he =>
      hm z ((hD' z).mpr ⟨hω.transitive K y hyω z hz, he⟩) hz⟩⟩) (by
    intro i _ T U h g
    obtain ⟨h, x, hx, hm⟩ := (read i T).mp h
    obtain ⟨g, y, hy, hn⟩ := (read i U).mp g
    have eq : x = y := ((hω.isOrdinal K).compare_eq_l Z.1 (nat h x hx) (nat g y hy)).elim id
      (fun h' => (h'.elim (fun hxy => hn x hxy ⟨T, h, hx⟩) (fun hyx => hm y hyx ⟨U, g, hy⟩)).elim)
    subst y
    obtain ⟨A, V, ha, hv, _, ht⟩ := h
    obtain ⟨A', V', ha', hv', _, hu⟩ := g
    have e := hC.1.2 i A A' ha ha'
    subst A'
    have e : V = V' := Classical.byContradiction (fun h =>
      hBD V V' hv hv' h x ((ht x).mp hx).2.2 ((hu x).mp hy).2.2)
    subst V'
    exact Z.1.eq_of_same_members T U (fun z => (ht z).trans (hu z).symm))
    (fun i T _ h => (hP T).mpr (nat ((read i T).mp h).1))
  have pick i T (h : M.PairMember I i T F) := ((read i T).mp ((hf i T).mp h).2).1
  let ψ : UnarySchema 2 := {code := closedₛ (bl_hit_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let η := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push F
  obtain ⟨Q, hQ⟩ := ZF.separation_exists_d Z ψ η R
  have spec x : M.mem x Q ↔ M.mem x R ∧ Bl_hit_d I ω F x :=
    (hQ x).trans (and_congr_right fun _ => by exact readₛ bl_hit_sat_l I _ _ _ _)
  have hit_sub T i (hi : M.mem i ω) (hit : M.PairMember I i T F) : M.MemberSubset T Q := by
    obtain ⟨_, _, _, _, _, ht⟩ := pick i T hit
    exact fun x hx => (spec x).mpr ⟨((ht x).mp hx).2.1, i, hi, T, hit, hx⟩
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, i, _, T, hiT, hx⟩ := (spec x).mp hx
    obtain ⟨A, _, hiA, _, _, ht⟩ := pick i T hiT
    obtain ⟨V, _, hiV⟩ := hY.2.2 i (hC.input_mem_of_pairMember hiA)
    balance [hw, sub, ((ht x).mp hx).1]
  · rintro ⟨n, hn, h⟩
    obtain ⟨T, _, ht⟩ := FF.2.2 n hn
    obtain ⟨_, V, _, hv, hnT, hs⟩ := pick n T ht
    obtain ⟨D, hD, d, hd⟩ := h V hv
    obtain ⟨e, he⟩ := ZF.exists_inclusionInjection Z I (fun x hx =>
      (hD x).mpr ⟨hit_sub T n hn ht x hx, ((hs x).mp hx).2.2⟩)
    balance [hnT, ZF.exists_compositionInjection]
  · intro n A hnA
    have hn := hY.input_mem_of_pairMember hnA
    obtain ⟨S, hS, hs⟩ := fe_prefix_range_l I Z hω hn FF
    obtain ⟨D, _, hD, cover⟩ := fe_finite_cover_l I Z hω hS (fun T hT => by
      obtain ⟨i, _, hit⟩ := (hs T).mp hT
      obtain ⟨_, V, _, hv, _, hT⟩ := pick i T hit
      exact ⟨(hP T).mp (FF.output_mem_of_pairMember hit),
        ZF.finite_subset_l I Z (hBF V hv) (fun x hx => ((hT x).mp hx).2.2)⟩)
    refine ⟨D, hD, fun x hx => ?_⟩
    obtain ⟨_, i, hi, T, hit, hxT⟩ := (spec x).mp hx
    obtain ⟨A', _, hiA', _, _, hT⟩ := pick i T hit
    obtain ⟨V, _, hiV⟩ := hY.2.2 i hi
    have hxV := sub i A' V hiA' hiV x ((hT x).mp hxT).1
    rcases (hω.isOrdinal K).compare_eq_l Z.1 hi hn with h | h | h
    · subst i
      exact Or.inl (hY.1.2 n V A hiV hnA ▸ hxV)
    · exact Or.inr (cover T ((hs T).mpr ⟨i, h, hit⟩) x hxT)
    · exact Or.inl (hdec n i A V h hnA hiV x hxV)
  · intro e he
    obtain ⟨D, hD, hd⟩ := ho e he
    exact ⟨D, hD, fun x hx => hd x ((spec x).mp hx).1⟩

/-- 递减的块宽正集若逐行正交，则有块宽正的共同正交伪交。 -/
theorem bl_diag_extract_l (Z : M.Models ZF) {ω W B P N C E κ a} (hω : M.IsOmega ω)
    (hBF : ∀ A, M.mem A B → Finite_d I ω A)
    (hBD : ∀ A V, M.mem A B → M.mem V B → A ≠ V → ∀ x, M.mem x A → ¬ M.mem x V)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (hC : M.IsSetFunctionFromTo I C ω P)
    (hb : Ev_b_d I ω N κ) (hκ : M.IsOrdinal κ) (ha : M.mem a κ) (hE : M.CardinalLessOrEqual I E a)
    (hpos : ∀ i A, M.PairMember I i A C → M.MemberSubset A W ∧ ¬ Bl_width_d I ω B A)
    (hdec : ∀ i j A A', M.mem i j → M.PairMember I i A C → M.PairMember I j A' C → M.MemberSubset A' A)
    (horth : ∀ e, M.mem e E → ∀ i A, M.PairMember I i A C → Fe_orth_d I ω A e) :
    ∃ Q, M.MemberSubset Q W ∧ ¬ Bl_width_d I ω B Q ∧
      (∀ i A, M.PairMember I i A C → Fe_subset_d I ω Q A) ∧
      ∀ e, M.mem e E → Fe_orth_d I ω Q e := by
  let K := ZF.modelsKP Z
  obtain ⟨_, R, _, hR, hr, ho⟩ := fe_diag_union_l I Z hω hP hN hC hb hκ ha hE horth
  obtain ⟨J, hJ, hw, hfin⟩ := bl_width_ideal_l I Z hω W B
  have packet i (hi : M.mem i ω) : ∃ T, Bl_pick_d I B C R i T := by
    obtain ⟨A, _, hiA⟩ := hC.2.2 i hi
    obtain ⟨D, hD⟩ := KP.difference_exists_d K R A
    obtain ⟨Y, hY⟩ := KP.intersection_exists_d K A R
    obtain ⟨hAW, hp⟩ := hpos i A hiA
    have hDJ := hfin D (fun x hx => hAW x ((hD x).mp hx).1) ((fe_subset_iff_diff_l I Z hD).mp (hr i A hiA))
    have hy : ¬ Bl_bound_d I B Y i := by
      intro hy
      have hYJ := (hw Y).mpr ⟨fun x hx => hAW x ((hY x).mp hx).1, i, hi, hy⟩
      obtain ⟨U, hu, hU⟩ := hJ.2.2.2 D Y hDJ hYJ
      have hAJ := hJ.2.2.1 U A hu (fun x hx => (hU x).mpr (by
        classical
        by_cases h : M.mem x R
        · exact Or.inr ((hY x).mpr ⟨hx, h⟩)
        · exact Or.inl ((hD x).mpr ⟨hx, h⟩)))
      exact hp ((hw A).mp hAJ).2
    have hex : ∃ V T, M.mem V B ∧ ¬ M.CardinalLessOrEqual I T i ∧
        (∀ x, M.mem x T ↔ M.mem x Y ∧ M.mem x V) := Classical.byContradiction fun h =>
      hy (fun V hv => by
        obtain ⟨T, hT⟩ := KP.intersection_exists_d K Y V
        exact ⟨T, hT, Classical.byContradiction (fun ht => h ⟨V, T, hv, ht, hT⟩)⟩)
    obtain ⟨V, T, hv, ht, hT⟩ := hex
    exact ⟨T, A, V, hiA, hv, ht, fun x => (hT x).trans ((and_congr_left fun _ => hY x).trans and_assoc)⟩
  exact bl_diag_take_l I Z hω hBF hBD hP hC hC
    (fun i A V hiA hiV x hx => hC.1.2 i A V hiA hiV ▸ hx)
    (fun i A hiA => (hpos i A hiA).1) hdec (fun x hx => ((hR x).mp hx).1) ho packet

/-- 每行只需足够大的有限包；在共同截断以后仍选取整包。 -/
theorem bl_diag_packets_l (Z : M.Models ZF) {ω W B P N C Y E κ a} (hω : M.IsOmega ω)
    (hBF : ∀ A, M.mem A B → Finite_d I ω A)
    (hBD : ∀ A V, M.mem A B → M.mem V B → A ≠ V → ∀ x, M.mem x A → ¬ M.mem x V)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω)
    (hC : M.IsSetFunctionFromTo I C ω P) (hY : M.IsSetFunctionFromTo I Y ω P)
    (hb : Ev_b_d I ω N κ) (hκ : M.IsOrdinal κ) (ha : M.mem a κ) (hE : M.CardinalLessOrEqual I E a)
    (sub : ∀ i X A, M.PairMember I i X C → M.PairMember I i A Y → M.MemberSubset X A)
    (hw : ∀ i A, M.PairMember I i A Y → M.MemberSubset A W)
    (hdec : ∀ i j A A', M.mem i j → M.PairMember I i A Y → M.PairMember I j A' Y → M.MemberSubset A' A)
    (horth : ∀ e, M.mem e E → ∀ i A, M.PairMember I i A C → Fe_orth_d I ω A e)
    (large : ∀ i A, M.PairMember I i A C → ∀ b, M.mem b ω →
      ∃ V T, M.mem V B ∧ ¬ M.CardinalLessOrEqual I T i ∧
        ∀ x, M.mem x T → M.mem x A ∧ M.mem x V ∧ ¬ M.mem x b) :
    ∃ Q, M.MemberSubset Q W ∧ ¬ Bl_width_d I ω B Q ∧
      (∀ i A, M.PairMember I i A Y → Fe_subset_d I ω Q A) ∧
      ∀ e, M.mem e E → Fe_orth_d I ω Q e := by
  let K := ZF.modelsKP Z
  obtain ⟨_, R, _, hR, hr, ho⟩ := fe_diag_union_l I Z hω hP hN hC hb hκ ha hE horth
  refine bl_diag_take_l I Z hω hBF hBD hP hC hY sub hw hdec (fun x hx => ((hR x).mp hx).1) ho ?_
  intro i hi
  obtain ⟨A, hA, hiA⟩ := hC.2.2 i hi
  obtain ⟨b, hb, tail⟩ := (fe_subset_tail_l I Z hω ((hP A).mp hA)).mp (hr i A hiA)
  obtain ⟨V, T, hV, hsize, hT⟩ := large i A hiA b hb
  obtain ⟨S, hS⟩ := KP.intersection_exists_d K A R
  obtain ⟨U, hU⟩ := KP.intersection_exists_d K S V
  have hu x : M.mem x U ↔ M.mem x A ∧ M.mem x R ∧ M.mem x V :=
    ((hU x).trans (and_congr_left fun _ => hS x)).trans and_assoc
  obtain ⟨_, hTU⟩ := ZF.exists_inclusionInjection Z I (fun x hx => by
    obtain ⟨hxa, hxv, hxb⟩ := hT x hx
    exact (hu x).mpr ⟨hxa, tail x hxa hxb, hxv⟩)
  exact ⟨U, A, V, hiA, hV, fun ⟨_, h⟩ => hsize (ZF.exists_compositionInjection Z I hTU h), hu⟩

end YesMetaZFC.SetTheory.Combinatorics
