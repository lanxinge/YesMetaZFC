import YesMetaZFC.SetTheory.Topology.BoundedImage

/-! # 线序空间的闭区间穷尽 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Descriptive Combinatorics
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Tp_interval_d / tp_interval_m (Y R a b S) in M using I :=
  ⟪∀ x, x ∈ S ↔ x ∈ Y ∧ ¬ Formula.satisfies_orderedPairMem_iff(x, a, R) ∧
    ¬ Formula.satisfies_orderedPairMem_iff(b, x, R)⟫

private set_predicate Tp_band_d / tp_band_m (Y R l u n S) in M using I :=
  ⟪∃ a b, Formula.satisfies_orderedPairMem_iff(n, a, l) ∧ Formula.satisfies_orderedPairMem_iff(n, b, u) ∧
    Tp_interval_d(Y, R, a, b, S)⟫

/-- 从成对的实际端点构造闭区间列，并证明其内部覆盖全空间。 -/
theorem tp_interval_exhaust_l (Z : M.Models ZF) {ω Y σ R l u} (hσ : Top_d Y σ)
    (ord : M.IsSetCodedLinearOrder I R Y) (hl : M.IsSetFunctionFromTo I l ω Y) (hu : M.IsSetFunctionFromTo I u ω Y)
    (rays : ∀ a, M.mem a Y →
      (∃ O, M.mem O σ ∧ ∀ x, M.mem x O ↔ M.mem x Y ∧ M.PairMember I x a R) ∧
      (∃ O, M.mem O σ ∧ ∀ x, M.mem x O ↔ M.mem x Y ∧ M.PairMember I a x R))
    (lower : ∀ i j a b, M.mem i j → M.PairMember I i a l → M.PairMember I j b l → a = b ∨ M.PairMember I b a R)
    (upper : ∀ i j a b, M.mem i j → M.PairMember I i a u → M.PairMember I j b u → a = b ∨ M.PairMember I a b R)
    (cover : ∀ y, M.mem y Y → ∃ n a b, M.PairMember I n a l ∧ M.PairMember I n b u ∧
      M.PairMember I a y R ∧ M.PairMember I y b R) :
    ∃ P B, M.IsSetFunctionFromTo I B ω P ∧ Tp_exhaust_d I Y σ B ∧
      ∀ n S, M.PairMember I n S B → Tp_band_d I Y R l u n S := by
  let K := ZF.modelsKP Z
  obtain ⟨P, hP⟩ := ZF.exists_powerSet Z Y
  let φ : BinarySchema 4 := {code := closedₛ (tp_band_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (((⟨fun _ => Y, fun _ => Y⟩ : Env M 1).push R).push l).push u
  have read n S : φ.denote ρ n S ↔ Tp_band_d I Y R l u n S := readₛ tp_band_sat_l I _ _ _ _ _ _ _
  obtain ⟨B, hB, spec⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := P) (by
    intro n hn
    obtain ⟨a, _, ha⟩ := hl.2.2 n hn
    obtain ⟨b, _, hb⟩ := hu.2.2 n hn
    let ψ : UnarySchema 3 := {code := closedₛ (.conj
      (.neg (Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound 3)))
      (.neg (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3))))}
    let η := ((⟨fun _ => R, fun _ => R⟩ : Env M 1).push a).push b
    obtain ⟨S, hS⟩ := ZF.separation_exists_d Z ψ η Y
    exact ⟨S, (read n S).mpr ⟨a, b, ha, hb, fun x => (hS x).trans (and_congr_right fun _ => by
      simp only [ψ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
        Formula.satisfies_orderedPairMem_iff I]
      rfl)⟩⟩) (by
    intro n _ S T hs ht
    obtain ⟨a, b, ha, hb, hS⟩ := (read n S).mp hs
    obtain ⟨c, d, hc, hd, hT⟩ := (read n T).mp ht
    have hT := hl.1.2 n c a hc ha ▸ hu.1.2 n d b hd hb ▸ hT
    exact Z.1.eq_of_same_members S T (fun x => (hS x).trans (hT x).symm)) (by
    intro n S _ h
    obtain ⟨_, _, _, _, hS⟩ := (read n S).mp h
    exact (hP S).mpr (fun x hx => ((hS x).mp hx).1))
  have band n S (h : M.PairMember I n S B) := (read n S).mp ((spec n S).mp h).2
  refine ⟨P, B, hB, ⟨?_, ?_, ?_⟩, band⟩
  · intro n S hS
    obtain ⟨a, b, hla, hub, hs⟩ := band n S hS
    obtain ⟨O, ho, hO⟩ := (rays a (hl.output_mem_of_pairMember hla)).1
    obtain ⟨V, hv, hV⟩ := (rays b (hu.output_mem_of_pairMember hub)).2
    obtain ⟨G, hG⟩ := KP.exists_pair K O V
    obtain ⟨D, hD, hd⟩ := hσ.2.2.2.2 G (fun U h => ((hG U).mp h).elim (fun e => e.symm ▸ ho) (fun e => e.symm ▸ hv))
    refine ⟨fun x hx => ((hs x).mp hx).1, D, hd, fun x => ?_⟩
    exact ⟨fun hx => by
      obtain ⟨U, hU, hxU⟩ := (hD x).mp hx
      rcases (hG U).mp hU with rfl | rfl
      · exact ⟨((hO x).mp hxU).1, fun h => ((hs x).mp h).2.1 ((hO x).mp hxU).2⟩
      · exact ⟨((hV x).mp hxU).1, fun h => ((hs x).mp h).2.2 ((hV x).mp hxU).2⟩,
      fun ⟨hx, hn⟩ => Classical.byContradiction (fun h => hn ((hs x).mpr ⟨hx,
        fun hr => h ((hD x).mpr ⟨O, (hG O).mpr (Or.inl rfl), (hO x).mpr ⟨hx, hr⟩⟩),
        fun hr => h ((hD x).mpr ⟨V, (hG V).mpr (Or.inr rfl), (hV x).mpr ⟨hx, hr⟩⟩)⟩))⟩
  · intro i j S T hS hT hij x hx
    obtain ⟨a, b, ai, bi, hs⟩ := band i S hS
    obtain ⟨c, d, cj, dj, ht⟩ := band j T hT
    obtain ⟨hx, hxa, hbx⟩ := (hs x).mp hx
    exact (ht x).mpr ⟨hx, fun h => hxa ((lower i j a c hij ai cj).elim (fun e => e.symm ▸ h)
      (fun hc => ord.2.1.2 x hx c (hl.output_mem_of_pairMember cj) a (hl.output_mem_of_pairMember ai) h hc)),
      fun h => hbx ((upper i j b d hij bi dj).elim (fun e => e.symm ▸ h)
        (fun hb => ord.2.1.2 b (hu.output_mem_of_pairMember bi) d (hu.output_mem_of_pairMember dj) x hx hb h))⟩
  · intro y hy
    obtain ⟨n, a, b, ha, hb, hay, hyb⟩ := cover y hy
    obtain ⟨S, _, hs⟩ := hB.2.2 n (hl.input_mem_of_pairMember ha)
    obtain ⟨a', b', ha', hb', hS⟩ := band n S hs
    have hS := hl.1.2 n a' a ha' ha ▸ hu.1.2 n b' b hb' hb ▸ hS
    have ya := hl.output_mem_of_pairMember ha
    have yb := hu.output_mem_of_pairMember hb
    obtain ⟨O, ho, hO⟩ := (rays a ya).2
    obtain ⟨V, hv, hV⟩ := (rays b yb).1
    obtain ⟨D, hD, hd⟩ := hσ.2.2.2.1 O V ho hv
    refine ⟨n, S, D, hs, hd, (hD y).mpr ⟨(hO y).mpr ⟨hy, hay⟩, (hV y).mpr ⟨hy, hyb⟩⟩, fun x hxD => ?_⟩
    obtain ⟨hx, hax⟩ := (hO x).mp ((hD x).mp hxD).1
    have hxb := ((hV x).mp ((hD x).mp hxD).2).2
    exact (hS x).mpr ⟨hx, fun h => ord.2.1.1 a ya (ord.2.1.2 a ya x hx a ya hax h),
      fun h => ord.2.1.1 b yb (ord.2.1.2 b yb x hx b yb h hxb)⟩

/-- 块列聚点迫使连续像落在同一对内部端点之间。 -/
theorem psi_vt_interval_bounded_l (Z : M.Models ZFC) {ω A X τ H σ P Y υ R l u f} (hω : M.IsOmega ω)
    (hA : Fe_ad_d I ω A) (hΨ : Psi_space_d I ω A X τ) (hτ : Top_d X τ)
    (hH : Vt_space_d X τ H) (hσ : ∀ V, M.mem V σ ↔ Vt_open_d I ω H τ V) (hP : M.IsPowerSetOf P ω)
    (blocks : ∀ C, Bl_seq_d I ω P C → ∃ L, M.mem L H ∧ Tp_acc_d I ω σ C L)
    (hυ : Top_d Y υ) (ord : M.IsSetCodedLinearOrder I R Y)
    (hl : M.IsSetFunctionFromTo I l ω Y) (hu : M.IsSetFunctionFromTo I u ω Y)
    (rays : ∀ a, M.mem a Y →
      (∃ O, M.mem O υ ∧ ∀ x, M.mem x O ↔ M.mem x Y ∧ M.PairMember I x a R) ∧
      (∃ O, M.mem O υ ∧ ∀ x, M.mem x O ↔ M.mem x Y ∧ M.PairMember I a x R))
    (lower : ∀ i j a b, M.mem i j → M.PairMember I i a l → M.PairMember I j b l → a = b ∨ M.PairMember I b a R)
    (upper : ∀ i j a b, M.mem i j → M.PairMember I i a u → M.PairMember I j b u → a = b ∨ M.PairMember I a b R)
    (cover : ∀ y, M.mem y Y → ∃ n a b, M.PairMember I n a l ∧ M.PairMember I n b u ∧
      M.PairMember I a y R ∧ M.PairMember I y b R) (hf : Tp_cont_d I H Y σ υ f) :
    ∃ n a b, M.PairMember I n a l ∧ M.PairMember I n b u ∧
      ∀ x y, M.PairMember I x y f → ¬ M.PairMember I y a R ∧ ¬ M.PairMember I b y R := by
  obtain ⟨_, B, hB, be, bspec⟩ := tp_interval_exhaust_l I (ZFC.models_zf_l Z)
    hυ ord hl hu rays lower upper cover
  obtain ⟨n, S, hS, h⟩ := psi_vt_bounded_image_l I Z hω hA hΨ hτ hH hσ hP blocks hB be hf
  obtain ⟨a, b, ha, hb, hs⟩ := bspec n S hS
  exact ⟨n, a, b, ha, hb, fun x y hxy => ((hs y).mp (h x y hxy)).2⟩

end YesMetaZFC.SetTheory.Topology
