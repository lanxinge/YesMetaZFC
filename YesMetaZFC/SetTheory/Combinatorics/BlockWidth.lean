import YesMetaZFC.SetTheory.Combinatorics.FiniteError
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType

/-! # 内部块宽理想与有限避让

块宽以单个内部自然数同时界住所有块的截面。宽度理想本身适用于任意集合族；
互不相交的有限块是其中一个实例。
-/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project Ideal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Bl_family_d / bl_family_m (ω W B) in M using I :=
  ⟪W ⊆ ω ∧ (∀ x ∈ W, ∃ A ∈ B, x ∈ A) ∧
    ∀ A ∈ B, A ⊆ W ∧ finite_sat_l(ω, A) ∧ (∃ x ∈ A, x ∈ A) ∧
      ∀ A' ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(A, A') → (∀ x ∈ A, ¬ x ∈ A')⟫

set_predicate Bl_bound_d / bl_bound_m (B X n) in M using I :=
  ⟪∀ A ∈ B, ∃ T, (∀ x, x ∈ T ↔ x ∈ X ∧ x ∈ A) ∧ Formula.satisfies_cardinalLessOrEqual_iff(T, n)⟫

set_predicate Bl_width_d / bl_width_m (ω B X) in M using I :=
  ⟪∃ n ∈ ω, Bl_bound_d(B, X, n)⟫

/-- 宽度理想由载体的幂集分离，并包含载体上的所有有限集。 -/
theorem bl_width_ideal_l (Z : M.Models ZF) {ω} (hω : M.IsOmega ω) (W B : M.Domain) :
    ∃ J, Id_base_d W J ∧ (∀ X, M.mem X J ↔ M.MemberSubset X W ∧ Bl_width_d I ω B X) ∧
      ∀ X, M.MemberSubset X W → Finite_d I ω X → M.mem X J := by
  let K := ZF.modelsKP Z
  obtain ⟨P, hP⟩ := ZF.exists_powerSet Z W
  let φ : UnarySchema 2 := {code := closedₛ (bl_width_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push B
  obtain ⟨J, hJ⟩ := ZF.separation_exists_d Z φ ρ P
  have read X : M.mem X J ↔ M.MemberSubset X W ∧ Bl_width_d I ω B X :=
    (hJ X).trans (and_congr (hP X) (by exact readₛ bl_width_sat_l I Z.1 _ _ _ _))
  have finite X (hX : M.MemberSubset X W) (hf : Finite_d I ω X) : M.mem X J := by
    obtain ⟨n, hn, f, hf⟩ := hf
    refine (read X).mpr ⟨hX, n, hn, fun A _ => ?_⟩
    obtain ⟨T, hT⟩ := KP.intersection_exists_d K X A
    obtain ⟨g, hg⟩ := ZF.exists_inclusionInjection Z I (fun x hx => ((hT x).mp hx).1)
    exact ⟨T, hT, ZF.exists_compositionInjection Z I hg hf⟩
  refine ⟨J, ⟨fun X h => ((read X).mp h).1, ?_, ?_, ?_⟩, read, finite⟩
  · obtain ⟨O, hO⟩ := KP.exists_empty K
    exact ⟨O, hO, finite O (fun x hx => (hO x hx).elim) (ZF.finite_empty_l I Z hω hO)⟩
  · intro X Y hx hy
    obtain ⟨hX, n, hn, hb⟩ := (read X).mp hx
    refine (read Y).mpr ⟨fun x hx => hX x (hy x hx), n, hn, fun A ha => ?_⟩
    obtain ⟨T, hT, f, hf⟩ := hb A ha
    obtain ⟨U, hU⟩ := KP.intersection_exists_d K Y A
    obtain ⟨g, hg⟩ := ZF.exists_inclusionInjection Z I (fun x hx =>
      (hT x).mpr ⟨hy x ((hU x).mp hx).1, ((hU x).mp hx).2⟩)
    exact ⟨U, hU, ZF.exists_compositionInjection Z I hg hf⟩
  · intro X Y hx hy
    obtain ⟨hX, n, hn, hb⟩ := (read X).mp hx
    obtain ⟨hY, m, hm, hc⟩ := (read Y).mp hy
    obtain ⟨U, hU⟩ := KP.exists_unionOfTwo K X Y
    obtain ⟨k, hk, hh⟩ := ZF.finite_union_size_l I Z hω hn hm
    refine ⟨U, (read U).mpr ⟨fun x hx => ((hU x).mp hx).elim (hX x) (hY x), k, hk, fun A ha => ?_⟩, hU⟩
    obtain ⟨S, hS, hsn⟩ := hb A ha
    obtain ⟨T, hT, htm⟩ := hc A ha
    obtain ⟨V, hV⟩ := KP.intersection_exists_d K U A
    refine ⟨V, hV, hh S T V (fun x => (hV x).trans ?_) hsn htm⟩
    rw [hU x, hS x, hT x]
    exact ⟨fun ⟨h, ha⟩ => h.imp (fun hx => ⟨hx, ha⟩) (fun hy => ⟨hy, ha⟩),
      fun h => h.elim (fun ⟨hx, ha⟩ => ⟨Or.inl hx, ha⟩) (fun ⟨hy, ha⟩ => ⟨Or.inr hy, ha⟩)⟩

/-- 扩张理想的正集删去任意有限个生成元和任意原理想小集后，宽度仍无界。 -/
theorem bl_pos_packet_l (Z : M.Models ZF) {ω W B J E X F R n} (hn : M.mem n ω)
    (hJ : Id_base_d W J) (hwidth : ∀ Y, M.mem Y J ↔ M.MemberSubset Y W ∧ Bl_width_d I ω B Y)
    (hX : M.MemberSubset X W) (hp : ¬ Id_fin_extend_d I ω W J E X)
    (hF : Finite_d I ω F) (hFE : M.MemberSubset F E) (hR : M.mem R J) :
    ∃ A T, M.mem A B ∧ ¬ M.CardinalLessOrEqual I T n ∧
      ∀ x, M.mem x T ↔ M.mem x X ∧ M.mem x A ∧ ¬ M.mem x R ∧ ∀ e, M.mem e F → ¬ M.mem x e := by
  classical
  let K := ZF.modelsKP Z
  obtain ⟨V, hV⟩ := KP.exists_union K F
  obtain ⟨U, hU⟩ := KP.exists_unionOfTwo K R V
  obtain ⟨Y, hY⟩ := KP.difference_exists_d K U X
  have hy : ¬ Bl_bound_d I B Y n := by
    intro hy
    have hYJ := (hwidth Y).mpr ⟨fun x hx => hX x ((hY x).mp hx).1, n, hn, hy⟩
    obtain ⟨D, hD, hd⟩ := hJ.2.2.2 Y R hYJ hR
    apply hp ⟨hX, F, hF, hFE, D, hD, fun x hx => ?_⟩
    by_cases hm : M.mem x U
    · exact ((hU x).mp hm).elim (fun hr => Or.inl ((hd x).mpr (Or.inr hr)))
        (fun hv => Or.inr ((hV x).mp hv))
    · exact Or.inl ((hd x).mpr (Or.inl ((hY x).mpr ⟨hx, hm⟩)))
  by_cases h : ∃ A T, M.mem A B ∧ ¬ M.CardinalLessOrEqual I T n ∧
      (∀ x, M.mem x T ↔ M.mem x Y ∧ M.mem x A)
  · obtain ⟨A, T, ha, ht, hT⟩ := h
    refine ⟨A, T, ha, ht, fun x => (hT x).trans ?_⟩
    rw [hY x, hU x, hV x]
    exact ⟨fun ⟨⟨hx, h⟩, ha⟩ => ⟨hx, ha, fun hr => h (Or.inl hr), fun e he hx => h (Or.inr ⟨e, he, hx⟩)⟩,
      fun ⟨hx, ha, hr, h⟩ => ⟨⟨hx, fun hu => hu.elim hr (fun ⟨e, he, hx⟩ => h e he hx)⟩, ha⟩⟩
  · exact (hy (fun A ha => by
      obtain ⟨T, hT⟩ := KP.intersection_exists_d K Y A
      exact ⟨T, hT, Classical.byContradiction (fun ht => h ⟨A, T, ha, ht, hT⟩)⟩)).elim

/-- 序数子集足够大时，取其递增枚举的指定初段。 -/
theorem bl_ordinal_packet_l (Z : M.Models ZF) {α X n} (o : M.IsOrdinal α) (on : M.IsOrdinal n)
    (hX : M.MemberSubset X α) (hn : ¬ M.CardinalLessOrEqual I X n) :
    ∃ T, M.MemberSubset T X ∧ M.Equinumerous I n T := by
  obtain ⟨_, t, _, hrel, ht⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I o hX
  have ht' := ht.isOrdinal Z I hrel
  have eq := ht.equinumerous Z I hrel
  obtain ⟨f, hf⟩ := eq.symm Z I
  have hnt : M.mem n t := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) on ht' with h | h | h
    · obtain ⟨e, he⟩ := eq
      exact (hn ⟨e, h.symm ▸ he.1⟩).elim
    · exact h
    · obtain ⟨e, he⟩ := eq
      obtain ⟨j, hj⟩ := ZF.exists_inclusionInjection Z I (on.transitive t h)
      exact (hn (ZF.exists_compositionInjection Z I he.1 hj)).elim
  obtain ⟨g, hg⟩ := ZF.exists_restriction Z I f n
  have gf := hg.isSetFunctionFromTo hf.1.1 (ht'.transitive n hnt)
  have inj : M.IsSetInjective I g := fun x y v hx hy =>
    hf.1.2 x y v ((hg.2 x v).mp hx).2 ((hg.2 y v).mp hy).2
  obtain ⟨T, hT⟩ := ZF.exists_range_of_setFunction Z I gf.1 gf.2.1
  exact ⟨T, fun x hx => ((hT x).mp hx).elim (fun _ h => gf.output_mem_of_pairMember h),
    g, ⟨⟨gf.1, gf.2.1, fun i hi => (gf.2.2 i hi).imp fun x hx => ⟨(hT x).mpr ⟨i, hx.2⟩, hx.2⟩⟩, inj⟩,
    fun x hx => ((hT x).mp hx).imp fun i hi => ⟨gf.input_mem_of_pairMember hi, hi⟩⟩

/-- 正集在避开给定小集及有限生成元之后，仍可从单块恰取指定自然数个点。 -/
theorem bl_pos_exact_packet_l (Z : M.Models ZF) {ω W B J E X F R n} (hω : M.IsOmega ω) (hn : M.mem n ω)
    (hJ : Id_base_d W J) (hwidth : ∀ Y, M.mem Y J ↔ M.MemberSubset Y W ∧ Bl_width_d I ω B Y)
    (hW : M.MemberSubset W ω) (hX : M.MemberSubset X W) (hp : ¬ Id_fin_extend_d I ω W J E X)
    (hF : Finite_d I ω F) (hFE : M.MemberSubset F E) (hR : M.mem R J) :
    ∃ A T, M.mem A B ∧ M.Equinumerous I n T ∧
      ∀ x, M.mem x T → M.mem x X ∧ M.mem x A ∧ ¬ M.mem x R ∧ ∀ e, M.mem e F → ¬ M.mem x e := by
  obtain ⟨A, U, ha, hU, hu⟩ := bl_pos_packet_l I Z hn hJ hwidth hX hp hF hFE hR
  let K := ZF.modelsKP Z
  obtain ⟨T, hT, ht⟩ := bl_ordinal_packet_l I Z (hω.isOrdinal K) (hω.members_areOrdinals K n hn)
    (fun x hx => hW x (hX x ((hu x).mp hx).1)) hU
  exact ⟨A, T, ha, ht, fun x hx => (hu x).mp (hT x hx)⟩

end YesMetaZFC.SetTheory.Combinatorics
