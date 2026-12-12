import YesMetaZFC.SetTheory.Combinatorics.Diagonal
import YesMetaZFC.SetTheory.CollectionChoice

/-! # 有限包选取中的共同截断 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project Ideal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fe_late_d / fe_late_m (ω D Q) in M :=
  ⟪∀ b ∈ ω, ∃ T ∈ D, T ⊆ Q ∧ ∃ x ∈ T, x ∉ b⟫

private set_predicate Fe_pick_d / fe_pick_m (C g D i T) in M using I :=
  ⟪T ∈ D ∧ ∃ A k, Formula.satisfies_orderedPairMem_iff(i, A, C) ∧
    Formula.satisfies_orderedPairMem_iff(i, k, g) ∧ ∀ x ∈ T, x ∈ A ∧ x ∉ i ∧ x ∉ k⟫

/-- 函数在一个内部有限初段上的实际值域有限，允许只在部分指标上有定义。 -/
theorem fe_prefix_range_l (Z : M.Models ZF) {ω n F U D} (hω : M.IsOmega ω)
    (hn : M.mem n ω) (hF : M.IsSetFunctionFromTo I F U D) :
    ∃ S, Finite_d I ω S ∧ ∀ x, M.mem x S ↔ ∃ i, M.mem i n ∧ M.PairMember I i x F := by
  obtain ⟨T, hT⟩ := KP.intersection_exists_d (ZF.modelsKP Z) n U
  obtain ⟨G, hG⟩ := ZF.exists_restriction Z I F T
  have g := hG.isSetFunctionFromTo hF (fun i hi => ((hT i).mp hi).2)
  obtain ⟨S, hS⟩ := ZF.exists_range_of_setFunction Z I g.1 g.2.1
  have gs : M.IsSetFunctionFromTo I G T S :=
    ⟨g.1, g.2.1, fun i hi => (g.2.2 i hi).imp fun y hy => ⟨(hS y).mpr ⟨i, hy.2⟩, hy.2⟩⟩
  exact ⟨S, ZF.finite_image_l I Z hω ⟨n, hn, ZF.exists_inclusionInjection Z I (fun i hi => ((hT i).mp hi).1)⟩ gs
    (fun x hx => ((hS x).mp hx).imp fun i hi => ⟨gs.input_mem_of_pairMember hi, hi⟩),
    fun x => (hS x).trans (exists_congr fun i => (hG.2 i x).trans ⟨fun ⟨it, ix⟩ => ⟨((hT i).mp it).1, ix⟩,
      fun ⟨in', ix⟩ => ⟨(hT i).mpr ⟨in', hF.input_mem_of_pairMember ix⟩, ix⟩⟩)⟩

/-- 有限多个有限自然数集有共同的有限覆盖。 -/
theorem fe_finite_cover_l (Z : M.Models ZF) {ω S} (hω : M.IsOmega ω)
    (hS : Finite_d I ω S) (hs : ∀ T, M.mem T S → M.MemberSubset T ω ∧ Finite_d I ω T) :
    ∃ U, M.MemberSubset U ω ∧ Finite_d I ω U ∧
      ∀ T, M.mem T S → M.MemberSubset T U := by
  obtain ⟨J, hJ, hj⟩ := fe_fin_ideal_l I Z hω ω
  obtain ⟨U, hU, hu⟩ := id_trace_fin_l I Z hω hJ hS
    (X := ω) (fun T hT => ⟨T, (hj T).mpr (hs T hT), fun _ _ h => h⟩)
  exact ⟨U, ((hj U).mp hU).1, ((hj U).mp hU).2,
    fun T hT x hx => hu x ((hs T hT).1 x hx) ⟨T, hT, hx⟩⟩

/-- 若每个旧成员只在有限多个行上可能例外，则逐行越过共同截断取完整有限包。 -/
theorem fe_diag_select_l (Z : M.Models ZFC) {ω P N C E κ a D} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (hC : M.IsSetFunctionFromTo I C ω P)
    (hb : Ev_b_d I ω N κ) (hκ : M.IsOrdinal κ) (ha : M.mem a κ) (hE : M.CardinalLessOrEqual I E a)
    (hD : ∀ T, M.mem T D → Finite_d I ω T ∧ ∃ x, M.mem x T)
    (choose : ∀ i A, M.PairMember I i A C → ∀ b, M.mem b ω →
      ∃ T, M.mem T D ∧ M.MemberSubset T A ∧ ∀ x, M.mem x T → ¬ M.mem x b)
    (late : ∀ e, M.mem e E → ∃ n, M.mem n ω ∧
      ∀ i A, ¬ M.mem i n → M.PairMember I i A C → Fe_orth_d I ω A e) :
    ∃ Q, M.MemberSubset Q ω ∧ (∀ x, M.mem x Q → ∃ T, M.mem T D ∧ M.mem x T) ∧
      Fe_late_d ω D Q ∧ ∀ e, M.mem e E → Fe_orth_d I ω Q e := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let o := hω.isOrdinal K
  have common {i k} (hi : M.mem i ω) (hk : M.mem k ω) :
      ∃ j, M.mem j ω ∧ M.MemberSubset i j ∧ M.MemberSubset k j := by
    rcases o.compare_eq_l z.1 hi hk with rfl | h | h
    · exact ⟨i, hi, fun _ h => h, fun _ h => h⟩
    · exact ⟨k, hk, (o.mem hk).transitive i h, fun _ h => h⟩
    · exact ⟨i, hi, fun _ h => h, (o.mem hi).transitive k h⟩
  obtain ⟨g, hg, cut⟩ := fe_diag_bound_l I z hω hP hN hC hb hκ ha hE
  have gf := (hN g).mp hg
  let φ : BinarySchema 3 := {code := closedₛ (fe_pick_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => C, fun _ => C⟩ : Env M 1).push g).push D
  have sat i T : φ.denote ρ i T ↔ Fe_pick_d I C g D i T := readₛ fe_pick_sat_l I _ _ _ _ _ _
  obtain ⟨_, S, hS, hs⟩ := ZFC.collect_choice_l I Z φ ρ ω (by
    intro i hi
    obtain ⟨A, _, hiA⟩ := hC.2.2 i hi
    obtain ⟨k, hk, hik⟩ := gf.2.2 i hi
    obtain ⟨j, hj, hij, hkj⟩ := common hi hk
    obtain ⟨T, hT, hTA, ht⟩ := choose i A hiA j hj
    exact ⟨T, (sat i T).mpr ⟨hT, A, k, hiA, hik, fun x hx =>
      ⟨hTA x hx, fun h => ht x hx (hij x h), fun h => ht x hx (hkj x h)⟩⟩⟩)
  have pick i T (hiT : M.PairMember I i T S) := (sat i T).mp (hs i T hiT)
  obtain ⟨R, hR⟩ := ZF.exists_range_of_setFunction z I hS.1 hS.2.1
  obtain ⟨Q, hQ⟩ := KP.exists_union K R
  have nat i T (hiT : M.PairMember I i T S) : M.MemberSubset T ω := by
    obtain ⟨_, A, _, hiA, _, h⟩ := pick i T hiT
    exact fun x hx => (hP A).mp (hC.output_mem_of_pairMember hiA) x (h x hx).1
  refine ⟨Q, fun x hx => ?_, fun x hx => ?_, fun b hb => ?_, fun e he => ?_⟩
  · obtain ⟨T, hT, hx⟩ := (hQ x).mp hx
    obtain ⟨i, hiT⟩ := (hR T).mp hT
    balance [nat]
  · obtain ⟨T, hT, hx⟩ := (hQ x).mp hx
    obtain ⟨i, hiT⟩ := (hR T).mp hT
    exact ⟨T, (pick i T hiT).1, hx⟩
  · obtain ⟨T, _, hbT⟩ := hS.2.2 b hb
    obtain ⟨hT, _, _, _, _, ht⟩ := pick b T hbT
    obtain ⟨x, hx⟩ := (hD T hT).2
    exact ⟨T, hT, fun y hy => (hQ y).mpr ⟨T, (hR T).mpr ⟨b, hbT⟩, hy⟩, x, hx, (ht x hx).2.1⟩
  · obtain ⟨m, hm, hd⟩ := cut e he
    obtain ⟨n, hn, ho⟩ := late e he
    obtain ⟨j, hj, hmj, hnj⟩ := common hm hn
    obtain ⟨F, hF, hf⟩ := fe_prefix_range_l I z hω hj hS
    obtain ⟨U, _, hU, h⟩ := fe_finite_cover_l I z hω hF (fun T hT => by
      obtain ⟨i, _, hiT⟩ := (hf T).mp hT
      exact ⟨nat i T hiT, (hD T (pick i T hiT).1).1⟩)
    refine ⟨U, hU, fun x hx hxE => ?_⟩
    obtain ⟨T, hT, hxT⟩ := (hQ x).mp hx
    obtain ⟨i, hiT⟩ := (hR T).mp hT
    by_cases hi : M.mem i j
    · exact h T ((hf T).mpr ⟨i, hi, hiT⟩) x hxT
    · obtain ⟨_, A, k, hiA, hik, ht⟩ := pick i T hiT
      exact ((ht x hxT).2.2 (hd i A k (fun h => hi (hmj i h)) hiA hik
        (ho i A (fun h => hi (hnj i h)) hiA) x (ht x hxT).1 hxE)).elim

end YesMetaZFC.SetTheory.Combinatorics

