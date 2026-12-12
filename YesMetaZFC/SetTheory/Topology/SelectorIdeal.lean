import YesMetaZFC.SetTheory.Topology.PsiUltrafilter

/-! # 选择子可避让的指标理想 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics Ideal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Bl_selector_range_d / bl_selector_range_m (ω C D W) in M using I :=
  ⟪∃ f, Bl_selector_d(ω, C, D, f) ∧ Formula.satisfies_isRange_iff(W, f)⟫

set_predicate Bl_selector_orth_d / bl_selector_orth_m (ω C L D) in M using I :=
  ⟪∃ W, Bl_selector_range_d(ω, C, D, W) ∧ ∀ a ∈ L, Fe_orth_d(ω, W, a)⟫

/-- 限制选择子时，值域也随之缩小。 -/
theorem bl_selector_restrict_l (Z : M.Models ZF) {ω C D E f W}
    (hf : Bl_selector_d I ω C D f) (hW : M.IsRangeOf I W f) (hE : M.MemberSubset E D) :
    ∃ g V, Bl_selector_d I ω C E g ∧ M.IsRangeOf I V g ∧ M.MemberSubset V W := by
  obtain ⟨g, hg⟩ := ZF.exists_restriction Z I f E
  have ht := hg.isSetFunctionFromTo hf.1 hE
  obtain ⟨V, hV⟩ := ZF.exists_range_of_setFunction Z I ht.1 ht.2.1
  exact ⟨g, V, ⟨ht, fun i x hx => hf.2 i x ((hg.2 i x).mp hx).2⟩, hV, fun x hx => by
    obtain ⟨i, hi⟩ := (hV x).mp hx
    exact (hW x).mpr ⟨i, ((hg.2 i x).mp hi).2⟩⟩

/-- 将第二个选择子限制到差集，再取两张不交定义域的函数图的并。 -/
theorem bl_selector_join_l (Z : M.Models ZF) {ω C D E U f g W V}
    (hf : Bl_selector_d I ω C D f) (hg : Bl_selector_d I ω C E g)
    (hW : M.IsRangeOf I W f) (hV : M.IsRangeOf I V g) (hU : M.IsUnionOfTwo U D E) :
    ∃ k S, Bl_selector_d I ω C U k ∧ M.IsRangeOf I S k ∧
      ∀ x, M.mem x S → M.mem x W ∨ M.mem x V := by
  let K := ZF.modelsKP Z
  obtain ⟨B, hB⟩ := KP.difference_exists_d K D E
  obtain ⟨r, R, hr, hR, sub⟩ := bl_selector_restrict_l I Z hg hV (E := B) (fun i hi => ((hB i).mp hi).1)
  obtain ⟨k, hk⟩ := KP.exists_unionOfTwo K f r
  have hUB : M.IsUnionOfTwo U D B := fun i => (hU i).trans ⟨
    fun h => h.elim Or.inl (fun hi => (Classical.em (M.mem i D)).elim Or.inl
      (fun hn => Or.inr ((hB i).mpr ⟨hi, hn⟩))),
    fun h => h.imp_right (fun hi => ((hB i).mp hi).1)⟩
  have ht := hk.functionFromTo_of_disjoint hUB (fun i h => ((hB i).mp h.2).2 h.1) hf.1 hr.1
  have read i x (h : M.PairMember I i x k) : M.PairMember I i x f ∨ M.PairMember I i x r := by
    obtain ⟨p, hp, hm⟩ := h
    exact ((hk p).mp hm).imp (fun h => ⟨p, hp, h⟩) (fun h => ⟨p, hp, h⟩)
  obtain ⟨S, hS⟩ := ZF.exists_range_of_setFunction Z I ht.1 ht.2.1
  refine ⟨k, S, ⟨ht, fun i x hx => (read i x hx).elim (hf.2 i x) (hr.2 i x)⟩, hS, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := (hS x).mp hx
  exact (read i x hi).imp (fun h => (hW x).mpr ⟨i, h⟩) (fun h => sub x ((hR x).mpr ⟨i, h⟩))

/-- 正交选择子的定义域在指定指标集上构成理想，且包含每个有限子集。 -/
theorem bl_selector_ideal_l (Z : M.Models ZF) {ω P C D L} (hω : M.IsOmega ω)
    (hC : Bl_seq_d I ω P C) (hD : M.MemberSubset D ω) :
    ∃ J, Id_base_d D J ∧ (∀ E, M.mem E J ↔ M.MemberSubset E D ∧ Bl_selector_orth_d I ω C L E) ∧
      ∀ E, M.MemberSubset E D → Finite_d I ω E → M.mem E J := by
  let K := ZF.modelsKP Z
  obtain ⟨O, hO⟩ := KP.exists_empty K
  obtain ⟨Q, hQ⟩ := ZF.exists_powerSet Z D
  let φ : UnarySchema 3 := {code := closedₛ (bl_selector_orth_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push C).push L
  obtain ⟨J, hJ⟩ := ZF.separation_exists_d Z φ ρ Q
  have read E : M.mem E J ↔ M.MemberSubset E D ∧ Bl_selector_orth_d I ω C L E :=
    (hJ E).trans (and_congr (hQ E) (by exact readₛ bl_selector_orth_sat_l I Z.1 _ _ _ _ _))
  have fin E (hE : M.MemberSubset E D) (h : Finite_d I ω E) : M.mem E J := by
    obtain ⟨f, hf, _⟩ := bl_selector_avoid_l I Z hω hC (D := E) (O := O) (fun i hi => by
      obtain ⟨B, _, hb⟩ := hC.1.2.2 i (hD i (hE i hi))
      obtain ⟨x, hx, _⟩ := (hC.2.1 i B hb).2.2
      exact ⟨x, ⟨B, hb, hx⟩, hO x⟩)
    obtain ⟨W, hW⟩ := ZF.exists_range_of_setFunction Z I hf.1.1 hf.1.2.1
    have ht : M.IsSetFunctionFromTo I f E W := ⟨hf.1.1, hf.1.2.1, fun i hi => by
      obtain ⟨x, _, hx⟩ := hf.1.2.2 i hi
      exact ⟨x, (hW x).mpr ⟨i, hx⟩, hx⟩⟩
    have hw := ZF.finite_image_l I Z hω h ht (fun x hx => ((hW x).mp hx).imp fun i hi =>
      ⟨ht.input_mem_of_pairMember hi, hi⟩)
    exact (read E).mpr ⟨hE, W, ⟨f, hf, hW⟩, fun _ _ => ⟨W, hw, fun _ hx _ => hx⟩⟩
  refine ⟨J, ⟨fun E he => ((read E).mp he).1,
    ⟨O, hO, fin O (fun x hx => (hO x hx).elim) (ZF.finite_empty_l I Z hω hO)⟩, ?_, ?_⟩, read, fin⟩
  · intro A E ha he
    obtain ⟨hA, W, ⟨f, hf, hW⟩, orth⟩ := (read A).mp ha
    obtain ⟨g, V, hg, hV, sub⟩ := bl_selector_restrict_l I Z hf hW he
    exact (read E).mpr ⟨fun i hi => hA i (he i hi), V, ⟨g, hg, hV⟩, fun a ha => by
      obtain ⟨F, hF, h⟩ := orth a ha
      exact ⟨F, hF, fun x hx => h x (sub x hx)⟩⟩
  · intro A B ha hb
    obtain ⟨hA, W, ⟨f, hf, hW⟩, oW⟩ := (read A).mp ha
    obtain ⟨hB, V, ⟨g, hg, hV⟩, oV⟩ := (read B).mp hb
    obtain ⟨U, hU⟩ := KP.exists_unionOfTwo K A B
    obtain ⟨k, S, hk, hS, sub⟩ := bl_selector_join_l I Z hf hg hW hV hU
    refine ⟨U, (read U).mpr ⟨fun i hi => ((hU i).mp hi).elim (hA i) (hB i), S, ⟨k, hk, hS⟩, ?_⟩, hU⟩
    intro a ha
    obtain ⟨F, hF, hf⟩ := oW a ha
    obtain ⟨G, hG, hg⟩ := oV a ha
    obtain ⟨T, hT⟩ := KP.exists_unionOfTwo K F G
    exact ⟨T, ZF.finite_union_l I Z hω hF hG hT, fun x hx ha => (hT x).mpr
      ((sub x hx).imp (fun hw => hf x hw ha) (fun hv => hg x hv ha))⟩

end YesMetaZFC.SetTheory.Topology
