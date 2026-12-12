import YesMetaZFC.SetTheory.FinitaryDirected
import YesMetaZFC.SetTheory.FinitaryHullCardinal
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # 同时控制高共尾度序数上的迹

在每个前缀的并中，对已经出现的高共尾度序数各加入一个严格上界，再取有限元闭包。
内部 ω₁ 长链的并仍然闭，任意可数多个元素出现的指标在 ω₁ 中有界。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fc_high_d / fc_high_m (μ a) in M using I :=
  ⟪∀ D, D ⊆ a → Formula.satisfies_cardinalLessOrEqual_iff(D,μ) → ∃ b ∈ a, D ⊆ b⟫

def Fc_countable_trace_d (ω a H : M.Domain) : Prop :=
  ∀ D, M.MemberSubset D H → M.MemberSubset D a → M.CardinalLessOrEqual I D ω →
    ∃ b, M.mem b a ∧ M.mem b H ∧ M.MemberSubset D b

private set_predicate Fc_seen_d / fc_seen_m (R x) in M using I :=
  ⟪∃ i B, Formula.satisfies_orderedPairMem_iff(i,B,R) ∧ x ∈ B⟫

private set_predicate Fc_above_d / fc_above_m (R a b) in M using I :=
  ⟪b ∈ a ∧ ∀ x ∈ a, Fc_seen_d(R,x) → x ∈ b⟫

private set_predicate Fc_raise_d / fc_raise_m (ω μ X A T K R Y) in M using I :=
  ⟪Y ⊆ X ∧ A ⊆ Y ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,μ) ∧ Fc_closed_d(ω,T,K,Y) ∧
    (∀ x, Fc_seen_d(R,x) → x ∈ Y) ∧
    ∀ a, Fc_seen_d(R,a) → Fc_high_d(μ,a) → ∃ b ∈ Y, Fc_above_d(R,a,b)⟫

section
variable (Z : M.Models ZF)
theorem Fc_high_d.of_bound_l {μ δ : M.Domain} (lim : M.IsLimitOrdinal δ)
    (h : ∀ D, M.MemberSubset D δ → M.CardinalLessOrEqual I D μ → M.IsBoundedSubsetOfOrdinal D δ) :
    Fc_high_d I μ δ := by
  intro D sub small
  obtain_dep ⟨a, ad, low⟩ := (h D sub small).exists_bound
  obtain_dep ⟨b, bd, ab⟩ := lim.2.2 a ad
  exact ⟨b, bd, fun x hx => (low x hx).elim (fun eq => eq.symm ▸ ab)
    ((lim.1.mem bd).transitive a ab x)⟩

include Z in
theorem ZF.range_size_l {A X μ f Y : M.Domain} (om : M.IsOrdinal μ)
    (small : M.CardinalLessOrEqual I A μ) (fn : M.IsSetFunctionFromTo I f A X)
    (ran : M.IsRangeOf I Y f) : M.CardinalLessOrEqual I Y μ := by
  have onto : M.IsSetFunctionFromTo I f A Y := ⟨fn.1, fn.2.1, fun x hx =>
    (fn.2.2 x hx).imp fun y hy => ⟨(ran y).mpr ⟨x, hy.2⟩, hy.2⟩⟩
  exact ZF.ordinal_image_bound_l I Z om small onto (fun y hy =>
    ((ran y).mp hy).imp fun x xy => ⟨fn.input_mem_of_pairMember xy, xy⟩)

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
variable {ω μ X A T D K R i : M.Domain}
  (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)

include C hw inf in
private theorem fc_prefix_l (im : M.MemberSubset i μ) (seq : M.IsSequenceOfLength I R i)
    (rows : ∀ j B, M.PairMember I j B R → M.MemberSubset B X ∧ M.CardinalLessOrEqual I B μ) :
    ∃ L U, M.IsRangeOf I L R ∧ M.IsUnionOf U L ∧ M.MemberSubset U X ∧
      M.CardinalLessOrEqual I U μ ∧ ∀ x, M.mem x U ↔ Fc_seen_d I R x := by
  obtain_dep ⟨L, hl⟩ := ZF.exists_range_of_setFunction Z I seq.2.1 seq.2.2
  have fn : M.IsSetFunctionFromTo I R i L := ⟨seq.2.1, seq.2.2, fun j hj =>
    ((seq.2.2 j).mp hj).imp fun B jb => ⟨(hl B).mpr ⟨j, jb⟩, jb⟩⟩
  have small := ZF.range_size_l I Z inf.1.1 (ZF.exists_inclusionInjection Z I im) fn hl
  obtain_dep ⟨U, hu⟩ := KP.exists_union k L
  have row B (bl : M.mem B L) := ((hl B).mp bl).elim fun j jb => rows j B jb
  refine ⟨L, U, hl, hu, ?_, ZFC.infinite_union_l I C hw inf small hu (fun B bl => (row B bl).2), ?_⟩
  · intro x hx
    obtain_dep ⟨B, bl, xb⟩ := (hu x).mp hx
    exact (row B bl).1 x xb
  · intro x
    refine (hu x).trans ⟨?_, ?_⟩
    · rintro ⟨B, bl, xb⟩
      obtain_dep ⟨j, jb⟩ := (hl B).mp bl
      exact ⟨j, B, jb, xb⟩
    · rintro ⟨j, B, jb, xb⟩
      exact ⟨B, (hl B).mpr ⟨j, jb⟩, xb⟩

include C inf in
private theorem fc_upper_l {U : M.Domain} (tr : M.TransitiveSet X) (ux : M.MemberSubset U X)
    (um : M.CardinalLessOrEqual I U μ) (seen : ∀ x, M.mem x U ↔ Fc_seen_d I R x) :
    ∃ S, M.MemberSubset S X ∧ M.CardinalLessOrEqual I S μ ∧
      ∀ a, Fc_seen_d I R a → Fc_high_d I μ a → ∃ b, M.mem b S ∧ Fc_above_d I R a b := by
  let φ : UnarySchema 1 := {code := closedₛ fc_high_m (𝒞 := 𝒞) (.bound 1) .newest}
  obtain_dep ⟨P, hp⟩ := ZF.separation_exists_d Z φ ⟨fun _ => μ, fun _ => μ⟩ U
  have read a : M.mem a P ↔ M.mem a U ∧ Fc_high_d I μ a :=
    (hp a).trans (and_congr_right fun _ => readₛ fc_high_sat_l I Z.1 ..)
  have small {D} (sub : M.MemberSubset D U) : M.CardinalLessOrEqual I D μ := by
    obtain_dep ⟨g, gi⟩ := um
    obtain_dep ⟨f, fi⟩ := ZF.exists_inclusionInjection Z I sub
    balance [ZF.exists_compositionInjection Z]
  let ψ : BinarySchema 1 := {code := closedₛ fc_above_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => R, fun _ => R⟩
  have sat a b : ψ.denote ρ a b ↔ Fc_above_d I R a b := readₛ fc_above_sat_l I ..
  obtain_dep ⟨f, fn, sel⟩ := ZFC.uniformize_formula_l I C ψ ρ (X := P) (Y := X) (by
    intro a ha
    obtain ⟨au, high⟩ := (read a).mp ha
    obtain_dep ⟨D, hd⟩ := KP.intersection_exists_d k U a
    obtain_dep ⟨b, ba, db⟩ := high D (fun x hx => ((hd x).mp hx).2) (small (fun x hx => ((hd x).mp hx).1))
    exact ⟨b, tr a (ux a au) b ba, (sat a b).mpr ⟨ba, fun x xa xs =>
      db x ((hd x).mpr ⟨(seen x).mpr xs, xa⟩)⟩⟩)
  obtain_dep ⟨S, hs⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have pm := small (D := P) (fun a ha => ((read a).mp ha).1)
  refine ⟨S, fun b hb => ((hs b).mp hb).elim fun _ ab => fn.output_mem_of_pairMember ab,
    ZF.range_size_l I Z inf.1.1 pm fn hs, ?_⟩
  intro a ha high
  obtain_dep ⟨b, _, ab⟩ := fn.2.2 a ((read a).mpr ⟨(seen a).mpr ha, high⟩)
  exact ⟨b, (hs b).mpr ⟨a, ab⟩, (sat a b).mp (sel a b ab)⟩

include C hw inf in
private theorem fc_raise_l (tr : M.TransitiveSet X) (ax : M.MemberSubset A X)
    (am : M.CardinalLessOrEqual I A μ) (fn : M.IsSetFunctionFromTo I K D X)
    (tm : M.CardinalLessOrEqual I T μ) (im : M.MemberSubset i μ)
    (seq : M.IsSequenceOfLength I R i)
    (rows : ∀ j B, M.PairMember I j B R → M.MemberSubset B X ∧ M.CardinalLessOrEqual I B μ) :
    ∃ Y, Fc_raise_d I ω μ X A T K R Y := by
  obtain_dep ⟨_, U, _, _, ux, um, seen⟩ := fc_prefix_l I C hw inf im seq rows
  obtain_dep ⟨S, sx, sm, upper⟩ := fc_upper_l I C inf tr ux um seen
  obtain_dep ⟨B, hb⟩ := KP.exists_unionOfTwo k A U
  obtain_dep ⟨E, he⟩ := KP.exists_unionOfTwo k B S
  have em := ZF.infinite_union_two_l I Z hw inf (ZF.infinite_union_two_l I Z hw inf am um hb) sm he
  have ex : M.MemberSubset E X := fun x hx =>
    ((he x).mp hx).elim (fun xb => ((hb x).mp xb).elim (ax x) (ux x)) (sx x)
  obtain_dep ⟨_, _, Y, _, _, _, _, _, h⟩ := ZF.fc_hull_chain_l I Z hw (T := T) fn ex
  have by' : M.MemberSubset B Y := fun x hx => h.1 x ((he x).mpr (.inl hx))
  refine ⟨Y, h.2.1, fun x hx => by' x ((hb x).mpr (.inl hx)),
    ZFC.fc_hull_bound_l I C hw inf fn tm em h, h.2.2.1,
    fun x hx => by' x ((hb x).mpr (.inr ((seen x).mpr hx))), ?_⟩
  intro a ha high
  exact (upper a ha high).imp fun b hb => ⟨h.1 b ((he b).mpr (.inr hb.1)), hb.2⟩

private set_predicate Fc_enter_d / fc_enter_m (R x i) in M using I :=
  ⟪∃ B, Formula.satisfies_orderedPairMem_iff(i,B,R) ∧ x ∈ B⟫

include C in
private theorem fc_seen_bound_l {θ H L : M.Domain} (reg : M.IsRegularCardinal I θ)
    (wt : M.mem ω θ) (seq : M.IsSequenceOfLength I R θ) (seen : ∀ x, M.mem x H ↔ Fc_seen_d I R x)
    (lh : M.MemberSubset L H) (lw : M.CardinalLessOrEqual I L ω) :
    ∃ i, M.mem i θ ∧ ∀ x, M.mem x L → ∃ j, M.mem j i ∧ Fc_enter_d I R x j := by
  let φ : BinarySchema 1 := {code := closedₛ fc_enter_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => R, fun _ => R⟩
  have sat x i : φ.denote ρ x i ↔ Fc_enter_d I R x i := readₛ fc_enter_sat_l I ..
  obtain_dep ⟨f, fn, sel⟩ := ZFC.uniformize_formula_l I C φ ρ (X := L) (Y := θ) (by
    intro x hx
    obtain_dep ⟨i, B, ib, xb⟩ := (seen x).mp (lh x hx)
    exact ⟨i, (seq.2.2 i).mpr ⟨B, ib⟩, (sat x i).mpr ⟨B, ib, xb⟩⟩)
  obtain_dep ⟨i, it, low⟩ := ZF.ord_range_bound_l I Z reg wt lw fn
  exact ⟨i, it, fun x hx => (low.2.2 x hx).imp fun j hj => ⟨hj.1, (sat x j).mp (sel x j hj.2)⟩⟩

include C hw inf in
/-- 对所有已经进入壳的高共尾度序数，壳在该序数上的迹都没有可数共尾子集。 -/
theorem ZFC.fc_high_hull_l (wm : M.mem ω μ) (tr : M.TransitiveSet X)
    (ax : M.MemberSubset A X) (am : M.CardinalLessOrEqual I A μ)
    (fn : M.IsSetFunctionFromTo I K D X) (tm : M.CardinalLessOrEqual I T μ) :
    ∃ H, M.MemberSubset A H ∧ M.MemberSubset H X ∧ M.CardinalLessOrEqual I H μ ∧ Fc_closed_d I ω T K H ∧
      ∀ a, M.mem a H → Fc_high_d I μ a → Fc_countable_trace_d I ω a H := by
  obtain_dep ⟨θ, ht⟩ := ZF.exists_hartogsNumber Z I ω
  have wt := (ht.2 ω (hw.isOrdinal k)).mpr (ZF.exists_inclusionInjection Z I (fun _ p => p))
  have reg := ZFC.hartogs_regular_l I C hw
    ⟨ZF.omega_cardinal_l I Z hw, ZF.exists_inclusionInjection Z I (fun _ p => p)⟩ ht
  have sub : M.MemberSubset θ μ := by
    rcases KP.ordinal_trichotomy_l k ht.1 inf.1.1 with eq | lt | gt
    · rw [eq]; exact fun _ h => h
    · exact inf.1.1.transitive θ lt
    · exact (ZF.cardinal_not_le_member_l I Z inf.1 wm ((ht.2 μ inf.1.1).mp gt)).elim
  let φ : BinarySchema 6 := {code := closedₛ (fc_raise_m (𝒞 := 𝒞)
    (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 6 := ⟨Fin.cases K (Fin.cases T (Fin.cases A (Fin.cases X (Fin.cases μ (fun _ => ω))))),
    fun _ => X⟩
  have sat s y : φ.denote ρ s y ↔ Fc_raise_d I ω μ X A T K s y := readₛ fc_raise_sat_l I Z.1 ..
  have read {i R} (seq : M.IsRecursiveSequence I (φ.denote ρ) R i) {j Y} (jy : M.PairMember I j Y R) :
      ∃ S, M.IsRestrictionOf I S R j ∧ Fc_raise_d I ω μ X A T K S Y := by
    obtain_dep ⟨S, rs, sy⟩ := seq.2 j ((seq.1.2.2 j).mpr ⟨Y, jy⟩) Y jy
    exact ⟨S, rs, (sat S Y).mp sy⟩
  have rows {i R} (seq : M.IsRecursiveSequence I (φ.denote ρ) R i) j Y (jy : M.PairMember I j Y R) :
      M.MemberSubset Y X ∧ M.CardinalLessOrEqual I Y μ :=
    (read seq jy).elim fun _ h => ⟨h.2.1, h.2.2.2.1⟩
  obtain_dep ⟨R, rs⟩ := ZFC.transfinite_dependent_choice_l I C hw ht.1 φ ρ (by
    intro i R it seq
    exact (fc_raise_l I C hw inf tr ax am fn tm (fun j hj => sub j (ht.1.transitive i it j hj))
      seq.1 (rows seq)).imp fun Y h => (sat R Y).mpr h)
  obtain_dep ⟨L, H, ran, hu, hx, hm, seen⟩ := fc_prefix_l I C hw inf sub rs.1 (rows rs)
  have inc {i j B Y} (ij : M.mem i j) (ib : M.PairMember I i B R) (jy : M.PairMember I j Y R) :
      M.MemberSubset B Y := by
    obtain_dep ⟨S, sr, raise⟩ := read rs jy
    exact fun x xb => raise.2.2.2.2.1 x ⟨i, B, (sr.2 i B).mpr ⟨ij, ib⟩, xb⟩
  obtain_dep ⟨Y, wy⟩ := (rs.1.2.2 ω).mp wt
  obtain_dep ⟨_, _, first⟩ := read rs wy
  refine ⟨H, fun x xa => (seen x).mpr ⟨ω, Y, wy, first.2.1 x xa⟩, hx, hm,
    ZF.fc_directed_union_l I Z hw ⟨Y, (ran Y).mpr ⟨ω, wy⟩⟩ hu ?_ ?_, ?_⟩
  · intro B E bl el
    obtain_dep ⟨i, ib⟩ := (ran B).mp bl
    obtain_dep ⟨j, je⟩ := (ran E).mp el
    rcases ht.1.compare_eq_l Z.1 ((rs.1.2.2 i).mpr ⟨B, ib⟩) ((rs.1.2.2 j).mpr ⟨E, je⟩) with eq | lt | gt
    · have be := rs.1.2.1.2 j B E (eq ▸ ib) je
      exact ⟨E, el, be ▸ fun _ h => h, fun _ h => h⟩
    · exact ⟨E, el, inc lt ib je, fun _ h => h⟩
    · exact ⟨B, bl, fun _ h => h, inc gt je ib⟩
  · intro B bl
    obtain_dep ⟨i, ib⟩ := (ran B).mp bl
    obtain_dep ⟨_, _, raise⟩ := read rs ib
    exact raise.2.2.2.1
  · intro a ah high D dh da dw
    obtain_dep ⟨E, he⟩ := KP.exists_insert k D a
    have eh : M.MemberSubset E H := fun x xe => ((he x).mp xe).elim (dh x) (fun eq => eq.symm ▸ ah)
    have ew := ZF.infinite_insert_l I Z hw
      ⟨ZF.omega_cardinal_l I Z hw, ZF.exists_inclusionInjection Z I (fun _ p => p)⟩ dw he
    obtain_dep ⟨i, it, low⟩ := fc_seen_bound_l I C reg wt rs.1 seen eh ew
    obtain_dep ⟨B, ib⟩ := (rs.1.2.2 i).mp it
    obtain_dep ⟨S, sr, raise⟩ := read rs ib
    have prior x (xe : M.mem x E) : Fc_seen_d I S x := by
      obtain_dep ⟨j, ji, Y, jy, xy⟩ := low x xe
      exact ⟨j, Y, (sr.2 j Y).mpr ⟨ji, jy⟩, xy⟩
    obtain_dep ⟨b, bb, ba, up⟩ := raise.2.2.2.2.2 a (prior a ((he a).mpr (.inr rfl))) high
    exact ⟨b, ba, (seen b).mpr ⟨i, B, ib, bb⟩, fun x xd =>
      up x (da x xd) (prior x ((he x).mpr (.inl xd)))⟩

end YesMetaZFC.SetTheory
