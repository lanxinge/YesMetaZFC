import YesMetaZFC.SetTheory.Combinatorics.FiniteError
import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.CollectionChoice

/-! # 由自然数平方的行构造可数无限 AD 族 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Fe_row_range_d / fe_row_range_m (ω f i A) in M using I :=
  ⟪∀ x, x ∈ A ↔ ∃ j ∈ ω, ∃ p, OrderedPairConvention.Interpretation.satisfies_code_iff(p, i, j) ∧
    Formula.satisfies_orderedPairMem_iff(p, x, f)⟫

/-- 自然数对的内部单射把互不相交的无限行送到自然数集内。 -/
theorem fe_countable_ad_l (Z : M.Models ZFC) {ω} (hw : M.IsOmega ω) :
    ∃ A, Fe_ad_d I ω A ∧ M.Equinumerous I ω A := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨P, hP⟩ := ZF.exists_cartesianProduct h I ω ω
  have le := ZF.exists_inclusionInjection h I (source := ω) (target := ω) (fun _ => id)
  obtain ⟨f, hf⟩ := ZF.countable_product_l I h hw le le hP
  let φ : BinarySchema 2 := {code := closedₛ (fe_row_range_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push f
  have sat i A : φ.denote ρ i A ↔ Fe_row_range_d I ω f i A := readₛ fe_row_range_sat_l I ..
  have sub {i W} (hi : M.mem i ω) (hw : ∀ p, M.mem p W ↔ ∃ j, M.mem j ω ∧ I.Codes p i j) :
      M.MemberSubset W P := fun p hp => ((hw p).mp hp).elim fun j hj => (hP p).mpr ⟨i, hi, j, hj.1, hj.2⟩
  obtain ⟨A, q, hq, read⟩ := ZFC.collect_choice_l I Z φ ρ ω (by
    intro i hi
    obtain ⟨W, hW⟩ := ZF.exists_cartesianRow h I i ω
    obtain ⟨g, hg⟩ := ZF.exists_restriction h I f W
    have gt := hg.isSetFunctionFromTo hf.1 (sub hi hW)
    obtain ⟨B, hB⟩ := ZF.exists_range_of_setFunction h I gt.1 gt.2.1
    exact ⟨B, (sat i B).mpr fun x => (hB x).trans ⟨fun ⟨p, hx⟩ => by
      obtain ⟨hp, hx⟩ := (hg.2 p x).mp hx
      obtain ⟨j, hj, hp⟩ := (hW p).mp hp
      exact ⟨j, hj, p, hp, hx⟩,
      fun ⟨j, hj, p, hp, hx⟩ => ⟨p, (hg.2 p x).mpr ⟨(hW p).mpr ⟨j, hj, hp⟩, hx⟩⟩⟩⟩)
  obtain ⟨B, hB⟩ := ZF.exists_range_of_setFunction h I hq.1 hq.2.1
  have qB : M.IsSetFunctionFromTo I q ω B := ⟨hq.1, hq.2.1, fun i hi =>
    (hq.2.2 i hi).imp fun X hx => ⟨(hB X).mpr ⟨i, hx.2⟩, hx.2⟩⟩
  have src {i X} (hx : M.PairMember I i X q) := (sat i X).mp (read i X hx)
  have dis {i j X Y x} (ix : M.PairMember I i X q) (jy : M.PairMember I j Y q)
      (hx : M.mem x X) (hy : M.mem x Y) : i = j := by
    obtain ⟨_, _, p, hp, px⟩ := (src ix x).mp hx
    obtain ⟨_, _, r, hr, rx⟩ := (src jy x).mp hy
    have e := hf.2 p r x px rx
    exact (I.injective hp (e.symm ▸ hr)).1
  have bω {i X} (ix : M.PairMember I i X q) : M.Equinumerous I ω X := by
    obtain ⟨W, hW⟩ := ZF.exists_cartesianRow h I i ω
    obtain ⟨g, hg⟩ := ZF.exists_restriction h I f W
    have gt := hg.isSetFunctionFromTo hf.1 (sub (qB.input_mem_of_pairMember ix) hW)
    have out {p x} (hx : M.PairMember I p x g) : M.mem x X := by
      obtain ⟨hp, hx⟩ := (hg.2 p x).mp hx
      obtain ⟨j, hj, hp⟩ := (hW p).mp hp
      exact (src ix x).mpr ⟨j, hj, p, hp, hx⟩
    refine (ZF.equinumerous_cartesianRow h I hW).trans h I ⟨g, ⟨⟨gt.1, gt.2.1, fun p hp =>
      (gt.2.2 p hp).imp fun x hx => ⟨out hx.2, hx.2⟩⟩, fun p r x hx hy =>
        hf.2 p r x ((hg.2 p x).mp hx).2 ((hg.2 r x).mp hy).2⟩, fun x hx => ?_⟩
    obtain ⟨j, hj, p, hp, hx⟩ := (src ix x).mp hx
    exact ⟨p, (hW p).mpr ⟨j, hj, hp⟩, (hg.2 p x).mpr ⟨(hW p).mpr ⟨j, hj, hp⟩, hx⟩⟩
  obtain ⟨O, hO⟩ := KP.exists_empty K
  refine ⟨B, ⟨?_, ?_⟩, q, ⟨qB, ?_⟩, fun X hx => ((hB X).mp hx).imp fun i hi =>
    ⟨qB.input_mem_of_pairMember hi, hi⟩⟩
  · intro X hx
    obtain ⟨i, ix⟩ := (hB X).mp hx
    refine ⟨fun x hx => ((src ix x).mp hx).elim fun j ⟨_, _, _, h⟩ => hf.1.output_mem_of_pairMember h, ?_⟩
    rintro ⟨n, hn, v, hv⟩
    obtain ⟨u, hu⟩ := bω ix
    balance [ZF.omega_not_le_finite_l, ZF.exists_compositionInjection, hu.1]
  · intro X hx Y hy ne
    obtain ⟨i, ix⟩ := (hB X).mp hx
    obtain ⟨j, jy⟩ := (hB Y).mp hy
    exact ⟨O, ZF.finite_empty_l I h hw hO, fun x hx hy =>
      (ne (qB.1.2 i X Y ix ((dis ix jy hx hy).symm ▸ jy))).elim⟩
  · intro i j X ix jx
    obtain ⟨u, hu⟩ := bω ix
    obtain ⟨b, _, bw⟩ := hw.1.1
    obtain ⟨x, hx, _⟩ := hu.1.1.2.2 b bw
    balance [dis]

end YesMetaZFC.SetTheory.Combinatorics
