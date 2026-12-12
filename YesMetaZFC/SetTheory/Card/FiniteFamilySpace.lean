import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! # 内部有限子集全集的基数界 -/

namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 内部有限子集由有限序列的值域给出。 -/
theorem finite_family_space_l (h : M.Models ZF) {ω μ S} (hw : M.IsOmega ω)
    (μi : M.IsInfiniteCardinal I ω μ) (size : M.CardinalLessOrEqual I S μ) :
    ∃ B, (∀ H, M.mem H B ↔ M.MemberSubset H S ∧ Finite_d I ω H) ∧ M.CardinalLessOrEqual I B μ := by
  obtain ⟨P, hP⟩ := ZF.exists_powerSet h S
  let φ : UnarySchema 1 := {code := closedₛ finite_m 𝒞 (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  obtain ⟨B, hB⟩ := ZF.separation_exists_d h φ ρ P
  have base H : M.mem H B ↔ M.MemberSubset H S ∧ Finite_d I ω H :=
    (hB H).trans (and_congr (hP H) (by exact readₛ finite_sat_l I h.1 ..))
  obtain ⟨W, hW⟩ := ZF.fseq_space_exists_l I h hw S
  let ψ : BinarySchema 0 := {code := closedₛ (Formula.isRange 𝒞 .newest (.bound 1))}
  let η : Env M 0 := ⟨Fin.elim0, fun _ => S⟩
  have sat f H : ψ.denote η f H ↔ M.IsRangeOf I H f := by
    simp only [schema_eval, ψ, Formula.satisfies_isRange_iff I]
    rfl
  obtain ⟨g, hg, read⟩ := ZF.exists_setFunctionFromTo_of_denote h I ψ η (source := W) (target := B)
    (fun f hf => by
      obtain ⟨n, _, ff⟩ := (hW f).mp hf
      exact (ZF.exists_range_of_setFunction h I ff.1 ff.2.1).imp fun H hr => (sat f H).mpr hr)
    (fun f _ U V hu hv => ((sat f U).mp hu).eq h.1 ((sat f V).mp hv))
    (fun f H hf hh => by
      obtain ⟨n, nw, ff⟩ := (hW f).mp hf
      have hr := (sat f H).mp hh
      have fh : M.IsSetFunctionFromTo I f n H := ⟨ff.1, ff.2.1, fun i hi =>
        (ff.2.2 i hi).imp fun x hx => ⟨(hr x).mpr ⟨i, hx.2⟩, hx.2⟩⟩
      exact (base H).mpr ⟨fun x hx => ((hr x).mp hx).elim fun i hi => ff.output_mem_of_pairMember hi,
        ZF.finite_image_l I h hw ⟨n, nw, ZF.exists_inclusionInjection h I (fun _ h => h)⟩ fh
          (fun x hx => ((hr x).mp hx).imp fun i hi => ⟨ff.input_mem_of_pairMember hi, hi⟩)⟩)
  have onto : M.IsSetSurjectiveOnto I g W B := by
    intro H hh
    obtain ⟨hs, n, nw, f, hf⟩ := (base H).mp hh
    classical
    by_cases ne : ∃ x, M.mem x H
    · obtain ⟨x, hx⟩ := ne
      obtain ⟨v, hv, back⟩ := ZF.injection_retract_l I h hf (fun _ h => h) hx
      have vS : M.IsSetFunctionFromTo I v n S := ⟨hv.1, hv.2.1, fun i hi =>
        (hv.2.2 i hi).imp fun x hx => ⟨hs x hx.1, hx.2⟩⟩
      have rr : M.IsRangeOf I H v := fun a => ⟨fun ha => (hf.1.2.2 a ha).imp fun i hi => back a i hi.2,
        fun ⟨i, hi⟩ => hv.output_mem_of_pairMember hi⟩
      have vw := (hW v).mpr ⟨n, nw, vS⟩
      exact ⟨v, vw, (read v H).mpr ⟨vw, (sat v H).mpr rr⟩⟩
    · obtain ⟨z, hz, zw⟩ := hw.1.1
      have zz : M.IsSetFunctionFromTo I z z S := ⟨⟨fun p hp => (hz p hp).elim,
        fun _ _ _ ⟨p, _, hp⟩ _ => (hz p hp).elim⟩,
        fun i => iff_of_false (hz i) (fun ⟨_, p, _, hp⟩ => hz p hp), fun i hi => (hz i hi).elim⟩
      have zr : M.IsRangeOf I H z := fun a => iff_of_false (fun h => ne ⟨a, h⟩) (fun ⟨i, hi⟩ =>
        hz i (zz.input_mem_of_pairMember hi))
      have zs := (hW z).mpr ⟨z, zw, zz⟩
      exact ⟨z, zs, (read z H).mpr ⟨zs, (sat z H).mpr zr⟩⟩
  exact ⟨B, base, ZF.ordinal_image_bound_l I h μi.1.1 (ZF.fseq_bound_l I h hw μi size hW) hg onto⟩

end YesMetaZFC.SetTheory.ZF
