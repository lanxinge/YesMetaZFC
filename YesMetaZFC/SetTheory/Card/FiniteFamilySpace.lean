import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! # 内部有限子集全集的基数界 -/

namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 内部有限子集由有限序列的值域给出。 -/
theoremₛ finite_family_space_l (h : M.Models ZF) {ω μ S} (hw : M.IsOmega ω)
    (μi : M.IsInfiniteCardinal I ω μ) (size : M.CardinalLessOrEqual I S μ) :
    ∃ B, (∀ H, M.mem H B ↔ M.MemberSubset H S ∧ Finite_d I ω H) ∧ M.CardinalLessOrEqual I B μ := by
  obtainₛ B, base := ⟪H ∈ 𝒫(S) | Finite_d(ω, H)⟫ using I
  obtain ⟨W, hW⟩ := ZF.fseq_space_exists_l I h hw S
  let ψ : BinarySchema 0 := {code := closedₛ (Formula.isRange 𝒞 .newest (.bound 1))}
  let η : Env M 0 := ⟨Fin.elim0, fun _ => S⟩
  have sat f H : ψ.denote η f H ↔ M.IsRangeOf I H f := by
    simp only [schema_eval, ψ, Formula.satisfies_isRange_iff I]
    rfl
  obtainₛ g, hg, read := ⟪f ∈ W ↦ H ∈ B | sat(f, H)⟫ using I
  case total =>
    intro f hf
    obtain ⟨n, _, ff⟩ := (hW f).mp hf
    exact ZF.exists_range_of_setFunction h I ff.1 ff.2.1
  case unique => exact fun f _ U V hu hv => hu.eq h.1 hv
  case bound =>
    intro f H hf hh
    obtain ⟨n, nw, ff⟩ := (hW f).mp hf
    have hr := hh
    have fh : M.IsSetFunctionFromTo I f n H := ⟨ff.1, ff.2.1, fun i hi =>
      (ff.2.2 i hi).imp fun x hx => ⟨(hr x).mpr ⟨i, hx.2⟩, hx.2⟩⟩
    exact (base H).mpr ⟨fun x hx => ((hr x).mp hx).elim fun i hi => ff.output_mem_of_pairMember hi,
      ZF.finite_image_l I h hw ⟨n, nw, ZF.exists_inclusionInjection h I (fun _ h => h)⟩ fh
        (fun x hx => ((hr x).mp hx).imp fun i hi => ⟨ff.input_mem_of_pairMember hi, hi⟩)⟩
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
      exact ⟨v, vw, (read v H).mpr ⟨vw, rr⟩⟩
    · obtain ⟨z, hz, zw⟩ := hw.1.1
      have zz : M.IsSetFunctionFromTo I z z S := ⟨⟨fun p hp => (hz p hp).elim,
        fun _ _ _ ⟨p, _, hp⟩ _ => (hz p hp).elim⟩,
        fun i => iff_of_false (hz i) (fun ⟨_, p, _, hp⟩ => hz p hp), fun i hi => (hz i hi).elim⟩
      have zr : M.IsRangeOf I H z := fun a => iff_of_false (fun h => ne ⟨a, h⟩) (fun ⟨i, hi⟩ =>
        hz i (zz.input_mem_of_pairMember hi))
      have zs := (hW z).mpr ⟨z, zw, zz⟩
      exact ⟨z, zs, (read z H).mpr ⟨zs, zr⟩⟩
  exact ⟨B, base, ZF.ordinal_image_bound_l I h μi.1.1 (ZF.fseq_bound_l I h hw μi size hW) hg onto⟩

end YesMetaZFC.SetTheory.ZF
