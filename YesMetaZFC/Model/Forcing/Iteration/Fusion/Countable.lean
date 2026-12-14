import YesMetaZFC.Model.Forcing.Iteration.Condition.Support
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! # 内部可数条件族的支撑并

实际函数图与值域把条件族的可数性传给支撑集合族，再由原 ZFC 可数并定理计数。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

/-- 可数条件族的可数坐标并；各支撑只需可数。 -/
theoremₛ row_countable_coords_l (hZFC : M.Models ZFC) {ω J} (hω : M.IsOmega ω)
    (hJ : M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) J ω)
    (hS : ∀ p, M.mem p J → Row_supp_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) true ω p) : ∃ C,
    (∀ i, M.mem i C ↔ ∃ p, M.mem p J ∧ ∃ s, Entry_d M i s p) ∧
    M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) C ω := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  have total p (_ : M.mem p J) : ∃ D, Coord_d M p D := by
    obtain ⟨D, hD⟩ := coord_exists_l M hZF p
    exact ⟨D, hD⟩
  obtainₛ X, hX, F, hF, hFF := ⟪p ∈ J ↦ D | Coord_d(p, D)⟫ using I
  case unique => exact fun p _ D E hD hE => coord_unique_l M hZF.1 hD hE
  obtain ⟨f, hf⟩ := ZFC.surjection_bound_l I hZFC hF (by
    intro D hD
    obtain_dep ⟨p, hp, hpd⟩ := (hX D).mp hD
    exact ⟨p, hp, (hFF p D).mpr ⟨hp, hpd⟩⟩)
  obtain ⟨g, hg⟩ := hJ
  obtainₛ C, hC := ⟪⋃X⟫
  refine ⟨C, fun i => ?_, ZFC.countable_union_l I hZFC hω
    (ZF.exists_compositionInjection hZF I hf hg) hC (fun D hD => ?_)⟩
  · constructor
    · rintro hi
      obtain_dep ⟨D, hD, hiD⟩ := (hC i).mp hi
      obtain_dep ⟨p, hp, hpd⟩ := (hX D).mp hD
      exact ⟨p, hp, (hpd i).mp hiD⟩
    · rintro ⟨p, hp, hi⟩
      obtain ⟨D, hD⟩ := total p hp
      exact (hC i).mpr ⟨D, (hX D).mpr ⟨p, hp, hD⟩, (hD i).mpr hi⟩
  · obtain_dep ⟨p, hp, hpd⟩ := (hX D).mp hD
    obtain_dep ⟨E, hE, he⟩ := hS p hp
    exact coord_unique_l M hZF.1 hE hpd ▸ he

end YesMetaZFC.Model.Forcing.Internal
