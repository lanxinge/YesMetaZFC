import YesMetaZFC.Model.SetTheory.Internal.TarskiVaughtSyntax
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部子结构与完整初等性

子结构码保存实际限制关系。初等性量化全部内部公式码以及全部 ω→N 赋值，
比较两张内部满足关系；不是仅对宿主标准公式的外部保持断言。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Ssub_d (c d X R N S : M.Domain) : Prop where
  source : Smdl_d I c X R
  target : Smdl_d I d N S
  subset : M.MemberSubset N X
  relation : ∀ x y, M.PairMember I x y S ↔ M.mem x N ∧ M.mem y N ∧ M.PairMember I x y R

set_predicate Ssub_formula_d / ssub_m (c d X R N S) in M using I satisfies ssub_formula_l :=
  ⟪smdl_sat_l(c, X, R) ∧ smdl_sat_l(d, N, S) ∧ N ⊆ X ∧ (∀ x y, Formula.satisfies_orderedPairMem_iff(x, y, S) ↔
    x ∈ N ∧ y ∈ N ∧ Formula.satisfies_orderedPairMem_iff(x, y, R))⟫

theorem ssub_sat_l {n} (ρ : Env M n) (c d X R N S : Term n) :
    Formula.satisfies ρ (ssub_m (𝒞 := 𝒞) c d X R N S) ↔
      Ssub_d I (c.eval ρ) (d.eval ρ) (X.eval ρ) (R.eval ρ) (N.eval ρ) (S.eval ρ) := by
  simp only [ssub_m, Formula.satisfies_conj_iff, smdl_sat_l I, Formula.satisfies_subset_iff,
    Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_weaken]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.source, h.target, h.subset, h.relation⟩⟩

/-- 任意非空内部子集的诱导结构都有实际结构码。 -/
theorem smdl_substructure_l (hZF : M.Models ZF) {c X R N} (hM : Smdl_d I c X R)
    (hN : M.MemberSubset N X) (hne : ∃ x, M.mem x N) : ∃ d S, Ssub_d I c d X R N S := by
  let ρ : Env M 1 := ⟨fun _ => R, fun _ => R⟩
  let φ : BinarySchema 1 := { code := closedₛ Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2) }
  obtain_dep ⟨d, S, hS, hs⟩ := smdl_exists_l I hZF φ ρ hne
  refine_pack ⟨d, S, hM, hS, hN, fun x y => (hs x y).trans ?_⟩
  exact and_congr Iff.rfl (and_congr Iff.rfl (readₛ Formula.satisfies_orderedPairMem_iff I _ _ _ _))

noncomputable def Selem_d (ω c d : M.Domain) : Prop := ∃ X R N S C,
  Ssub_d I c d X R N S ∧ Scode_d I ω C ∧ ∀ a f, M.mem a C → M.IsSetFunctionFromTo I f ω N →
    (Satisfies_d I ω c a f ↔ Satisfies_d I ω d a f)

set_predicate Selem_check_d / selem_m (ω c d) in M using I satisfies selem_read_l :=
  ⟪∃ X R N S C, ssub_sat_l(c, d, X, R, N, S) ∧ scode_sat_l(ω, C) ∧
    (∀ a ∈ C, ∀ f, Formula.satisfies_isFunctionFromTo_iff(f, ω, N) → (satisfies_sat_l(ω, c, a, f) ↔
    satisfies_sat_l(ω, d, a, f)))⟫


theorem selem_sat_l (hE : Extensional M) {n} (ρ : Env M n) (ω c d : Term n) :
    Formula.satisfies ρ (selem_m (𝒞 := 𝒞) ω c d) ↔ Selem_d I (ω.eval ρ) (c.eval ρ) (d.eval ρ) := by
  rw [selem_read_l I hE]
  exact exists_congr fun X => exists_congr fun R => exists_congr fun N => exists_congr fun S =>
    exists_congr fun C => and_congr Iff.rfl (and_congr Iff.rfl
      ⟨fun h a f ha hf => h a ha f hf, fun h a ha f hf => h a f ha hf⟩)

/-- 初等性不依赖码内存在量化见证的选择，恢复到指定的两份实际结构。 -/
theorem selem_decode_l (hE : Extensional M) {ω c d X R N S C}
    (hS : Ssub_d I c d X R N S) (hC : Scode_d I ω C) :
    Selem_d I ω c d ↔ ∀ a f, M.mem a C → M.IsSetFunctionFromTo I f ω N →
      (Satisfies_d I ω c a f ↔ Satisfies_d I ω d a f) := by
  constructor
  · rintro ⟨Y, Q, B, T, D, hT, hD, h⟩
    obtain ⟨rfl, rfl⟩ := smdl_unique_l I hS.source hT.source
    obtain ⟨rfl, rfl⟩ := smdl_unique_l I hS.target hT.target
    have he := scode_unique_l I hE hC hD
    exact he ▸ h
  · exact fun h => ⟨X, R, N, S, C, hS, hC, h⟩

end YesMetaZFC.SetTheory.Internal
