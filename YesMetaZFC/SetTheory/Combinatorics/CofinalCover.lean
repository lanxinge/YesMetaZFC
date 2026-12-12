import YesMetaZFC.SetTheory.Card.Basic
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 由共尾列截取有编号集合 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Cf_cut_d / cf_cut_m (L f F i B) in M using I :=
  ⟪∃ a, Formula.satisfies_orderedPairMem_iff(i, a, L) ∧
    ∀ A, A ∈ B ↔ A ∈ F ∧ ∃ j ∈ a, Formula.satisfies_orderedPairMem_iff(A, j, f)⟫

/-- 共尾列在编号域上取初段，得到覆盖原集的实际小集合列。 -/
theorem cf_cut_family_l (Z : M.Models ZF) {μ κ L F f}
    (lf : M.IsSetFunctionFromTo I L μ κ) (hf : M.IsSetInjectionFromTo I f F κ)
    (co : ∀ j, M.mem j κ → ∃ i a, M.PairMember I i a L ∧ M.mem j a) :
    ∃ Q C, M.IsSetFunctionFromTo I C μ Q ∧
      (∀ i B, M.PairMember I i B C → M.MemberSubset B F ∧
        ∃ a, M.mem a κ ∧ M.CardinalLessOrEqual I B a) ∧
      ∀ A, M.mem A F → ∃ i B, M.PairMember I i B C ∧ M.mem A B := by
  obtain ⟨Q, hQ⟩ := ZF.exists_powerSet Z F
  let φ : BinarySchema 3 := {code := closedₛ (cf_cut_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => L, fun _ => L⟩ : Env M 1).push f).push F
  have read i B : φ.denote ρ i B ↔ Cf_cut_d I L f F i B := readₛ cf_cut_sat_l I _ _ _ _ _ _
  obtain ⟨C, hC, hc⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := μ) (target := Q) (by
    intro i hi
    obtain ⟨a, _, hia⟩ := lf.2.2 i hi
    let ψ : UnarySchema 2 := {code := closedₛ (Formula.existsMem (.bound 1)
      (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3)))}
    let η := (⟨fun _ => f, fun _ => f⟩ : Env M 1).push a
    obtain ⟨B, hB⟩ := ZF.separation_exists_d Z ψ η F
    have sat A : ψ.denote η A ↔ ∃ j, M.mem j a ∧ M.PairMember I A j f := by
      simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_orderedPairMem_iff I]
      rfl
    exact ⟨B, (read i B).mpr ⟨a, hia, fun A => (hB A).trans (and_congr_right fun _ => sat A)⟩⟩) (by
    intro i _ B D hB hD
    obtain ⟨a, ha, hB⟩ := (read i B).mp hB
    obtain ⟨b, hb, hD⟩ := (read i D).mp hD
    have he := lf.1.2 i a b ha hb
    subst b
    exact Z.1.eq_of_same_members B D (fun A => (hB A).trans (hD A).symm)) (by
    intro i B _ hiB
    obtain ⟨_, _, h⟩ := (read i B).mp hiB
    exact (hQ B).mpr (fun A ha => ((h A).mp ha).1))
  refine ⟨Q, C, hC, ?_, ?_⟩
  · intro i B hiB
    obtain ⟨a, hia, hB⟩ := (read i B).mp ((hc i B).mp hiB).2
    obtain ⟨g, hg⟩ := ZF.exists_restriction Z I f B
    have hsub : M.MemberSubset B F := fun A ha => ((hB A).mp ha).1
    have gf := hg.isSetFunctionFromTo hf.1 hsub
    refine ⟨hsub, a, lf.output_mem_of_pairMember hia, g, ⟨gf.1, gf.2.1, ?_⟩, ?_⟩
    · intro A hA
      obtain ⟨_, j, hj, hAj⟩ := (hB A).mp hA
      exact ⟨j, hj, (hg.2 A j).mpr ⟨hA, hAj⟩⟩
    · exact fun A B j ha hb => hf.2 A B j ((hg.2 A j).mp ha).2 ((hg.2 B j).mp hb).2
  · intro A hA
    obtain ⟨j, hj, hAj⟩ := hf.1.2.2 A hA
    obtain ⟨i, a, hia, hja⟩ := co j hj
    obtain ⟨B, _, hB⟩ := hC.2.2 i (lf.input_mem_of_pairMember hia)
    obtain ⟨b, hib, hb⟩ := (read i B).mp ((hc i B).mp hB).2
    have he := lf.1.2 i a b hia hib
    subst b
    exact ⟨i, B, hB, (hb A).mpr ⟨hA, j, hja, hAj⟩⟩

end YesMetaZFC.SetTheory.Combinatorics
