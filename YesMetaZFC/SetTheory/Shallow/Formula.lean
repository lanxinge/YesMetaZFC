import YesMetaZFC.SetTheory.Shallow.Operations
import YesMetaZFC.SetTheory.Card.Basic
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 复用已有的集合论公式，补齐集合运算的读法 -/
namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  {d : Nat} (ρ : Env M d)

derive_free_closed Formula.isDisjoint
derive_free_closed Formula.isUnionOfTwo

theorem subset_sat_l (X Y : Term d) :
    Formula.satisfies ρ (Formula.subset X Y) ↔ M.MemberSubset (X.eval ρ) (Y.eval ρ) :=
  Formula.satisfies_subset_iff ρ X Y

theorem empty_sat_l (X : Term d) :
    Formula.satisfies ρ (Formula.isEmpty X) ↔ Empty_d (X.eval ρ) := by
  simp only [Formula.isEmpty, Empty_d, Formula.satisfies_forall_iff,
    Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken]

theorem inter_sat_l (Z X Y : Term d) :
    Formula.satisfies ρ (Formula.isIntersection Z X Y) ↔
      Inter_d (Z.eval ρ) (X.eval ρ) (Y.eval ρ) := by
  simp only [Formula.isIntersection, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, Inter_d]

theorem diff_sat_l (Z X Y : Term d) :
    Formula.satisfies ρ (Formula.isDifference Z X Y) ↔
      Diff_d (Z.eval ρ) (X.eval ρ) (Y.eval ρ) := by
  simp only [Formula.isDifference, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, Diff_d]

theorem image_sat_l (U F X : Term d) :
    Formula.satisfies ρ (Formula.isImage 𝒞 U F X) ↔
      Image_d I (U.eval ρ) (F.eval ρ) (X.eval ρ) := by
  simp only [Formula.isImage, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_existsMem_iff,
    Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, Image_d]
  rfl

theorem preimage_sat_l (U F Y : Term d) :
    Formula.satisfies ρ (Formula.isPreimage 𝒞 U F Y) ↔
      Preimage_d I (U.eval ρ) (F.eval ρ) (Y.eval ρ) := by
  simp only [Formula.isPreimage, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_existsMem_iff,
    Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, Preimage_d]
  rfl

set_predicate existing Nonempty_d / nonempty_m (X) in M := ⟪∃ x, x ∈ X⟫

set_predicate existing Comp_d / comp_m[𝒞] (H G F A) in M using I :=
  ⟪∀ x z, Formula.satisfies_orderedPairMem_iff(x, z, H) ↔ x ∈ A ∧
    ∃ y, Formula.satisfies_orderedPairMem_iff(x, y, F) ∧ Formula.satisfies_orderedPairMem_iff(y, z, G)⟫

theorem identity_sat_l (h : Extensional M) (F A : Term d) :
    Formula.satisfies ρ (Formula.isIdentityOn 𝒞 F A) ↔ Identity_d I (F.eval ρ) (A.eval ρ) := by
  simp only [Formula.isIdentityOn, Identity_d, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_orderedPairMem_iff I,
    Formula.satisfies_extensionalEq_iff_eq h, Definitional.Term.eval_weaken]
  rfl

set_predicate existing Constant_d / constant_m[𝒞] (F A c) in M using I :=
  ⟪∀ x y, Formula.satisfies_orderedPairMem_iff(x, y, F) ↔
    x ∈ A ∧ Formula.satisfies_extensionalEq_iff_eq(y, c)⟫

set_predicate existing Reverse_d / reverse_m[𝒞] (H F) in M using I :=
  ⟪∀ x y, Formula.satisfies_orderedPairMem_iff(y, x, H) ↔ Formula.satisfies_orderedPairMem_iff(x, y, F)⟫

end YesMetaZFC.SetTheory.Shallow
