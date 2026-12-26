import YesMetaZFC.SetTheory.Shallow.Formula
import YesMetaZFC.SetTheory.Shallow.Witness

/-! # 已有的子集族与函数图族 -/
namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Sets_d / sets_m (H A) in M := ⟪∀ S ∈ H, subset_sat_l(S,A)⟫
set_predicate Graphs_d / graphs_m[𝒞] (H A B) in M using I :=
  ⟪∀ F ∈ H, Formula.satisfies_isFunctionFromTo_iff(F,A,B)⟫
set_predicate Join_d / join_m (U H A) in M := ⟪∀ x, x ∈ U ↔ x ∈ A ∧ ∃ S ∈ H, x ∈ S⟫
set_predicate Meet_d / meet_m (U H A) in M := ⟪∀ x, x ∈ U ↔ x ∈ A ∧ ∀ S ∈ H, x ∈ S⟫
set_predicate Seq_d / seq_m[𝒞] (U H S B) in M using I :=
  ⟪∀ y, y ∈ U ↔ y ∈ B ∧ ∃ F ∈ H, ∃ x ∈ S, Formula.satisfies_orderedPairMem_iff(x,y,F)⟫

variable (k : M.Models KP)
include k

theorem join_l (H A : M.Domain) : ∃ U, Join_d U H A := by
  obtainₛ U,h := ⟪x ∈ A | ∃ S ∈ H, x ∈ S⟫ via₀ k
  exact ⟨U,h⟩

theorem meet_l (H A : M.Domain) : ∃ U, Meet_d U H A := by
  obtainₛ U,h := ⟪x ∈ A | ∀ S ∈ H, x ∈ S⟫ via₀ k
  exact ⟨U,h⟩

theorem seq_l (H S B : M.Domain) : ∃ U, Seq_d (kp_pair_l k) U H S B := by
  obtainₛ U,h := ⟪y ∈ B | ∃ F ∈ H, ∃ x ∈ S, rd_entry0_sat_l(x,y,F)⟫ via₀ k
  exact ⟨U,h⟩

end YesMetaZFC.SetTheory.Shallow
