import YesMetaZFC.Model.Forcing.Check.Syntax

/-! # 反包含条件序的一阶定义 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Co_subset_native_d / co_subset_m (C Q) in M satisfies co_subset_read_l :=
  ⟪∀ p q, entry_sat_l(p,q,Q) ↔ p ∈ C ∧ q ∈ C ∧ q ⊆ p⟫

theoremₛ co_subset_sat_l (hE : Extensional M) {n} (ρ : Env M n) (C Q : Term n) :
    Formula.satisfies ρ (co_subset_m C Q) ↔
    ∀ p q, Entry_d M p q (Q.eval ρ) ↔ M.mem p (C.eval ρ) ∧ M.mem q (C.eval ρ) ∧ M.MemberSubset q p := by
  simp (disch := assumption) only [co_subset_read_l, Co_subset_native_d]
  rfl

end YesMetaZFC.Model.Forcing.Internal
