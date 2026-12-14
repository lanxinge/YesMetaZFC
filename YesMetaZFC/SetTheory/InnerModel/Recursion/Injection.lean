import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # 有界公式表示的单射图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Co_inj0_d / co_inj0_m (X W f) in M using (Extensional M) :=
  ⟪fn0_sat_l(X,W,f) ∧ ∀ a ∈ X, ∀ b ∈ X, ∀ n ∈ W,
    rd_entry0_sat_l(a,n,f) → rd_entry0_sat_l(b,n,f) → Formula.satisfies_extensionalEq_iff_eq(a,b)⟫

theoremₛ co_inj0_delta_l {d} (X W f : Term d) : (co_inj0_m X W f).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.atom ..))))))

theoremₛ co_inj0_iff_l (K : M.Models KP) {X W f} :
    Co_inj0_d X W f ↔ M.IsSetInjectionFromTo (kp_pair_l K) f X W := by
  constructor
  · intro h
    have fn := fn0_function_l K h.1
    exact ⟨fn,fun a b n an bn => h.2 a (fn.input_mem_of_pairMember an) b (fn.input_mem_of_pairMember bn)
      n (fn.output_mem_of_pairMember an) an bn⟩
  · intro h
    exact ⟨fn0_of_function_l K h.1,fun a _ b _ n _ => h.2 a b n⟩

end YesMetaZFC.SetTheory.InnerModel
