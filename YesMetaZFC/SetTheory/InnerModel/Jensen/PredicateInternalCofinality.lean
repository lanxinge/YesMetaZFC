import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSourcePower

/-! # 内部共尾度和最大基数
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X e d f g i a b μ κ : M.Domain}

variable (l : M.Models KP) in
/-- 层内有无界映射的最短序数长度。允许任意枚举次序。 -/
set_predicate Ra_cf_d / ra_cf_m (d μ X) in M using l,l.1 :=
  ⟪d ∈ X ∧ μ ∈ X ∧ KP.ord0_sat_l(d) ∧ KP.limit0_sat_l(μ) ∧
    (∃ f ∈ X, Fn0_d(d,μ,f) ∧ Ra_unbounded_d(d,μ,f)) ∧
    ∀ i ∈ d, ∀ g ∈ X, Fn0_d(i,μ,g) → ¬ Ra_unbounded_d(i,μ,g)⟫

theoremₛ Ra_cf_d.unique_l (k : M.Models KP)
    (a : Ra_cf_d d μ X) (b : Ra_cf_d e μ X) : d = e := by
  rcases KP.ordinal_trichotomy_l k a.2.2.1 b.2.2.1 with eq | de | ed
  · exact eq
  · haveₛ⟨f,fx,ff,co⟩ := a.2.2.2.2.1
    exact (b.2.2.2.2.2 _ de _ fx ff co).elim
  haveₛ⟨f,fx,ff,co⟩ := b.2.2.2.2.1
  exact (a.2.2.2.2.2 _ ed _ fx ff co).elim

theoremₛ Ra_largest_d.unique_l (k : M.Models KP)
    (a : Ra_largest_d μ X) (b : Ra_largest_d κ X) : μ = κ := by
  rcases KP.ordinal_trichotomy_l k a.1.2.1 b.1.2.1 with eq | lt | gt
  · exact eq
  · exact (b.1.2.2 _ lt (a.2 _ b.1.1)).elim
  exact (a.1.2.2 _ gt (b.2 _ a.1.1)).elim

end YesMetaZFC.SetTheory.InnerModel
