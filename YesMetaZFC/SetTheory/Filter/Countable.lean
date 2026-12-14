import YesMetaZFC.SetTheory.Filter.Relative
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 滤子族的内部可数交性质

只要求每个内部 ω 族有共同成员，不附加任意 κ 短交封闭或选择公理。
-/
namespace YesMetaZFC.SetTheory.FilterZF
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Cc_d / cc_m (ω D U) in M :=
  ⟪∀ F, fn0_sat_l(ω, U, F) → ∃ v ∈ D,  ∀ n B, n ∈ ω → rd_entry_sat_l(n, B, F) → v ∈ B⟫

end YesMetaZFC.SetTheory.FilterZF
