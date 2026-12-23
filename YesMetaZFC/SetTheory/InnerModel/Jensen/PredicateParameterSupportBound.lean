import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteParam

/-! # 有限序数支持的规范界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω e P x a b ρ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 给内部有限支持添上可由支持本身认回的严格界。 -/
theoremₛ rp_support_bound_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ρ)
    (fin : Finite_d I ω P) (small : M.MemberSubset P ρ) :
    ∃ b, M.mem b ρ ∧ M.MemberSubset P b ∧ (Num_d 0 b ∨ ∃ a, M.mem a P ∧ M.SuccessorOf b a) := by
  by_cases ne : ∃ x, M.mem x P
  · haveₛ⟨a,ap,mx⟩ := ZF.finite_max_l I Z hw lim.1 fin small ne
    obtainₛ b, ab := ⟪succₛ(a)⟫
    refine ⟨b,oc_succ_in_lim_l k lim (small a ap) ab,fun x xp => ?_,.inr ⟨a,ap,ab⟩⟩
    exact (ab x).mpr ((mx x xp).elim Or.inl (fun e => .inr (e ▸ fun _ => Iff.rfl)))
  · haveₛ⟨o,oe,ow⟩ := hw.1.1
    exact ⟨o,hw.subset_limitOrdinal k lim o ow,fun x xp => (ne ⟨x,xp⟩).elim,.inl oe⟩

end YesMetaZFC.SetTheory.InnerModel
