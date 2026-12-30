import YesMetaZFC.SetTheory.Ideal.StationaryLimit
import YesMetaZFC.SetTheory.Ideal.StationaryIntersection

/-! # 平稳集的自身累积点仍然平稳 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}
variable {ω S i x h H L T ν θ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z

/-- 保留平稳集中也是它自身累积点的点，仍得平稳集。 -/
theoremₛ Oc_stationary_d.derived_l (hw : M.IsOmega ω) (wt : M.mem ω θ)
    (reg : M.IsRegularCardinal I θ) (stat : Oc_stationary_d θ S) :
    ∃ T, Oc_stationary_d θ T ∧ ∀ ν, M.mem ν T ↔ M.mem ν S ∧ Oc_acc_d S ν := by
  obtainₛ T,read := ⟪ν ∈ S | Oc_acc_d(S,ν)⟫
  refine ⟨T,⟨fun _ h => stat.1 _ ((read _).mp h).1,?_⟩,read⟩
  intro L club
  haveₛ⟨H,sh,part⟩ := stat.inter_club_l I Z hw wt reg club
  haveₛ⟨ν,nh,start,reach⟩ := sh.self_acc_l Z hw wt reg
  have ⟨ns,nl⟩ := (part _).mp nh
  refine ⟨ν,(read _).mpr ⟨ns,?_,?_⟩,nl⟩
  · haveₛ⟨x,xn,xh⟩ := start
    exact ⟨x,xn,((part _).mp xh).1⟩
  intro i iv
  haveₛ⟨x,xn,ix,xh⟩ := reach _ iv
  exact ⟨x,xn,ix,((part _).mp xh).1⟩

end YesMetaZFC.SetTheory.Ideal
