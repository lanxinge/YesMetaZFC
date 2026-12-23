import YesMetaZFC.SetTheory.LargeCardinal.Extender.SourceLimit
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSourceModel

/-! # 极限 Jensen 层上的内部扩张子良基性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S d P x a A V n H D F q p α β E B J : M.Domain}
variable {L Q T W K K' O C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z

/-- 在极限 Jensen 源上从已有的分离和收集程序回收下降列。 -/
theoremₛ Ep_source_d.level_branch_l (source : Ep_source_d I ω d K X R)
    (lim : M.IsLimitOrdinal α) (lx : InnerModel.Ja_value_d A α X) : Sc_branch_d ω X := by
  haveₛ⟨c,model⟩ := source.code
  have ne : Nonempty {x // M.mem x X} := ⟨⟨ω,source.omega_mem⟩⟩
  have minus := ja_source_model_l Z source.omega lim lx source.omega_mem model
    source.theory.separation source.collection ne
  exact ja_source_branch_l Z source.omega lim.1 lx source.omega_mem ne
    (ZFCMinus.models_kp_l minus) (ja_minus_separation_l minus)

/-- 只要两边都是极限 Jensen 源，施加方有幂集并且含有这一张测度图，
任意呈示的有限支撑直极限都良基。供体无需幂集。 -/
theoremₛ It_local_d.level_wf_l (dc : Dc_d I ω)
    (source : Ep_source_d I ω d K X R) (owner : Ep_source_d I ω d K' Y S)
    (lim : M.IsLimitOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (lim' : M.IsLimitOrdinal β) (ly : InnerModel.Ja_value_d B β Y)
    (power : Sc_power_d X) (fx : M.mem F X)
    (agree : Ea_agree_d ω d Y X) (loc : It_local_d I ω Y S d L F)
    (sys : Ep_system_d I ω d L X R F J O Q D p T V) (end' : Di_limit_d D p T V q C W)
    (model : Smdl_d I c C W) (elem : Di_elementary_d I ω O D p T V) : Wf_rel_d C W := by
  have cover : Sc_cover_d X := by
    intro a ax
    haveₛ⟨H,hx,tr,ah⟩ := ja_transitive_enclosure_l Z lx ax
    exact ⟨H,hx,tr,tr _ ah⟩
  exact loc.source_wf_l Z source owner dc (source.level_branch_l Z lim lx) cover power fx
    (fun n E P nw sp sub => (agree n E P nw sp sub).symm) (owner.level_branch_l Z lim' ly)
    sys end' model elem

end YesMetaZFC.SetTheory.LargeCardinal
