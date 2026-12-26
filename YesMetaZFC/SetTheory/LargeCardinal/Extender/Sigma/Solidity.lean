import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.UpperBlock
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterFiniteImage

/-! # 有限高参数与坚实性见证的像
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P b n h H F p E B J L Q U G ρ : M.Domain}
variable {θ h' p' K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 高位见证不要求其界低于投射。先搬运有限尾参数的全部成员，
再将该位的实际整表连同低级常量包一起送出。 -/
theoremₛ Eu_action_d.solid_l (ht : Ra_height_d θ X) (lev : Rth_level_d k ω c X θ n C ρ)
    (keep : Eu_preserve_d ω d L F J C θ E) (fin : Finite_d I ω p)
    (solid : Rp_solid_d C p h) (pp : Rd_entry_d p p' j) (hh : Rd_entry_d h h' j) :
    Rp_solid_d E p' h' := by
  have uq := act.quot
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have ot := (ht.nonempty_limit_l Z oa lx (act.elementary.inject.1.input_mem_of_pairMember pp)).1
  exact (act.elementary.s0_l I).solid_l Z uq.source.omega uq.source.model uq.target
    (ja_value_trans_l K lx) uq.collapse.transitive uq.source.amenable.1 ot lev fin solid pp hh
    (fun {_ _ _ _ _ _} => act.table_image_l Z keep)

end YesMetaZFC.SetTheory.LargeCardinal
