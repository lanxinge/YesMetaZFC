import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeElementaryMap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSingleTerm
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerLos

/-! # 本级纯公式的常值像
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P b A n h H D F β m E B J L Q : M.Domain}
variable {U G ρ σ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 常值图对低到本级的一切纯参数公式初等。这里无需为变参数选名字。 -/
theoremₛ Eu_action_d.pure_map_l (ht : Ra_height_d β Y)
    (lev : Rth_level_d k ω c X θ n A ρ) (nm : M.MemberSubset n m)
    (dst : Rth_level_d k ω b Y β n E ν) :
    Rp_map_d act.quot.source.model act.quot.target (.step θ n A ρ) (.step β n E ν) j := by
  have uq := act.quot
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have fn := act.elementary.inject.1
  haveₛ⟨_,xx⟩ := uq.source.model.1.2.1
  have ot := (uq.source.ready.1.nonempty_limit_l Z oa lx xx).1
  have low : M.MemberSubset ρ X := fun _ h =>
    ((uq.source.ready.1 _).mp (lev.unfold_l.2.1.sub_l ot _ h)).1
  have sub := (act.image_l Z ht lev nm dst).sub
  have pres : Rg_map_d uq.source.model uq.target A ρ E ν j :=
    fun pr hc => act.elementary_l Z ht lev dst pr hc nm
  exact pres.pure_l Z uq.source.model uq.target (ja_value_trans_l K lx) uq.collapse.transitive
    uq.source.amenable.1 (uq.level_l Z).2.1 low sub fn

end YesMetaZFC.SetTheory.LargeCardinal
