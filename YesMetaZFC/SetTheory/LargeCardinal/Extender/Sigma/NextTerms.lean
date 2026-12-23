import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.UpperBlock
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeElementaryMap

/-! # 正次数作用的高一行单值项
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P b A n z h H F β E B J L Q U : M.Domain}
variable {G ρ τ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top

theoremₛ Eu_action_d.next_map_l (dst : Rth_level_d k ω b Y β n E τ)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ ν) :
    Rg_map_d act.quot.source.model act.quot.target A ρ E ν j :=
  fun pr hc => act.sup_block_l Z top dst keep img pr hc

/-- 常值图也对高一行的单值定义双向保真。 -/
theoremₛ Eu_action_d.next_terms_l (dst : Rth_level_d k ω b Y β n E τ)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ ν) :
    Rp_map_d act.quot.source.model act.quot.target (.step θ n A ρ) (.step β n E ν) j := by
  have uq := act.quot
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  haveₛ⟨_,_,_,_,_,hu,ux⟩ := top.layer.initial
  have low : M.MemberSubset ρ X := fun _ h => ux _ ((hu _).mp h).1
  have fn := act.elementary.inject.1
  have sub : M.MemberSubset ν Y := by
    intro z zv
    haveₛ⟨_,_,_,ix,zx⟩ := (img _).mp zv
    exact uq.collapse.transitive _ (fn.output_mem_of_pairMember ix) _ zx
  exact Rg_map_d.pure_l Z uq.source.model uq.target
    (ja_value_trans_l K lx) uq.collapse.transitive uq.source.amenable.1 (uq.level_l Z).2.1 low sub fn
    (act.next_map_l Z top dst keep img)

end YesMetaZFC.SetTheory.LargeCardinal
