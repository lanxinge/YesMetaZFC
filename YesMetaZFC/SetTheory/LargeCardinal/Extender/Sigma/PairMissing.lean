import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PairWitness

/-! # 最早缺失对在真低末界上的缺表保持
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P a b A V h H D F q p β E B J : M.Domain}
variable {L Q T U W G ζ ρ τ θ h' p' q' K ζ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (ht : Ra_height_d θ X) (hy : Ra_height_d β Y)
    (row : Rth_next_d k ω c X θ A ρ D) (dst : Rth_next_d k ω b Y β E τ V)
    (up : Eu_next_d k ω c X b Y d j A ρ E τ h)
    (hh : Rd_entry_d h h' j) (pp : Rd_entry_d p p' j)
include ht hy row dst up hh pp

omit ht hy in
/-- 用实际的下一行解释缺表。此处 ζ 严格低于投射，
目标只需在 sup j[ζ] 处有表即可导出矛盾。 -/
theoremₛ Eu_action_d.next_missing_l (weak : Ew_weak_d d X Y)
    (first : Rmp_first_d k ω ρ D h p ζ) (lim : M.IsLimitOrdinal ζ)
    (zr : M.mem ζ ρ) (zt : M.mem ζ θ) (move : Ra_image_union_d j ζ ζ') :
    ¬ Rp_data_d V ζ' p' h' := by
  have uq := act.quot
  have hw := uq.source.omega
  have fn := act.elementary.inject.1
  haveₛ⟨q,qx,key⟩ := uq.source.amenable.1.pair_l k
    (fn.input_mem_of_pairMember pp) (fn.input_mem_of_pairMember hh)
  haveₛ⟨q',_,qq,tag⟩ := act.pair_image_l Z pp hh key
  rintro ⟨_,T,code,hit⟩
  obtain rfl := I.unique tag code
  haveₛ⟨_,_,ty,tab⟩ := dst.read_l.mp hit
  haveₛ⟨W,src⟩ := rth_positive_exists_l Z hw c X A ρ ζ q
  refine first.2.1 ⟨q,W,key,row.read_l.mpr ⟨zt,qx,up.moving weak zr lim move qq key src tab ?_ ty,src⟩⟩
  intro a az wa
  haveₛ⟨_,Q,pair,line⟩ := first.earlier_l Z hw az wa
  obtain rfl := I.unique key pair
  exact ⟨Q,(row.read_l.mp line).2.2⟩

end YesMetaZFC.SetTheory.LargeCardinal
