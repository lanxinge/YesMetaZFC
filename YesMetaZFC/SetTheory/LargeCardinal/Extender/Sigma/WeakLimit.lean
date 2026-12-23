import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.WeakTheory

/-! # 读回移动极限理论的全部比较
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P b r A V n H F β E B J L Q T : M.Domain}
variable {U G ζ V' ρ τ θ R' p' K ζ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable (dst : Rth_level_d k ω b Y β n E τ) (weak : Ew_weak_d d X Y)
    (zr : M.mem ζ ρ) (img : Ra_image_union_d j ζ ζ')
    (tab : Rth_positive_d k ω b Y E τ ζ' p' T) (ty : M.mem T Y)
include dst weak zr img tab ty

/-- 从目标表的零次代表取实际值域 V，将 V³ 的迹一次读回。
V 不必包含在低层里，也不必替每个小界同时选一张正集。 -/
theoremₛ Eu_action_d.moving_trace_l :
    ∃ V V' R', Rd_entry_d V V' j ∧ M.mem T V' ∧ M.mem R' X ∧ Rmf_trace_d ω ζ V j R' T := by
  have uq := act.quot
  have hw := uq.source.omega
  have map := act.bounded_l Z
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨⟨_,_,_,_,_,_,ob,ly⟩,_⟩ := uq.level_l Z
  haveₛ⟨_,_,_,lim,lh,ht,dt,low,cut⟩ := uq.source.levels
  have sub := ja_value_mono_l K cut.above lh cut.level
  have small := ja_enumerable_l Z hw lim lh ht dt low
  have ch := (ja_value_closed_l K lim.1 lh).1
  haveₛ⟨r,word,rt⟩ := act.moving_name_l Z top dst zr img tab ty
  haveₛ⟨V,V',rows,vv,tv⟩ := act.small_range_l Z word rt
  haveₛ⟨_,sq,two⟩ := rows.prod_l Z oa lx ch sub rows
  haveₛ⟨_,cube,three⟩ := rows.prod_l Z oa lx ch sub two
  haveₛ⟨_,crit,_⟩ := act.critical
  have pull := weak.numbered_l Z oa lx ob ly map crit small sub three
  haveₛ⟨_,_,_,_,_,hu,ux⟩ := top.layer.initial
  have num := map.omega_l k Z hw (ux _ ((hu _).mp top.layer.wide).1)
  haveₛ⟨_,_,zz⟩ := map.inject.1.2.2 _ (ux _ ((hu _).mp zr).1)
  haveₛ⟨Q,qx,trace⟩ := rmf_trace_l Z (ja_value_trans_l K lx) ob ly map num zz vv tv sq cube three.1 pull
  exact ⟨V,V',Q,vv,tv,qx,trace⟩

end YesMetaZFC.SetTheory.LargeCardinal
