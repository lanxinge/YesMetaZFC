import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.WeakLimit
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TopEntries

/-! # 极限处的旧实参与共同后继层的理论
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i x y b δ A V n h H F p u β : M.Domain}
variable {m E B J L Q T U W G ζ ρ τ ν θ p' K ζ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable (dst : Rth_level_d k ω b Y β n E τ) (keep : Eu_preserve_d ω d L F J A θ E)
    (img : Ra_image_union_d j ρ ν) (pp : Rd_entry_d p p' j)
    (lim : M.IsLimitOrdinal ζ) (move : Ra_image_union_d j ζ ζ')
    (src : Rth_positive_d k ω c X A ρ ζ p W) (tab : Rth_positive_d k ω b Y E ν ζ' p' T)
include dst keep img pp lim move src tab

/-- 旧条目的像只用有限多个低序数。即使 j 在 ζ 处不连续，
逐点像上确界也已经容纳这些实参。 -/
theoremₛ Eu_action_d.limit_entry_l (zx : M.mem ζ X) (xy : Rd_entry_d x y j) :
    M.mem x W ↔ M.mem y T := by
  have uq := act.quot
  have hw := uq.source.omega
  have map := act.bounded_l Z
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  have tr := ja_value_trans_l K lx
  haveₛ⟨_,_,_,_,_,hu,ux⟩ := top.layer.initial
  have num := map.omega_l k Z hw (ux _ ((hu _).mp top.layer.wide).1)
  haveₛ⟨δ,_,zz⟩ := map.inject.1.2.2 _ zx
  haveₛ⟨U,full⟩ := rth_positive_exists_l Z hw b Y E ν δ p'
  have od : M.IsOrdinal δ := by
    transferₛ from lim.1 via map.delta using [zz,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  have fin := (act.elementary.s0_l I).fin_map_l k uq.source.model uq.target tr uq.collapse.transitive
  have sub := move.sub_l Z fin od zz
  have law := act.sup_entry_l Z top dst keep img zz pp xy
  rw [tab.restrict_l Z hw sub full]
  constructor
  · intro xw
    haveₛ⟨_,hit,ok⟩ := law.mp ⟨W,src,xw⟩
    haveₛ⟨i,iz,scope⟩ := (src.scope_l Z hw xw).bounded_l Z hw lim
    haveₛ⟨u,_,iu⟩ := map.inject.1.2.2 _ (tr _ zx _ iz)
    have sc : Rth_scope_d ω u y := by
      transferₛ from scope via map.delta using [num,iu,xy,rth_scope_delta_l] reading rth_scope_sat_l
    exact ⟨Rth_positive_d.unique_l hit full ▸ ok,sc.mono_l k fun _ h => (move _).mpr ⟨i,iz,u,iu,h⟩⟩
  intro yes
  haveₛ⟨_,hit,ok⟩ := law.mpr ⟨U,full,yes.1⟩
  exact Rth_positive_d.unique_l hit src ▸ ok

/-- 若末界属于共同后继层，源条目全落在这个层的一个元素中。
弱可顺从性直接给出整表，无须更早截面的存在性。 -/
theoremₛ Eu_action_d.low_limit_l (weak : Ew_weak_d d X Y) (zh : M.mem ζ H)
    (ty : M.mem T Y) : M.mem W X := by
  have uq := act.quot
  have hw := uq.source.omega
  have map := act.bounded_l Z
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨⟨_,_,_,_,_,_,ob,ly⟩,_⟩ := uq.level_l Z
  haveₛ⟨_,_,_,lh',lh,ht,dt,low,cut⟩ := uq.source.levels
  have sub := ja_value_mono_l K cut.above lh cut.level
  haveₛ⟨i,it,V,lv,zv⟩ := (ja_limit_l K lh' lh _).mp zh
  have vh := ja_value_mem_l K it lv lh
  haveₛ⟨_,crit,_⟩ := act.critical
  have small := ja_enumerable_l Z hw lh' lh ht dt low
  haveₛ⟨U,ux,read⟩ := weak.trace_l Z oa lx ob ly map crit small sub vh _ ty
  haveₛ⟨m,succ,_⟩ := hw.1.2 _ top.layer.theory.unfold_l.1
  have line : Rth_table_d k ω c X θ m ζ p W :=
    .inr ⟨n,succ.predecessor_mem,A,ρ,succ,top.layer.theory,src⟩
  have bound := line.bounded_l Z hw (ja_value_closed_l K (lh'.1.mem it) lv).1
    (ja_nat_subset_l Z hw lv zv) (ja_value_trans_l K lv _ zv)
  have same x (xv : M.mem x V) : M.mem x W ↔ M.mem x U := by
    haveₛ⟨_,_,xy⟩ := map.inject.1.2.2 _ (sub _ (ja_value_trans_l K lh _ vh _ xv))
    exact (act.limit_entry_l Z top dst keep img pp lim move src tab (sub _ zh) xy).trans (read _ _ xv xy).symm
  exact (uq.source.amenable.1.with_pred_l k ux).2 V (sub _ vh) W
    ⟨fun x xw => ⟨bound _ xw,(same x (bound _ xw)).mp xw⟩,fun x xv => (same x xv).mpr⟩

end YesMetaZFC.SetTheory.LargeCardinal
