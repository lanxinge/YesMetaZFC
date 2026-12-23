import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Solidity
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerInduction

/-! # 严格低级标准参数和缺表的保持
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i x y b n z h H D F p v β m : M.Domain}
variable {E B J L Q T U W G ρ σ τ θ h' p' K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act
variable (ht : Ra_height_d β Y)
    (lev : Rth_level_d k ω c X θ n C ρ) (nm : M.MemberSubset n m)
    (dst : Rth_level_d k ω b Y β n E τ)
include ht lev nm dst

/-- 严格低级的任意指定参数在本行投射处缺表，当且仅当它的像缺表。
比较用最早不同的截面，无需低阶参数的生成性。 -/
theoremₛ Eu_action_d.parameter_iff_l (rt : M.mem ρ θ)
    (pp : Rd_entry_d p p' j) (hh : Rd_entry_d h h' j) :
    Rp_data_d C ρ p h ↔ Rp_data_d E τ p' h' := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨⟨_,_,⟨_,oa,lx⟩,_,_,_,ob,ly⟩,_⟩ := uq.level_l Z
  have map := act.bounded_l Z
  have fn := map.inject.1
  have hx := fn.input_mem_of_pairMember hh
  have ot := (uq.source.ready.1.nonempty_limit_l Z oa lx hx).1
  have oh := (ht.nonempty_limit_l Z ob ly (fn.output_mem_of_pairMember hh)).1
  have rx := ((uq.source.ready.1 _).mp rt).1
  have keep := act.preserve_l Z ht lev nm dst
  have img := act.projection_image_l Z ht lev nm dst keep
  have rτ : Rd_entry_d ρ τ j := by
    rcases img.value with v | ⟨height,_⟩
    · exact v
    exact (KP.mem_irrefl_d k ρ ((height ρ).mpr ⟨rx,ot.mem rt⟩)).elim
  haveₛ⟨x,xx,ph⟩ := uq.source.amenable.1.pair_l k (fn.input_mem_of_pairMember pp) hx
  haveₛ⟨y,_,xy⟩ := fn.2.2 x xx
  have key : KPair_d M y p' h' := by
    transferₛ from ph via map.delta using [xy,pp,hh,kpair0_delta_l] reading kpair0_sat_l
  constructor
  · rintro ⟨z,T,tag,hit⟩
    obtain rfl := I.unique ph tag
    haveₛ⟨W,_,tw⟩ := fn.2.2 _ ((lev.entry_l Z hw ot).mp hit).2.2.1
    exact ⟨y,W,key,act.table_image_l Z keep rt rτ xy tw hit⟩
  rintro ⟨z,W,tag,hit⟩
  obtain rfl := I.unique key tag
  haveₛ⟨_,_,wy,tab⟩ := (dst.entry_l Z hw oh).mp hit
  haveₛ⟨T,hi⟩ := lev.table_l Z hw ρ x
  haveₛ⟨lim,wr⟩ := act.lower_limit_l Z lev nm
  have wx := ja_value_trans_l K lx _ rx _ wr
  have inside : M.mem T X := Classical.byContradiction fun miss =>
    act.missing_l Z oh lev nm dst (keep.restrict_l (lev.unfold_l.2.1.sub_l ot)) img
      lim wx rx xy hi miss tab wy
  exact ⟨x,T,ph,(lev.entry_l Z hw ot).mpr ⟨rt,xx,inside,hi⟩⟩

/-- 严格低于作用次数的标准参数及其全部高位见证同时取像。 -/
theoremₛ Eu_action_d.lower_standard_l (std : Rp_std_d k ω θ C ρ p h)
    (solid : Rp_solid_d C p h) (pp : Rd_entry_d p p' j) (hh : Rd_entry_d h h' j) :
    Rp_std_d k ω β E τ p' h' ∧ Rp_solid_d E p' h' := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨⟨_,_,⟨_,oa,lx⟩,_,_,_,ob,ly⟩,_⟩ := uq.level_l Z
  have keep := act.preserve_l Z ht lev nm dst
  have img := act.projection_image_l Z ht lev nm dst keep
  have part := act.solid_l Z uq.source.ready.1 lev keep std.1.1 solid pp hh
  have fn := act.elementary.inject.1
  haveₛ⟨lim,wr⟩ := act.lower_limit_l Z lev nm
  have low := lev.unfold_l.2.1.sub_l (uq.source.ready.1.nonempty_limit_l Z oa lx
    (fn.input_mem_of_pairMember pp)).1
  have wx := ((uq.source.ready.1 _).mp (low _ wr)).1
  have ww := (act.bounded_l Z).omega_l k Z hw wx
  refine ⟨?_,part⟩
  rcases img.value with rt | ⟨src,tgt⟩
  · have mem : M.mem ρ θ := (uq.source.ready.1 _).mpr ⟨fn.input_mem_of_pairMember rt,lim.1⟩
    have absent := std.2.1.resolve_left fun h => KP.mem_irrefl_d k θ (h.1 ▸ mem)
    have hp := act.param_l Z uq.source.ready.1 ht std.1 pp (.inl rt)
    have tb := (ht _).mpr ⟨fn.output_mem_of_pairMember rt,img.ordinal⟩
    exact part.standard_l Z hw ob ly ht uq.target (fn.output_mem_of_pairMember ww) dst hp tb
      fun hit => absent.2 ((act.parameter_iff_l Z ht lev nm dst mem pp hh).mpr hit)
  have eq := Z.1.eq_of_same_members ρ θ fun i => (src i).trans (uq.source.ready.1 i).symm
  have eq' := Z.1.eq_of_same_members τ β fun i => (tgt i).trans (ht i).symm
  have empty : Num_d 0 p := (std.2.1.resolve_right fun h => KP.mem_irrefl_d k θ (eq ▸ h.1)).2
  have small : Num_d 0 p' := by
    transferₛ from empty via (act.bounded_l Z).delta using [pp,num0_delta_l,num0_closed_l 0 (.bound 0 : Term 1) rfl] reading num0_sat_l
  exact eq'.symm ▸ rp_full_height_l Z hw small

end YesMetaZFC.SetTheory.LargeCardinal
