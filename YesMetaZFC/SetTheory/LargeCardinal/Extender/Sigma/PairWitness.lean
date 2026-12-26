import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PairParameters
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ParameterAgreement

/-! # 从小理论传送高一行的坚实性和末界以下的表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i y a b A V t h H D F q p β : M.Domain}
variable {m E B J L Q T U W G ζ ρ σ τ θ h' p' q' K ζ' : M.Domain}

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

/-- 由准确的小理论取得高一行见证。取像的是参数与坐标，
整表在新实参上的真值由初段截取得出。 -/
theoremₛ Eu_action_d.next_data_l (ir : M.mem i ρ) (wi : M.MemberSubset ω i)
    (iy : Rd_entry_d i y j) (hit : Rp_data_d D i p h) : Rp_data_d V y p' h' := by
  have uq := act.quot
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  haveₛ⟨q,T,key,line⟩ := hit
  haveₛ⟨it,_,tx,tab⟩ := (row.read_l).mp line
  haveₛ⟨q',qy,qq,tag⟩ := act.pair_image_l Z pp hh key
  have m := act.elementary.s0_l I
  have oy := (m.ordinal_l k uq.source.model uq.target (ja_value_trans_l K lx)
    uq.collapse.transitive iy).mp ((ht _).mp it).2
  have yt := (hy _).mpr ⟨m.inject.1.output_mem_of_pairMember iy,oy⟩
  haveₛ⟨W,full⟩ := rth_positive_exists_l Z uq.source.omega b Y E τ y q'
  have wy := (up.small ir wi iy qq key tab full tx).1
  exact ⟨q',W,tag,dst.read_l.mpr ⟨yt,qy,wy,full⟩⟩

theoremₛ Eu_action_d.next_solid_l (ok : Rmp_valid_d k ω ρ p ζ)
    (solid : Rp_solid_d D p h) : Rp_solid_d V p' h' := by
  have uq := act.quot
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  refine (act.elementary.s0_l I).solid_of_data_l Z uq.source.omega uq.source.model uq.target
    (ja_value_trans_l K lx) uq.collapse.transitive uq.source.amenable.1 ok.1.1.1 solid pp ?_
  intro i y W U ip iy wu hit
  exact act.next_data_l Z ht hy row dst up hh wu (ok.1.1.2.1 _ ip)
    (fun _ t => ok.1.1.2.2 i ip _ (ok.2 _ t)) iy hit

/-- 目标中低于移动末界的任意新序数，都由某个旧界的像严格盖住。
先传送后者的表，再降到所需的界。 -/
theoremₛ Eu_action_d.next_earlier_l (lev : Rth_level_d k ω b Y β m V σ)
    (first : Rmp_first_d k ω ρ D h p ζ) (move : Ra_image_union_d j ζ ζ')
    (tz : M.mem t ζ') (wt : M.MemberSubset ω t) : Rp_data_d V t p' h' := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  haveₛ⟨⟨_,_,_,_,_,_,ob,ly⟩,_⟩ := uq.level_l Z
  haveₛ⟨i,iz,y,iy,ty⟩ := (move _).mp tz
  have oi := first.1.1.2.1.mem iz
  have map := act.bounded_l Z
  have oy : M.IsOrdinal y := by
    transferₛ from oi via map.delta using [iy,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  have wi : M.MemberSubset ω i := by
    intro a aw
    have ax := uq.source.amenable.1.naturals_l Z hw (map.inject.1.input_mem_of_pairMember hh) _ aw
    have aa := map.natural_l Z hw (ja_value_trans_l K lx) aw ax
    have ay := oy.transitive _ ty _ (wt a aw)
    transferₛ from ay via map.delta using [aa,iy] reading Formula.satisfies_mem_iff
  have data := act.next_data_l Z ht hy row dst up hh pp (first.1.1.2.2.2 _ iz) wi iy
    (first.earlier_l Z hw iz wi)
  have wt' := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) (oy.mem ty) wt oy.transitive ty
  have wy := uq.collapse.transitive _ (map.inject.1.output_mem_of_pairMember iy) _ wt'
  exact data.restrict_l Z hw ob ly hy wy lev (oy.mem ty) (oy.transitive _ ty)

end YesMetaZFC.SetTheory.LargeCardinal
