import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCofinality

/-! # 沿共尾图拉回最大基数及其共尾度
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e j d f g P i r A t h u v α μ T U κ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

private set_predicate Ra_short_cof_d / ra_short_cof_m (μ T r) in M :=
  ⟪∃ i ∈ r, ∃ f ∈ T, Fn0_d(i,μ,f) ∧ Ra_unbounded_d(i,μ,f)⟫

private theoremₛ ra_unbounded0_delta_l {l} (i μ f : Term l) :
    (ra_unbounded_m i μ f).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))

private theoremₛ ra_short_cof_delta_l {l} (μ T r : Term l) :
    (ra_short_cof_m μ T r).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (fn0_delta_l ..) (ra_unbounded0_delta_l ..)))

variable (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (ty : M.TransitiveSet Y)
    (map : Ra_delta_map_d k X Y j) (co : Ra_cofinal_d Y j)
include Z oa lx ty map co

/-- 目标的最大基数有一个像基数上界。两个模型中都存在最大基数时，
这个界就是源的最大基数的像。 -/
theoremₛ Ra_largest_d.image_l (hw : M.IsOmega ω)
    (left : Ra_largest_d κ X) (right : Ra_largest_d μ Y) : Rd_entry_d κ μ j := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨c,t,card,ct,bd⟩ := map.card_bound_l Z oa lx co hw ty right.1
  have top := map.card_l Z tr co ct card
  rcases bd with rfl | mt
  · rcases KP.ordinal_trichotomy_l k left.1.2.1 card.2.1 with eq | kc | ck
    · exact eq.symm ▸ ct
    · exact (card.2.2 _ kc (left.2 _ card.1)).elim
    haveₛ⟨u,_,ku⟩ := map.inject.1.2.2 _ left.1.1
    have tu : M.mem μ u := by
      transferₛ from ck via map.delta using [ct,ku] reading Formula.satisfies_mem_iff
    have high := map.card_l Z tr co ku left.1
    exact (high.2.2 _ tu (right.2 _ high.1)).elim
  exact (top.2.2 _ mt (right.2 _ top.1)).elim

omit oa lx ty in
/-- 奇异序数的内部共尾度自动在共尾图的值域内。
用一个像集合罩住目标中的共尾图，同一个界也能检验源中所取长度的最小性。 -/
theoremₛ Ra_cf_d.preimage_l (tr : M.TransitiveSet X)
    (km : Rd_entry_d κ μ j) (low : M.mem d μ) (cf : Ra_cf_d d μ Y) :
    ∃ r, M.mem r κ ∧ Ra_cf_d r κ X ∧ Rd_entry_d r d j := by
  haveₛ⟨_,_,od,lm,⟨f,fy,ff,high⟩,min⟩ := cf
  haveₛ⟨T,U,tu,fu⟩ := co f fy
  have tx := map.inject.1.input_mem_of_pairMember tu
  have kx := map.inject.1.input_mem_of_pairMember km
  have lk : M.IsLimitOrdinal κ := by
    transferₛ from lm via map.delta using [km,k,KP.limit0_delta_l] reading KP.limit0_sat_l
  have target : Ra_short_cof_d μ U μ := ⟨d,low,f,fu,ff,high⟩
  have start : Ra_short_cof_d κ T κ := by
    transferₛ from target via map.delta using [km,tu,ra_short_cof_delta_l] reading ra_short_cof_sat_l
  obtainₛ P,read := ⟪r ∈ κ | ∃ g ∈ X, Fn0_d(r,κ,g) ∧ Ra_unbounded_d(r,κ,g)⟫
  haveₛ⟨i,ik,g,gt,fg,hg⟩ := start
  haveₛ⟨r,rp,first⟩ := KP.mem_minimal_exists_d k ⟨i,(read _).mpr ⟨ik,g,tr _ tx _ gt,fg,hg⟩⟩
  haveₛ⟨rk,h,hx,fh,hh⟩ := (read _).mp rp
  have rx := tr _ kx _ rk
  have least i (ir : M.mem i r) g (gx : M.mem g X) (fi : Fn0_d i κ g) (hi : Ra_unbounded_d i κ g) :=
    first i ((read _).mpr ⟨lk.1.transitive _ rk _ ir,g,gx,fi,hi⟩) ir
  refine ⟨r,rk,⟨rx,kx,lk.1.mem rk,lk,⟨h,hx,fh,hh⟩,least⟩,?_⟩
  haveₛ⟨e,_,re⟩ := map.inject.1.2.2 r rx
  have oe : M.IsOrdinal e := by
    transferₛ from (lk.1.mem rk) via map.delta using [re,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  rcases KP.ordinal_trichotomy_l k oe od with eq | ed | de
  · exact eq ▸ re
  · haveₛ⟨u,uy,hu⟩ := map.inject.1.2.2 _ hx
    refine (min _ ed _ uy ?_ ?_).elim
    · transferₛ from fh via map.delta using [re,km,hu,fn0_delta_l] reading fn0_sat_l
    · transferₛ from hh via map.delta using [re,km,hu,ra_unbounded0_delta_l] reading ra_unbounded_sat_l
  have shorter : Ra_short_cof_d μ U e := ⟨d,de,f,fu,ff,high⟩
  have early : Ra_short_cof_d κ T r := by
    transferₛ from shorter via map.delta using [km,tu,re,ra_short_cof_delta_l] reading ra_short_cof_sat_l
  haveₛ⟨i,ir,v,vt,fv,hv⟩ := early
  exact (least _ ir _ (tr _ tx _ vt) fv hv).elim

end YesMetaZFC.SetTheory.InnerModel
