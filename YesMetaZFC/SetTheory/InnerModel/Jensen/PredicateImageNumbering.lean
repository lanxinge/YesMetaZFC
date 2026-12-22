import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLowGraph

/-! # 共同后继层上方的基数性和下方的编号

旧幂集截面排除上方的降阶单射。沿低层上的有界图取像的并时，
较小序数的编号随像一起上推，再截到两像之间的任意序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ Ra_power_cut_d.cardinal_l (hw : M.IsOmega ω)
    (lb : M.IsLimitOrdinal b) (lv : Ja_value_d A b V) (ht : Ra_height_d b V)
    (db : M.mem d b) (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
    (bx : M.mem b X) : Ra_card_d b X := by
  have inc := ja_value_mono_l K cut.above lv cut.level
  have dx := inc _ ((ht d).mp db).1
  refine ⟨bx,lb.1,?_⟩
  rintro i ib ⟨f,fx,inj⟩
  obtain_dep ⟨g,gv,small⟩ := num i ib
  obtain_dep ⟨p,px,code⟩ := ja_comp_inj_l Z cut.ordinal cut.level bx (inc _ ((ht i).mp ib).1) dx fx
    (inc _ gv) ((co_inj0_iff_l k).mp inj) ((co_inj0_iff_l k).mp small)
  obtain_dep ⟨h,hx,fn,onto,_⟩ := ja_retract_l Z cut.ordinal cut.level dx bx ⟨d,db⟩ px code
  exact cut.no_collapse_l Z hw lb.1 lv lb ht db hx fn onto

theoremₛ Ra_image_union_d.image_l (lv : Ja_value_d A b V) (map : Ra_delta_map_d k V X j)
    (low : Ra_image_union_d j V W) (xy : Rd_entry_d x y j) : M.mem y W := by
  obtain_dep ⟨U,uv,_,xu⟩ := ja_transitive_enclosure_l Z lv (map.inject.1.input_mem_of_pairMember xy)
  obtain_dep ⟨T,_,ut⟩ := map.inject.1.2.2 U uv
  have yt : M.mem y T := by
    transferₛ from xu via map.delta using [xy,ut] reading Formula.satisfies_mem_iff
  exact (low y).mpr ⟨U,uv,T,ut,yt⟩

variable {ζ : M.Domain}

theoremₛ Ra_image_union_d.local_size_l (lv : Ja_value_d A b V) (ht : Ra_height_d b V)
    (small : Ra_local_size_d d b V) (map : Ra_delta_map_d k V X j)
    (dz : Rd_entry_d d ζ j) (sup : Ra_image_union_d j b ρ) (low : Ra_image_union_d j V W)
    (or' : M.IsOrdinal ρ) (lw : Ja_value_d B ρ W) : Ra_local_size_d ζ ρ W := by
  intro y yr
  obtain_dep ⟨i,ib,t,it,yt⟩ := (sup y).mp yr
  obtain_dep ⟨f,fv,num⟩ := small i ib
  obtain_dep ⟨g,_,fg⟩ := map.inject.1.2.2 f fv
  have oi := ((ht i).mp ib).2
  have ot : M.IsOrdinal t := by
    transferₛ from oi via map.delta using [it,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  have inj : Co_inj0_d t ζ g := by
    transferₛ from num via map.delta using [it,dz,fg,co_inj0_delta_l] reading co_inj0_sat_l
  have gw := low.image_l Z lv map fg
  have yw := ja_value_trans_l K lw _ (low.image_l Z lv map it) _ yt
  obtain_dep ⟨h,hw,code⟩ := ja_restrict_injection_l Z or' lw gw yw (low.image_l Z lv map dz)
    ((co_inj0_iff_l k).mp inj) (ot.transitive y yt)
  exact ⟨h,hw,(co_inj0_iff_l k).mpr code⟩

end YesMetaZFC.SetTheory.InnerModel
