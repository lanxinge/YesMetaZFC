import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLevelPreimage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorHeight

/-! # 壳图下的后继层与幂集截断

低层只需知道输入界与高度有原像。若还有越过低层的幂集一致段，
对其指标再作一次反射，就得到同样严格越过低层的原像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c R S T ν : M.Domain}
variable {θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' Y R' E' L Q γ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (tn : M.TransitiveSet N) (tw : M.TransitiveSet W)
    (cn : Ra_closed_d D N) (cw : Ra_closed_d B W)
    (emb : Spred_s1_emb_d I N D W B σ) (dz : Rd_entry_d d ζ σ) (bt : Rd_entry_d b θ σ)
include tn tw cn cw emb dz bt

theoremₛ Spred_s1_emb_d.local_preimage_l (lz : M.IsLimitOrdinal ζ)
    (ot : M.IsOrdinal θ) (zt : M.mem ζ θ) (lu : Ja_value_d B θ U) (uw : M.mem U W)
    (ht : Ra_height_d θ U) (num : Ra_local_size_d ζ θ U) :
    ∃ V, M.mem V N ∧ Rd_entry_d V U σ ∧ M.IsLimitOrdinal d ∧ M.mem d b ∧
      M.IsLimitOrdinal b ∧ Ja_value_d D b V ∧ Ra_height_d b V ∧ Ra_local_size_d d b V := by
  have map := emb.bounded_l k tn tw
  obtain_dep ⟨V,vn,ob,lv,vu⟩ := emb.level_preimage_l Z tn tw cn cw bt ot lu uw
  have ld : M.IsLimitOrdinal d := by
    transferₛ from lz via map.delta using [dz,k,KP.limit0_delta_l] reading KP.limit0_sat_l
  have db : M.mem d b := by
    transferₛ from zt via map.delta using [dz,bt] reading Formula.satisfies_mem_iff
  have hh : Ra_height_part_d b V := by
    transferₛ from (ra_height_part_iff_l.mpr ht) via map.delta using [bt,vu,k,ra_height_part_delta_l]
      reading ra_height_part_sat_l
  have sz : Ra_local_size_d d b V := by
    transferₛ from num via map.delta using [dz,bt,vu,ra_local_size_delta_l] reading ra_local_size_sat_l
  have hb := ra_height_part_iff_l.mp hh
  exact ⟨V,vn,vu,ld,db,hb.nonempty_limit_l Z ob lv ((hb d).mp db).1,lv,hb,sz⟩

theoremₛ Spred_s1_emb_d.power_preimage_l (vu : Rd_entry_d V U σ) (ba : Rd_entry_d β α σ)
    (ta : M.mem θ α) (cut : Ra_power_cut_d B θ U ζ α Y) (yw : M.mem Y W) :
    ∃ X, M.mem b β ∧ Rd_entry_d X Y σ ∧ Ra_power_cut_d D b V d β X := by
  have map := emb.bounded_l k tn tw
  obtain_dep ⟨X,_,ob,lx,xy⟩ := emb.level_preimage_l Z tn tw cn cw ba cut.ordinal cut.level yw
  have lt : M.mem b β := by
    transferₛ from ta via map.delta using [bt,ba] reading Formula.satisfies_mem_iff
  have high : Ra_subset_cut_d Y ζ U := cut.old
  have low : Ra_subset_cut_d X d V := by
    transferₛ from high via map.delta using [xy,dz,vu,ra_subset_cut_delta_l] reading ra_subset_cut_sat_l
  exact ⟨X,lt,xy,ob,ob.transitive b lt,lx,low⟩

end YesMetaZFC.SetTheory.InnerModel
