import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLevelPreimage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageCofinality

/-! # 因子图在连续指标处的整层限制

若 σ(a)=b 且 σ[a] 在 b 中共尾，限制到 a 层的图在 b 层中成员共尾。
同时保留谓词和所有带低参数的有界公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c R S T ν : M.Domain}
variable {θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_image_union_d.level_l (tn : M.TransitiveSet N) (tw : M.TransitiveSet W)
    (cn : Ra_closed_d D N) (cw : Ra_closed_d B W) (emb : Spred_s1_emb_d I N D W B σ)
    (ab : Rd_entry_d a b σ) (lb : M.IsLimitOrdinal b)
    (lu : Ja_value_d B b U) (uw : M.mem U W) (sup : Ra_image_union_d σ a b) :
    ∃ V j, M.IsLimitOrdinal a ∧ Ja_value_d D a V ∧ Rd_entry_d V U σ ∧
      M.IsRestrictionOf I j σ V ∧ Ra_delta_map_d k V U j ∧ Ra_fin_map_d k V D U B j ∧
      Ra_image_union_d j a b ∧ Ra_image_union_d j V U ∧ Ra_cofinal_d U j := by
  have full := emb.bounded_l k tn tw
  have la : M.IsLimitOrdinal a := by
    transferₛ from lb via full.delta using [ab,k,KP.limit0_delta_l] reading KP.limit0_sat_l
  obtain_dep ⟨V,vn,oa,lv,vu⟩ := emb.level_preimage_l Z tn tw cn cw ab lb.1 lu uw
  obtainₛ j,res := ⟪σ ↾ V⟫ using I
  obtain ⟨map,pass⟩ := emb.section_l Z tn tw vu res
  have span : Ra_image_union_d j a b := fun x => (sup x).trans
    (exists_congr fun i => and_congr_right fun ia => exists_congr fun y =>
      and_congr ((res.2 i y).trans (and_iff_right (ja_value_ordinals_l K oa lv i ia))).symm Iff.rfl)
  obtain_dep ⟨ρ,T,_,high,lt,union⟩ := map.initial_limit_l Z pass oa lv la lv (fun _ h => h)
  obtain rfl := Z.1.eq_of_same_members b ρ fun y => (span y).trans (high y).symm
  obtain rfl := ja_value_unique_l K lu lt
  refine ⟨V,j,la,lv,vu,res,map,pass,span,union,?_⟩
  intro x xu
  obtain_dep ⟨P,_,Q,pq,xq⟩ := (union x).mp xu
  exact ⟨P,Q,pq,xq⟩

end YesMetaZFC.SetTheory.InnerModel
