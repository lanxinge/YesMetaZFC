import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPoint
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverLongFloor

/-! # 从编号初段的定义恢复 K 中的正则遗传片段和实际扩张图
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ ν δ E F H r s q m p b x y a : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw
variable (left : Dj_numbered_map_d k ω δ F m κ E r)
include left

theoremₛ Dj_numbered_map_d.source_l :
    Dj_region_map_d k ω κ E δ F r ∧ ∃ v t U : D.Domain, v.val = κ ∧ U.val = E ∧
      D.IsInfiniteCardinal J o v ∧ D.IsRegularCardinal J t ∧ D.mem v t ∧ M.mem ω t.val ∧ H_d J t U := by
  obtain_dep ⟨wk,lim,⟨η,region⟩,⟨_,tf,c,R,d,S,src,dst,map⟩,mv,_⟩ := left
  obtain_dep ⟨v,t,U,rfl,rfl,rfl,cv,nt,hh⟩ := (dj_successor_region_l Z hw).mp region
  have inf : D.IsInfiniteCardinal J o v := ⟨cv,ZF.exists_inclusionInjection W J (cv.1.transitive _ wk)⟩
  have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) (dj_core_omega_l Z hw) inf nt
  have wt := (nt.2 o (dj_core_omega_l Z hw |>.isOrdinal l)).mpr inf.2
  have rr : M.IsRestrictionOf I r r U.val := ⟨map.1.1.1.1,
    fun x y => ⟨fun xy => ⟨map.1.1.input_mem_of_pairMember xy,xy⟩,And.right⟩⟩
  have elem : Dj_elementary_d k ω U.val F r := ⟨c,R,d,S,r,src,dst,rr,map⟩
  obtain_dep ⟨a,ar,frame⟩ := elem.region_l C hw reg.isLimitOrdinal wt hh tf
    (map.1.1.input_mem_of_pairMember mv) lim mv
  have eq := Structure.IsSetRelation.eq_of_pairMember_iff Z.1 (𝕀 := I) ar.1 rr.1
    (fun x y => (ar.2 x y).trans (rr.2 x y).symm)
  exact ⟨eq ▸ frame,v,t,U,rfl,rfl,inf,reg,
    (nt.2 v cv.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h)),wt,hh⟩

end YesMetaZFC.SetTheory.InnerModel
