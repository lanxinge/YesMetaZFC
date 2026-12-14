import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageScaleStage
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStagePanel
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseRelation

/-! # 每个真实的可迭代层自身都没有收齐短单射的面板

这里的长图只由同一层的迭代给出，与选壳所得的逆坍塌无关。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ v X U : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

include Z in
theoremₛ Dj_iterable_d.scale_cut_l (it : Dj_iterable_d k κ X U) (ux : M.MemberSubset U X)
    (vk : M.mem v κ) (num : ∀ ξ, M.mem ξ κ → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f ξ v) :
    Dj_scale_cut_d k κ v X := by
  have src := it.stage_l Z
  obtain_dep ⟨δ,Y,V,_,_,kd,lim,p,_⟩ := dj_compare_l Z src.ordinal it it
  obtain_dep ⟨f,leg⟩ := p.leg_l Z
  obtain ⟨s,_,level,fix⟩ := leg.base_l Z ux
  have tr := s.trans
  have fn := fn0_of_function_l k (s.inject_l Z).1
  have mid : Dj_bounded_map_d X Y f := by
    obtain_dep ⟨_,_,lx⟩ := s.level
    exact ⟨ja_value_trans_l K lx,tr,fn,fun dp cp ρ η par => s.delta_l Z dp cp ρ η par⟩
  have od := lim.1
  apply mid.scale_cut_l Z src vk kd s.move (fix v vk) od level _ num
  intro u uy h
  rcases h with sub | sub
  · exact (p.subsets_l Z sub).mpr uy
  obtainₛ Q,sq := ⟪κ ×ₖ κ⟫
  exact p.relation_back_l Z sq (fun t ht => (sq t).mpr (sub t ht)) uy

include Z in
theoremₛ Dj_iterable_d.no_number_part_l {Y}
    (it : Dj_iterable_d k κ X U) (ux : M.MemberSubset U X)
    (vk : M.mem v κ) (sub : M.MemberSubset Y X)
    (num : ∀ ξ, M.mem ξ κ → ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f ξ v) :
    ¬ M.mem Y X := by
  intro hx
  have cut := it.scale_cut_l Z ux vk (fun ξ h => by
    obtain_dep ⟨f,fy,inj⟩ := num ξ h
    exact ⟨f,sub f fy,inj⟩)
  obtain_dep ⟨i,ik,bd⟩ := cut.2 Y hx
  have lim := (it.stage_l Z).limit_l
  obtain_dep ⟨j,_,succ⟩ := KP.ordinal_successor_l k (lim.1.mem ik)
  have jk := oc_succ_in_lim_l k lim ik succ
  obtain_dep ⟨f,fy,inj⟩ := num j jk
  exact bd j jk succ.predecessor_mem f fy inj

end YesMetaZFC.SetTheory.InnerModel
