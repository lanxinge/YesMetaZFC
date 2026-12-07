import YesMetaZFC.SetTheory.Stationary.CountableRankCollapse
import YesMetaZFC.SetTheory.Stationary.FullGenericSeparation
import YesMetaZFC.SetTheory.Stationary.CountableTowerSeed

/-! # 同一上塔中的低塔极限种子 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η

theorem cr_seed_l (s : Cr_stage_m Z ω η) {X : M.Domain} (hx : M.mem X s.set) :
    ∃ (p : (N).Domain) (r : Ft_rep_m I G), Ft_seed_d I X r ∧
      ft_class_l Z h.order h.generic r = (k) p := by
  obtain_dep ⟨_,_,_,_,regular,_,_,_⟩ := h.woodin _ _ s.edge
  let g := h.low_generic_l hZFC s
  obtain_dep ⟨b,Y,gb,uy,xy⟩ := ct_generic_support_l hZFC h.omega regular.isLimitOrdinal s.rank s.carrier s.order g hx
  obtain_dep ⟨r,_,_,seed⟩ := ft_seed_rep_l I Z (G := fun b => M.mem b s.conditions ∧ G b) gb uy xy
  exact ⟨cr_stage_map_l hZFC h s (ft_class_l Z s.order g r),ct_factor_rep_l Z r,seed,
    (cr_stage_high_l hZFC h s (ft_class_l Z s.order g r)).symm⟩

end YesMetaZFC.SetTheory.Stationary
