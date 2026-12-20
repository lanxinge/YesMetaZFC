import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveParameter

/-! # 参数和代表图沿大层移位的双向搬运

以程序图为固定参数，逐点方程是有界公式。反向先在参数原像上
重新计算截面，再用同一程序的唯一性确认其像就是给定的函数图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_active_lift_m
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω η B j θ T V a W Y P v f u g F x y : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable (h : Dj_active_lift_m k ω η B j θ V W Y P)
  (gap : Dj_active_gap_d η B θ T V a W Y) (m : Dj_base_d k θ T V θ T V g)
  (fix : ∀ i, M.mem i η → Rd_entry_d i i g)
local_alias "Param" => Dj_rep_param_d W P h.n
include h gap m fix

theoremₛ carrier_l : Rd_entry_d W W g :=
  gap.fixed_l Z m h.target.family.limit.1 fix

theoremₛ push_l (ve : M.mem v η) (key : Param v f F x) (xy : Rd_entry_d x y g)
    (fu : Rd_entry_d f u g) : Param v u F y := by
  have ww := h.carrier_l Z gap m fix
  have yw : M.mem y W := by
    transferₛ from key.1 via (m.delta_l Z) using [xy,ww] reading Formula.satisfies_mem_iff
  have un : Fn0_d v W u := by
    transferₛ from key.2.1 via (m.delta_l Z) using [fix v ve,ww,fu,fn0_delta_l] reading fn0_sat_l
  refine ⟨yw,un,?_⟩
  rcases key.2.2 with ⟨zero,eq⟩ | ⟨i,il,step,ip,read⟩
  · subst x
    exact .inl ⟨zero,(m.inject_l Z).1.1.2 _ _ _ xy fu⟩
  have ff := gap.program_l Z m h.target.family.limit.1 fix h.toRa_measured_m ip
  refine .inr ⟨i,il,step,ip,?_⟩
  transferₛ from read via (m.delta_l Z) using [ww,ff,fix v ve,xy,fu,ra_section_graph_delta_l]

theoremₛ shift_l : Dj_shift_base_d k η W h.Ξ T g := by
  have sub : M.MemberSubset W T := fun x xw => gap.inside _ ((ja_step_spec_l K gap.step).2.1 _ xw)
  refine ⟨⟨m.inject_l Z,fun {_ _} => m.delta_l Z⟩,fix,h.carrier_l Z gap m fix,sub,
    fun f fa => gap.inside f (h.sub_l K f fa),?_⟩
  intro v f u ve fa fn fu
  obtain_dep ⟨F,x,key⟩ := h.param_l Z fa fn
  obtain_dep ⟨y,_,xy⟩ := (m.inject_l Z).1.2.2 x (sub x key.1)
  exact h.admit_l Z ve (h.push_l Z gap m fix ve key xy fu)

theoremₛ pull_l (ve : M.mem v η) (key : Param v u F y) (xy : Rd_entry_d x y g) :
    ∃ f, M.mem f h.Ξ ∧ Param v f F x ∧ Rd_entry_d f u g := by
  have ww := h.carrier_l Z gap m fix
  have xw : M.mem x W := by
    transferₛ from key.1 via (m.delta_l Z) using [xy,ww] reading Formula.satisfies_mem_iff
  rcases key.2.2 with ⟨zero,rfl⟩ | ⟨i,_,step,ip,_⟩
  · have fn : Fn0_d v W x := by
      transferₛ from key.2.1 via (m.delta_l Z) using [fix v ve,ww,xy,fn0_delta_l] reading fn0_sat_l
    exact ⟨x,h.target.family.admit ve xw fn,⟨xw,fn,.inl ⟨zero,rfl⟩⟩,xy⟩
  obtain_dep ⟨f,fa,src⟩ := h.section_l Z ve xw step ip
  obtain_dep ⟨z,_,fz⟩ := (m.inject_l Z).1.2.2 f (gap.inside f (h.sub_l K f fa))
  have dst := h.push_l Z gap m fix ve src xy fz
  exact ⟨f,fa,src,h.unique_l Z dst key ▸ fz⟩

end YesMetaZFC.SetTheory.InnerModel.Dj_active_lift_m
