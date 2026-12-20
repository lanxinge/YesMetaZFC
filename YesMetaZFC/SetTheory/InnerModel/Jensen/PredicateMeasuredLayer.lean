import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteOperations
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestGraphs
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # 活动初段上的有限运算系统

局部语言只见 V = U ∩ W。测度量词则按大层中的实际纤维查询 U。
两种查询在这里分开，因而也能处理 d 等于 W 的序数高度的端点情形。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω d U a W Y P n m F G : M.Domain}

structure Ra_measured_m (k : M.Models KP) (ω d U W Y P : M.Domain) where
  a : M.Domain
  b : M.Domain
  V : M.Domain
  γ : M.Domain
  L : M.Domain
  c : M.Domain
  R : M.Domain
  z : M.Domain
  G : M.Domain
  H : M.Domain
  omega : M.IsOmega ω
  index : M.mem ω W
  ordinal : M.IsOrdinal d
  tall : M.MemberSubset d W
  meet : ∀ A B, M.mem A U → M.mem B U → ∃ i, M.mem i A ∧ M.mem i B
  old : M.IsOrdinal a
  layer : Ja_value_d V a W
  step : Ja_step_d U W Y
  cut : Ra_cut_d U W V
  next : M.IsOrdinal b
  outer : Ja_value_d U b Y
  endpoint : M.mem d Y
  rank : M.IsOrdinal γ
  order : Ra_order_value_d V γ W L
  model : Spred_d (kp_pair_l k) c W V R
  zero : Num_d 0 z
  base : Ra_grade_d k ω V W L z G H
  ops : Ra_finite_ops_d ω d U W Y L H P

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ ja_endpoint_l {b} (ob : M.IsOrdinal b) (ly : Ja_value_d U b Y)
    (wy : M.mem W Y) (tw : M.TransitiveSet W) (od : M.IsOrdinal d) (dw : M.MemberSubset d W) :
    M.mem d Y := by
  by_cases inside : M.mem d W
  · exact ja_value_trans_l K ly W wy d inside
  obtain_dep ⟨t,ty,ord⟩ := ja_ordinal_part_l Z ob ly wy
  suffices t = d from this ▸ ty
  apply Z.1.eq_of_same_members
  intro i
  refine (ord i).trans ⟨?_,fun id => ⟨dw i id,od.mem id⟩⟩
  rintro ⟨iw,oi⟩
  rcases KP.ordinal_trichotomy_l k oi od with rfl | lt | gt
  · exact (inside iw).elim
  · exact lt
  · exact (inside (tw i iw d gt)).elim

theoremₛ ra_measured_l (hw : M.IsOmega ω) (ww : M.mem ω W)
    (od : M.IsOrdinal d) (dw : M.MemberSubset d W)
    (meet : ∀ A B, M.mem A U → M.mem B U → ∃ i, M.mem i A ∧ M.mem i B)
    (oa : M.IsOrdinal a) (lev : Ja_value_d U a W) (step : Ja_step_d U W Y) :
    ∃ P, Nonempty (Ra_measured_m k ω d U W Y P) := by
  obtain_dep ⟨V,cut⟩ := ra_cut_exists_l k U W
  have lw := ja_value_congr_l K oa lev fun x xw => ((ra_cut_iff_l.mp cut x).trans (and_iff_right xw)).symm
  obtain_dep ⟨b,ob,ab⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨T,ly⟩ := ja_value_exists_l K U b
  obtain rfl := ja_step_unique_l K step (ja_successor_l K oa ab lev ly)
  have dy := ja_endpoint_l Z ob ly (ja_step_spec_l K step).2.2 (ja_value_trans_l K lw) od dw
  obtain_dep ⟨γ,L,oγ,order⟩ := ja_order_rep_l Z oa lw
  obtain_dep ⟨c,R,hs⟩ := spred_exists_l I Z ⟨ω,ww⟩ (fun x xv => (cut.1 x xv).1)
  obtain_dep ⟨z,zero,zw⟩ := hw.1.1
  obtainₛ E,space := ⟪ω ⟶ W⟫ using I
  obtain_dep ⟨G,H,grade,_⟩ := ra_grade_exists_l Z hw oa lw oγ order hs space z zw
  obtain_dep ⟨P,ops⟩ := ra_finite_ops_l Z ω d U W Y L H
  exact ⟨P,⟨a,b,V,γ,L,c,R,z,G,H,hw,ww,od,dw,meet,oa,lw,step,cut,ob,ly,dy,oγ,order,hs,zero,grade,ops⟩⟩

namespace Ra_measured_m
variable (t : Ra_measured_m k ω d U W Y P)
include t

theoremₛ base_l : Ra_base_d W := ja_base_l K t.old t.layer ⟨ω,t.index⟩

theoremₛ inside_l : M.mem W Y := (ja_step_spec_l K t.step).2.2

theoremₛ tables_l : Rd_local_d W Y :=
  ⟨(t.base_l Z).trans,(t.base_l Z).closed,t.inside_l Z,(ja_step_spec_l K t.step).1.1⟩

theoremₛ well_l : M.IsSetCodedWellOrder I t.L W := (ra_order_coherence_l K t.rank t.order).2.1

theoremₛ order_l : M.mem t.L Y := by
  have cl := (ja_step_spec_l K t.step).1
  exact t.order.mem_l K cl.1 (ja_value_trans_l K t.outer) (cl.2 W (t.inside_l Z) t.V t.cut)
    (t.inside_l Z) t.rank

theoremₛ bound_l (nf : Rd_entry_d n F P) : Fn0_d W W F := (t.ops.bound_l nf).2.2

theoremₛ mem_l (nf : Rd_entry_d n F P) : M.mem F Y := (t.ops.bound_l nf).2.1

theoremₛ enclosed_l (nf : Rd_entry_d n F P) : Rd_enclosed_d Y F :=
  (t.tables_l Z).graph_l k (t.mem_l Z nf) (t.bound_l Z nf)

theoremₛ eval_l (nw : M.mem n ω) : Rd_entry_d n t.H P :=
  t.ops.closed_l n nw t.H (t.base.mem_l Z t.omega t.old t.layer t.model t.step t.cut t.rank t.order).2
    (fn0_of_function_l k t.base.functions_l.2) (.inl rfl)

end Ra_measured_m
end YesMetaZFC.SetTheory.InnerModel
