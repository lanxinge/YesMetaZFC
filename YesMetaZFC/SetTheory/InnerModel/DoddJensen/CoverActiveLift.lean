import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveTarget

/-! # 在任意真实迭代上提升最早活动缺口

在该次迭代的终点重新选前驱和等级。低秩一致性保证缺口仍在，
全部限制图都属于终点。故两类代表共用先前在普通鼠上得到的良基性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A S s n d X U i b T V a W Y P : M.Domain}
  {Φ : List Lr_formula}

/-- 同时保留源层程序、实际商和目标谓词。正等级时还保留任意代表上的真值读法。 -/
structure Dj_active_lift_m (k : M.Models KP) (ω η B j b V W Y P : M.Domain)
    extends Ra_measured_m k ω b V W Y P where
  n : M.Domain
  N : M.Domain
  Ξ : M.Domain
  target : Dj_collapse_m k toRa_measured_m.V η B toRa_measured_m.a W N j Ξ
  predicate : M.Domain
  degree : Dj_active_degree_d ω η B W P n
  lift : Dj_layer_lift_d target predicate
  reps : (Num_d 0 n ∧ Ξ = W) ∨ ∃ m, M.SuccessorOf n m ∧ Ra_measured_stock_d W Y P m Ξ ∧
    ∃ c R, ∃ dst : Spred_d (kp_pair_l k) c target.U predicate R,
      Dj_pred_los_d target toRa_measured_m.model dst

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
  (g : Dj_mouse_hull_d k ω μ δ κ τ η B j A S s Φ) (move : Dj_moved_d k ω η s n d X U)
  (run : Dj_iterate_d k d X U i b T V)
include hw wm reg g move run

namespace Dj_mouse_hull_d

theoremₛ iterate_gap_l :
    M.MemberSubset η b ∧ ∃ a W Y, Dj_active_gap_d η B b T V a W Y := by
  obtain ⟨it,sub⟩ := move.station.stage_l Z g.first.1.mouse_l
  have bad := g.not_readable_l C hw wm reg move
  have same := run.readable_iff_l Z (it.stage_l Z).limit_l move.above (B := B)
  refine ⟨?_,g.first_table_l Z hw run.stage_l (fun ok => bad (same.mpr ok))⟩
  obtain_dep ⟨f,leg⟩ := run.leg_l Z
  obtain ⟨m,_,_,fix⟩ := leg.base_l Z sub
  intro x xe
  have xd := move.above x xe
  transferₛ from xd via (m.delta_l Z) using [fix x xd,m.move] reading Formula.satisfies_mem_iff

/-- 不对手中的迭代长度附加基数性或共尾度要求。 -/
theoremₛ active_lift_l :
    ∃ a W Y P, Dj_active_gap_d η B b T V a W Y ∧ Nonempty (Dj_active_lift_m k ω η B j b V W Y P) := by
  obtain_dep ⟨low,a,W,Y,gap⟩ := g.iterate_gap_l C hw wm reg move run
  have we := g.height.transitive κ g.above ω ((g.height.mem g.above).transitive μ g.lower ω wm)
  obtain_dep ⟨P,l,⟨u⟩,deg⟩ := gap.measured_l Z hw we low run.stage_l
  have ew x xe := gap.tall x (low x xe)
  have wy := (ja_step_spec_l K gap.step).2.1
  have wt x xw := gap.inside x (wy x xw)
  refine ⟨a,W,Y,P,gap,?_⟩
  by_cases pos : ∃ z, M.mem z l
  · obtain_dep ⟨m,_,ml⟩ := hw.exists_predecessor_of_mem_of_nonempty Z deg.1 pos
    obtain_dep ⟨h,_,_⟩ := deg.stock_l Z u ew ml
    obtain_dep ⟨N,family⟩ := h.family_l Z g
    obtain_dep ⟨D,E,raw⟩ := dj_gap_raw_l Z η W h.Ξ j
    have wf := g.raw_wf_l C hw wm reg move run family wt
      (fun x hx => gap.inside x (h.stock.sub_l x hx)) raw
    obtain ⟨t⟩ := family.collapse_l Z raw wf
    obtain_dep ⟨Q,c,R,lift,dst,los⟩ := h.target_l Z t
    exact ⟨h.toRa_measured_m,h.n,N,h.Ξ,t,Q,h.degree,lift,.inr ⟨h.m,h.succ,h.stock,c,R,dst,los⟩⟩
  · obtain_dep ⟨N,family⟩ := g.family_l Z hw ew u.old u.layer gap.old
    obtain_dep ⟨D,E,raw⟩ := dj_gap_raw_l Z η W W j
    have wf := g.raw_wf_l C hw wm reg move run family wt wt raw
    obtain ⟨t⟩ := family.collapse_l Z raw wf
    obtain_dep ⟨Q,lift,_⟩ := t.ordinary_layer_l Z hw u.model.2.1
    exact ⟨u,l,N,W,t,Q,deg,lift,.inl ⟨fun x xl => pos ⟨x,xl⟩,rfl⟩⟩

end Dj_mouse_hull_d
end YesMetaZFC.SetTheory.InnerModel
