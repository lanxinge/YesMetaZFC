import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveClub

/-! # 在共同正则终点取得活动提升

源层在一只实际鼠的迭代中选出。商谓词由同一个外部 club 滤子读取；
端点若存在就是提升的不动点，两边都不到端点时则序数高度相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A S s n d X U θ F T V W Y P : M.Domain}
  {Φ : List Lr_formula}

structure Dj_regular_lift_d {k : M.Models KP} (F : M.Domain)
    (h : Dj_active_lift_m k ω η B j θ V W Y P) : Prop where
  regular : M.IsRegularCardinal (kp_pair_l k) θ
  uncountable : M.mem ω θ
  low : M.mem η θ
  club : Oc_club_filter_d θ F
  fixed : ∃ E, Oc_club_d θ E ∧ ∀ i, M.mem i E → Rd_entry_d i i h.target.g
  trace : Ra_cut_d F h.target.U h.predicate
  shape : Rd_entry_d θ θ h.target.g ∨ (Ra_height_d θ W ∧ Ra_height_d θ h.target.U)

theoremₛ Dj_active_lift_m.sub_l (K : M.Models KPi) {l : M.Models KP}
    (h : Dj_active_lift_m l ω η B j θ V W Y P) : M.MemberSubset h.Ξ Y := by
  rcases h.reps with ⟨_,eq⟩ | ⟨_,_,stock,_⟩
  · exact eq.symm ▸ (ja_step_spec_l K h.step).2.1
  · exact stock.sub_l

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
  (g : Dj_mouse_hull_d k ω μ δ κ τ η B j A S s Φ) (move : Dj_moved_d k ω η s n d X U)
include hw wm reg g move

theoremₛ Dj_mouse_hull_d.regular_lift_l :
    ∃ θ F T V a W Y P, M.mem τ θ ∧ Dj_iterate_d k d X U θ θ T V ∧
      Dj_iterable_d k θ T V ∧ Ra_cut_d F T V ∧ Dj_active_gap_d η B θ T V a W Y ∧
      ∃ h : Dj_active_lift_m k ω η B j θ V W Y P, Dj_regular_lift_d F h := by
  obtain_dep ⟨_,_,_,_,lt,_,_⟩ := g.slice
  obtain_dep ⟨θ,H,F,tt,wt,rt,hered,club,xh⟩ := dj_club_above_l C hw lt.1 X
  obtain_dep ⟨ν,nt,small⟩ := ZF.hmem_size_l I Z ((hered X).mp xh)
  obtain ⟨it,_⟩ := move.station.stage_l Z g.first.1.mouse_l
  obtain_dep ⟨T,V,run,it',cut,_⟩ := it.regular_iterate_l C hw rt wt nt small club
  obtain_dep ⟨a,W,Y,P,gap,⟨h⟩⟩ := g.active_lift_l C hw wm reg move run
  have m := g.toLr_map_d
  obtain_dep ⟨_,_,_,N,_,_,_,_,inj,_⟩ := g.graph
  have delta : Ra_delta_map_d k B N j := ⟨inj.1,fun {_ φ} a b => m.delta_l Z hw φ b a⟩
  have et := ordinal_down_l k g.height rt.isCardinal.1 (delta.ordinal_le_l Z g.trans g.image g.height) tt
  have coords ⦃v e⦄ (ve : M.mem v η) (edge : Rd_entry_d v e j) :=
    lt.1.transitive e ((m.mem_l Z hw edge g.image).mp ve)
  have sub : M.MemberSubset h.Ξ T := fun f fa => gap.inside _ (h.sub_l K f fa)
  have inc : M.MemberSubset W T := fun x xw => gap.inside _ ((ja_step_spec_l K gap.step).2.1 x xw)
  obtain_dep ⟨E,ce,fix⟩ := h.target.fixed_club_l C hw wt rt run nt small sub h.tall et tt coords
  obtain ⟨trace,shape⟩ := h.lift.club_l C hw wt rt club run.stage_l cut h.cut inc
    (rt.isCardinal.1.transitive η et) ce fix h.tall sub
  exact ⟨θ,F,T,V,a,W,Y,P,tt,run,it',cut,gap,h,rt,wt,et,club,⟨E,ce,fix⟩,trace,shape⟩

end YesMetaZFC.SetTheory.InnerModel
