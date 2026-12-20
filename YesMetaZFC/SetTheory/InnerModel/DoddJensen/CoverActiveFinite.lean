import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveStation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseProjectedLine

/-! # 首个检测等级由一个低初段和一个参数生成 η

若没有有限前缀越过 η，就在第 ω 站重建可数序型列。早期预留使整列
属于 B，然而在该列的尾滤子上重算宏后继会给出不属于 B 的低表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A S s m d X U θ F T V a W Y P n : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "dj_tail_rule" => (⟨1,dj_tail_rules_m .newest,by simp -implicitDefEqProofs⟩ : Lr_formula)

theoremₛ Dj_mouse_hull_d.generated_l (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
    (no : ¬ Im_measurable_d Z) (read : dj_tail_rule ∈ Φ)
    (g : Dj_mouse_hull_d k ω μ δ κ τ η B j A S s Φ) (move : Dj_moved_d k ω η s m d X U)
    (run : Dj_iterate_d k d X U θ θ T V) (rt : M.IsRegularCardinal I θ) (et : M.mem η θ)
    (club : Oc_club_filter_d θ F) (cut : Ra_cut_d F T V)
    (gap : Dj_active_gap_d η B θ T V a W Y) (t : Ra_measured_m k ω θ V W Y P)
    (deg : Dj_active_degree_d ω η B W P n) :
    ∃ v p, M.mem ω v ∧ M.mem v η ∧ Ra_mgenerates_d W P n v p η := by
  have hw := t.omega
  have top := g.toLr_map_d
  obtain_dep ⟨_,_,_,_,lt,_,_⟩ := g.slice
  have lim := (top.limit_l Z hw g.image).mpr lt
  have we := lim.1.transitive κ g.above ω (g.limit.1.transitive μ g.lower _ wm)
  have low := rt.isCardinal.1.transitive η et
  have sub := (move.station.stage_l Z g.first.1.mouse_l).2
  obtain_dep ⟨_,_,_,src⟩ := g.active_gap_l C hw wm reg move
  obtain_dep ⟨h,_⟩ := deg.marked_l Z run t rt sub lim move.above low we src gap
  obtain ⟨small⟩ := h.reduce_l Z (hw.isLimitOrdinal k) (rt.isCardinal.1.transitive _ (low _ we))
  obtain ⟨big⟩ := h.reduce_l Z rt.isLimitOrdinal (fun _ h => h)
  rcases Dj_reduced_m.finite_l Z small big club cut with ⟨p,gen⟩ | fn
  · exact ⟨h.s,p,h.mark.naturals,h.mark.small,gen⟩
  obtain_dep ⟨b,H,J,N,p,D,col,ph,cat,seq⟩ := small.catalog_l Z src
  have projected : Dj_projected_seq_d k ω s m small.c :=
    ⟨d,X,U,b,H,J,N,move.station,col,p,ph,D,cat.code_l Z hw,seq⟩
  obtain_dep ⟨_,st⟩ := top.value_l g.base
  have cb := g.prepared.projected_sequence_l C hw wm reg top lim g.span.front g.first g.image st
    move.finite projected fn
  exact (small.omitted_l Z top no read top.omega cb).elim

end YesMetaZFC.SetTheory.InnerModel
