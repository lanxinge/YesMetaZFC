import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseFrame
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseHull
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseRestriction
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerRank

/-! # 从短鼠的低表到高迭代的共尾提升

临界点已不低于 η 后，低表在任意迭代中保持不变。若它们都在 B 中，
便可在迭代终点使用全部层内函数，得到低序数上与 j 一致的小集共尾图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A S s n d X U i b Y V : M.Domain}
  {Φ : List Lr_formula}

set_predicate Dj_readable_d / dj_readable_m (η X B) in M :=
  ⟪∀ u ∈ η, ∀ x ∈ X, Ra_bounded_d(u,x) → x ∈ B⟫

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_iterate_d.readable_iff_l (lim : M.IsLimitOrdinal d) (ed : M.MemberSubset η d)
    (run : Dj_iterate_d k d X U i b Y V) : Dj_readable_d η X B ↔ Dj_readable_d η Y B := by
  obtain_dep ⟨T,rank⟩ := ZF.v_exists_l I Z lim.1
  have small {u x} (ue : M.mem u η) (low : Ra_bounded_d u x) : M.mem x T := by
    obtainₛ Q,sq := ⟪u ×ₖ u⟫
    have ut := ZF.v_ordinal_mem_l I Z rank (ed u ue)
    exact ((ra_bounded_iff_l sq).mp low).elim (v_subset_mem_l I rank ut)
      (v_subset_mem_l I rank (ZF.v_product_mem_l I Z rank lim ut ut sq))
  have eq {u x} (ue : M.mem u η) (low : Ra_bounded_d u x) :=
    run.low_rank_l Z (.inr rfl) rank x (small ue low)
  exact ⟨fun h u ue x xy low => h u ue x ((eq ue low).mpr xy) low,
    fun h u ue x xx low => h u ue x ((eq ue low).mp xx) low⟩

theoremₛ Dj_mouse_hull_d.family_l {a} (hw : M.IsOmega ω)
    (g : Dj_mouse_hull_d k ω μ δ κ τ η B j A S s Φ) (ey : M.MemberSubset η Y)
    (oa : M.IsOrdinal a) (lev : Ja_value_d V a Y) (known : Dj_readable_d η Y B) :
    ∃ N, Dj_family_d k V η B a Y N j Y := by
  have top := g.toLr_map_d
  obtain_dep ⟨_,_,_,N,_,_,_,_,map,_⟩ := top.graph
  obtain_dep ⟨_,_,_,_,lim,_⟩ := g.slice
  have le := (top.limit_l Z hw g.image).mpr lim
  obtain_dep ⟨_,_,_,ll,_,_,height,_⟩ := g.constructible
  have eb := top.trans η (top.src_l g.image)
  have cl := rt_rd_closed_l top.trans top.ne_l (KPi.models_iff_l.mp top.native).1 k
  refine ⟨N,⟨map.1,fun {_ φ} d c => top.delta_l Z hw φ c d⟩,oa,lev,le,
    fun _ ve => ja_inner_limit_l Z le ll height ve,eb,cl,ey,fun _ _ _ h _ => h,?_⟩
  intro v ve lv
  obtain_dep ⟨w,_,vw⟩ := map.1.1.2.2 v (eb v ve)
  have frame := lr_frame_l Z top hw map.1 lv.1 vw
  exact ⟨w,dj_self_window_l Z hw ⟨ey v ve,V,a,oa,lev⟩ lv frame fun x => known v ve x⟩

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
  (g : Dj_mouse_hull_d k ω μ δ κ τ η B j A S s Φ)
  (move : Dj_moved_d k ω η s n d X U)
  (run : Dj_iterate_d k d X U i b Y V)
include hw wm reg g move run

/-- 代表和代表的值都可以限制到较小的族，只要其图仍在真实迭代层中。 -/
theoremₛ Dj_mouse_hull_d.raw_wf_l {R a T N Ξ D E} (m : Dj_family_d k R η B a T N j Ξ)
    (ty : M.MemberSubset T Y) (sub : M.MemberSubset Ξ Y) (raw : Dj_gap_raw_d η T Ξ j D E) :
    Wf_rel_d D E := by
  have h := g.toLr_map_d
  obtain_dep ⟨_,_,_,_,lim,_⟩ := g.slice
  obtain_dep ⟨P,sp⟩ := h.value_l g.base
  obtain_dep ⟨ν,nv⟩ := h.value_l (h.trans ω h.omega n move.finite)
  obtain_dep ⟨L,dom⟩ := dj_table_domain_exists_l Z η B Y
  obtainₛ r,cut := ⟪j ↾ L⟫ using I
  obtain_dep ⟨H,F,big⟩ := dj_gap_raw_l Z η Y Y r
  have wf := g.prepared.mouse_wf_l C hw wm reg h ((h.limit_l Z hw g.image).mpr lim)
    g.span.front g.first g.image sp nv move.station move.above run dom cut big
  exact m.restrict_wf_l Z run.stage_l.level ty sub dom cut raw big wf

theoremₛ Dj_mouse_hull_d.ordinary_l (low : M.MemberSubset η b) (known : Dj_readable_d η X B) :
    ∃ T f, M.TransitiveSet T ∧ Ra_delta_map_d k Y T f ∧ Ra_cofinal_d T f ∧
      Dj_small_cofinal_d k η T f ∧ ∀ ⦃x y⦄, M.mem x η → Rd_entry_d x y j → Rd_entry_d x y f := by
  have st := run.stage_l
  obtain_dep ⟨a,oa,ly⟩ := st.level
  have it := (move.station.stage_l Z g.first.1.mouse_l).1
  have ey : M.MemberSubset η Y := fun x xe =>
    ja_value_trans_l (ZF.models_kpi_l Z) ly b st.index x (low x xe)
  obtain_dep ⟨N,m⟩ := g.family_l Z hw ey oa ly
    ((run.readable_iff_l Z (it.stage_l Z).limit_l move.above).mp known)
  obtain_dep ⟨D,E,raw⟩ := dj_gap_raw_l Z η Y Y j
  have wf := g.raw_wf_l C hw wm reg move run m (fun _ h => h) (fun _ h => h) raw
  obtain ⟨t⟩ := m.collapse_l Z raw wf
  obtain ⟨co,small⟩ := t.main.cofinal_image_l Z t.iso m t.quotient t.read
  exact ⟨t.U,t.g,t.iso.transitive,t.map,co,small,t.extend⟩

end YesMetaZFC.SetTheory.InnerModel
