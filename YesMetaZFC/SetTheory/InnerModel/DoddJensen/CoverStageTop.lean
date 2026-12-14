import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageReserve
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClubMeasure
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClub
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRelative

/-! # 共同层可以取成 K 内的最大闭无界滤子层

先在 K 内应用闭无界滤子层的二分。无界情形在 K 内给出一个有可测基数
的内模型，从而也在背景中给出这样的模型。在有界情形，原共同层中每个
遗传小的对象都是低部对象，故仍在最大层中。这里不把 K 正则性向外传递。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U : M.Domain}
section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

/-- 对于 K 中的载体和谓词，确实在同一个 K 中运行任意序数长度的迭代。 -/
theoremₛ dj_core_iterable_iff_l {d x u : D.Domain} :
    Dj_iterable_d l d x u ↔ Dj_iterable_d k d.val x.val u.val := by
  have im := dj_core_inner_l Z ω
  constructor
  · intro it a oa
    let i : D.Domain := ⟨a,dj_core_ordinal_l Z a oa⟩
    obtain_dep ⟨L,Q,G,N,F,h⟩ := it i ((KP.kp_ord_image_l l k e im.inj im.full).mpr oa)
    exact ⟨L.val,Q.val,G.val,N.val,F.val,
      (dj_history0_iff_l k).mpr (((dj_history0_iff_l l).mp h).image_l l k e im.inj im.full)⟩
  · intro it
    exact Dj_iterable_d.reflect_l e im.inj im.full W Z
      (im.dj_stage_l (ZF.models_kpi_l W) (ZF.models_kpi_l Z)
        (d := d) (x := x) (u := u) (it.stage_l Z)) it

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

theoremₛ Dj_local_stage_d.club_top_l {t : D.Domain}
    (wt : M.mem ω t.val) (reg : D.IsRegularCardinal J t) (no : ¬ Im_measurable_d Z)
    (s : Dj_local_stage_d k ω t.val X U) :
    ∃ F b Y V : D.Domain, Oc_club_filter_d t F ∧ Dj_club_top_d l t F b Y V ∧
      Dj_local_stage_d k ω t.val Y.val V.val := by
  have im := dj_core_inner_l Z ω
  let x : D.Domain := ⟨X,s.1⟩
  let u : D.Domain := ⟨U,s.2.1⟩
  have it : Dj_iterable_d l t x u := (dj_core_iterable_iff_l Z hw).mpr s.2.2.1
  obtainₛ w, wo := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k e im.inj im.full wo hw
  have ot : D.mem w t := Eq.mpr (congrArg (fun v => M.mem v t.val) eq) wt
  obtain_dep ⟨F,club⟩ := oc_club_filter_exists_l W t
  rcases dj_club_top_or_measurable_l (dj_core_zfc_l C hw) wo ot reg club it with
    ⟨b,Y,V,top⟩ | ⟨cm,_,d,_,meas⟩
  · refine ⟨F,b,Y,V,club,top,Y.property,V.property,
      (dj_core_iterable_iff_l Z hw (d := t) (x := Y) (u := V)).mp top.2.2.2.1,fun a ha => ?_⟩
    obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J W reg.isCardinal
    have ah := (dj_region_l Z hw hh a).mpr ha
    let v : D.Domain := ⟨a,H.property.transitive_l Z ah⟩
    have hv : Hmem_d J t v := (hh v).mp ah
    have low : Dj_lower_d l v := by
      obtain_dep ⟨R,rk⟩ := ZF.v_exists_l J W reg.isCardinal.1
      obtain_dep ⟨T,i,tc,h,sm⟩ := hv
      exact .inr ⟨t,x,u,R,it,rk,s.2.2.2 a ha,
        ZF.rk_transitive_bound_l J W tc.1 reg.isCardinal h sm rk v tc.2.1⟩
    obtain_dep ⟨c,oc,P,Q,r,cut,lev,vp⟩ :=
      (dj_lower_club_l (dj_core_zfc_l C hw) wo ot reg club it hv).mp low
    have le := top.2.2.2.2 c ⟨oc,P,Q,r,cut,lev,(r.stage_l W).index⟩
    exact ja_value_mono_l (ZF.models_kpi_l W) le lev top.2.1 v vp
  · have bad : Im_measurable_d W := ⟨ja_model_l W F,Subtype.val,cm,ja_class_l W F,d,meas⟩
    exact (no (bad.up_l (dj_core_definable_l Z hw))).elim

/-- 对应的二分在任意背景中成立，并不预设这个正则点在背景中仍为正则。 -/
theoremₛ dj_local_club_l {t : D.Domain}
    (wt : M.mem ω t.val) (reg : D.IsRegularCardinal J t) (no : ¬ Im_measurable_d Z) :
    (∃ i T, M.mem i t.val ∧ Dj_local_seed_d k ω i t.val T) ∨
    ∃ F b Y V : D.Domain, Oc_club_filter_d t F ∧ Dj_club_top_d l t F b Y V ∧
      Dj_local_stage_d k ω t.val Y.val V.val := by
  rcases dj_local_structure_l C hw wt reg with seed | ⟨X,U,s⟩
  · exact .inl seed
  · exact .inr (s.club_top_l C hw wt reg no)

end YesMetaZFC.SetTheory.InnerModel
