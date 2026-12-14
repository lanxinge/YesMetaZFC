import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ClubExtension
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderTower

/-! # 在同一最大可迭代层内逐次扩大代表族
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ X U δ Y V j Q : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

namespace Dj_ambient_d
variable (hw : M.IsOmega ω) (sq : M.IsCartesianProduct I Q κ κ)
  (agree : Dj_agree_d k ω κ Q X) (d : Dj_ambient_d k ω κ X U δ Y V j Λ)
variable (cc : Dj_cc_d ω κ U)
include hw sq agree d cc

theoremₛ pass_l (a : M.Domain) (r : Dj_station_d k Λ κ X U δ a) :
    ∃ t e, Dj_pass_d k Λ κ X U δ V j t a e := by
  obtain_dep ⟨B,R,p,A,code,pres⟩ := r
  obtain_dep ⟨G,H,F,pool,ext⟩ := d.extend_l C hw sq agree cc pres
  have low := d.square_l Z hw sq agree sq
  have choice := pres.choice_l Z pool (d.power_l Z hw sq agree)
  have fix := (d.leg.base_l Z d.orig).2.2.2
  obtain ⟨st,yt⟩ := d.stages_l Z
  have src := st.ultra.base.bounds
  have dst := yt.ultra.base.bounds
  obtain_dep ⟨P,b,W,club,top,cut⟩ := d.maximum
  obtain_dep ⟨S,T,sys,root⟩ := d.moves
  obtain_dep ⟨_,oy,ly⟩ := yt.level
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oy ly).1
  have hl := ext.placed_l C pool sq low choice src dst pres d.wd d.regular club top cut cl sys root
  obtain_dep ⟨m,W',q,E,main,trace,next,comp⟩ :=
    ext.raise_l Z pool sq low choice src dst pres d.trace hl fix
  obtain_dep ⟨e, dst⟩ := rd_quad_exists_l k H W' q E
  obtain_dep ⟨z, zm⟩ := I.total F m
  obtain_dep ⟨c, gc⟩ := I.total G z
  obtain_dep ⟨u, ec⟩ := I.total e c
  obtain_dep ⟨t, at'⟩ := I.total a u
  exact ⟨t,e,c,B,R,p,A,H,W',q,E,G,F,m,⟨u,ec,at'⟩,code,dst,⟨z,zm,gc⟩,
    pres,next,pool,ext.raw,main,trace,comp⟩

/-- 首行取实际迭代。每一步的传递坍塌都严格低于同一个最大层，
故可沿内部 ω 做依赖选择。 -/
theoremₛ tower_l : ∃ H, Dj_tower_d k Λ ω κ X U δ V j X Y H := by
  obtain_dep ⟨A,src⟩ := d.leg.present_l Z d.orig d.range d.trace
  obtain_dep ⟨a,code⟩ := rd_quad_exists_l k Y V j A
  obtain_dep ⟨H,log⟩ := dj_log_l Z C hw ⟨a,Y,V,j,A,code,src⟩ (d.pass_l C hw sq agree cc)
  obtain ⟨st,yt⟩ := d.stages_l Z
  refine ⟨H,hw,(d.leg.base_l Z d.orig).1,st.limit_l,d.host,d.power_l Z hw sq agree,
    fun sq' => d.square_l Z hw sq agree sq',st.ultra.base.bounds,yt.ultra.base.bounds,log,?_⟩
  intro r s rs
  obtain ⟨pres,pool⟩ := log.left_l Z r
  obtain ⟨raw,main,trace,comp⟩ := log.right_l Z r s rs
  exact ⟨d.extension_l Z hw sq agree pres pool raw,main,trace,comp⟩

end Dj_ambient_d

end YesMetaZFC.SetTheory.InnerModel
