import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRowMeeting
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCountable

/-! # 首次遗漏严格低于临界点时，派生列的可数交性

先用 δ 的 K 幂集的编号，再用 δ 与 v 的两次 K 后继计算，
把任意内部 ω 列的下标逐次降到 σ、κ、v 的有界初段。
三次降阶均明列所需的不可数共尾度，不采用模型外的 ω 序列。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A σ V T T' e e' z : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
private theoremₛ dj_row_indices_l {F a} (wide : Lr_wide_d ω a)
    (ft : Fn0_d ω T F) (num : M.IsSetFunctionFromTo I e T a) :
    ∃ b H, M.mem b a ∧ Fn0_d ω b H ∧
      ∀ i x, Rd_entry_d i x F → ∃ r, Rd_entry_d i r H ∧ Rd_entry_d x r e := by
  obtainₛ H,fn,comp := ⟪e ∘ F⟫ via (fn0_function_l k ft), num
  obtain_dep ⟨b,ba,lim⟩ := wide H (fn0_of_function_l k fn)
  refine ⟨b,H,ba,(fn0_of_function_l k fn).retarget_l lim,?_⟩
  intro i x ix
  obtain_dep ⟨r,_,xr⟩ := num.2.2 x (ft.bound_l ix).2
  exact ⟨r,(comp i r).mpr ⟨(ft.bound_l ix).1,x,ix,xr⟩,xr⟩

variable (hw : M.IsOmega ω)
local_alias "K" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include g hw

/-- V 中的集合不必事先有一张属于 K 的联合表；只对它们的像要求有正列见证。 -/
theoremₛ Dj_lift_d.index_cc_l {v d u : K.Domain}
    (od : M.IsOrdinal δ) (eq : d.val = δ) (vk : M.mem v.val κ)
    (nd : K.IsHartogsNumber J d v) (nu : K.IsHartogsNumber J u d)
    (prior : Dj_prior_d k ω v.val A) (us : M.MemberSubset u.val τ)
    (su : Rd_entry_d σ u.val j) (tt : Rd_entry_d T T' j) (ct : Dj_core_d k ω T')
    (ee : Rd_entry_d e e' j) (ce : Dj_core_d k ω e') (num : M.IsSetInjectionFromTo I e' T' u.val)
    (ws : Lr_wide_d ω σ) (wk : Lr_wide_d ω κ) (wv : Lr_wide_d ω v.val)
    (zd : M.mem z δ) (pos : ∀ x, M.mem x V → ∃ y, M.mem y T' ∧ Rd_entry_d x y j ∧ M.mem z y) :
    Dj_cc_d ω κ V := by
  subst δ
  let m := g.toLr_map_d
  obtain_dep ⟨_,_,_,_,lim,dt,_⟩ := g.slice
  have vt := lim.1.transitive _ dt _ (od.transitive _ g.upper _ vk)
  have ie := (lr_injection_l Z hw m tt su ee).mpr num
  intro F fn
  have ft : Fn0_d ω T F := by
    apply fn.retarget_l
    intro i x ix
    obtain_dep ⟨y,yt,xy,_⟩ := pos x (fn.bound_l ix).2
    exact (m.mem_l Z hw xy tt).mpr yt
  obtain_dep ⟨b,E,bs,be,first⟩ := dj_row_indices_l Z ws ft ie.1
  obtain_dep ⟨b',bb⟩ := m.value_l (m.trans σ (m.src_l su) b bs)
  have bu := (m.mem_l Z hw bb su).mp bs
  obtain_dep ⟨f,f',ff,cf,fi⟩ := g.index_chart_l Z hw bb g.move bu nu (us _ bu) dt
  obtain_dep ⟨c,G,ck,cg,next⟩ := dj_row_indices_l Z wk be fi.1
  have cd := od.transitive _ g.upper c ck
  have cc := g.fixed c ck
  obtain_dep ⟨h,h',hh,ch,hi⟩ := g.index_chart_l Z hw cc (g.fixed _ vk) cd nd (lim.1.transitive _ dt _ cd) vt
  obtain_dep ⟨a,L,av,al,last⟩ := dj_row_indices_l Z wv cg hi.1
  obtain_dep ⟨y,yk,meet⟩ := g.short_column_l Z hw prior (g.limit.1.transitive _ vk) av zd od
    tt ct ee ce bb (u.property.transitive_l Z bu) ff cf cc (d.property.transitive_l Z cd)
    hh ch ie.2 fi.2 hi.2
  refine ⟨y,yk,?_⟩
  intro i x ix
  obtain_dep ⟨y',_,xy,zy⟩ := pos x (fn.bound_l ix).2
  obtain_dep ⟨r,ir,xr⟩ := first i x ix
  obtain_dep ⟨s,is',rs⟩ := next i r ir
  obtain_dep ⟨t,it,st⟩ := last i s is'
  exact meet x y' r s t (ft.bound_l ix).2 xy zy (be.bound_l ir).2 xr
    (cg.bound_l is').2 rs (al.bound_l it).2 st

end YesMetaZFC.SetTheory.InnerModel
