import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveDegree
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverHighChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredStock

/-! # 正等级活动缺口的代表

首个检测等级为 m+1 时，使用第 m 级程序在低序数上的实际限制。
定义域扩大和沿层内投影重标都不需要额外的选值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω η B d U W Y P n m Ξ v D f : M.Domain}

structure Dj_active_m (k : M.Models KP) (ω η B d U W Y P : M.Domain) extends
    Ra_measured_m k ω d U W Y P where
  n : M.Domain
  m : M.Domain
  Ξ : M.Domain
  low : M.MemberSubset η W
  degree : Dj_active_degree_d ω η B W P n
  succ : M.SuccessorOf n m
  stock : Ra_measured_stock_d W Y P m Ξ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z

theoremₛ Dj_active_degree_d.stock_l (t : Ra_measured_m k ω d U W Y P)
    (ew : M.MemberSubset η W) (deg : Dj_active_degree_d ω η B W P n) (mn : M.SuccessorOf n m) :
    ∃ h : Dj_active_m k ω η B d U W Y P, h.n = n ∧ h.m = m := by
  obtain_dep ⟨S,stock⟩ := ra_measured_stock_l Z W Y P m
  exact ⟨⟨t,n,m,S,ew,deg,mn,stock⟩,rfl,rfl⟩

namespace Dj_active_m
variable (h : Dj_active_m k ω η B d U W Y P)
local_alias "t" => h.toRa_measured_m
include h

theoremₛ prev_l : M.mem h.m ω :=
  (h.omega.isOrdinal k).transitive h.n h.degree.1 h.m h.succ.predecessor_mem

theoremₛ pool_l (v : M.Domain) : ∃ D, ∀ f, M.mem f D ↔ Fn0_d v W f ∧ M.mem f h.Ξ := by
  let Ξ := h.Ξ
  obtainₛ D,read := ⟪f ∈ Ξ | fn0_sat_l(v,W,f)⟫
  exact ⟨D,fun f => (read f).trans and_comm⟩

theoremₛ programs_l {r} (f : Fin r → M.Domain) (fa : ∀ j, M.mem (f j) h.Ξ) :
    ∃ u : Fin r → M.Domain → M.Domain, (∀ j, Ra_calc_d W P h.m (u j)) ∧
      ∀ j, ∀ ⦃i y⦄, Rd_entry_d i y (f j) → u j i = y := by
  obtain_dep ⟨u,read⟩ := dj_fin_rows_l fun j => h.stock.program_l Z t (fa j)
  exact ⟨u,fun j => (read j).1,fun j => (read j).2⟩

variable (ve : M.mem v η)
include ve

theoremₛ admit_l (fw : M.mem f W) (fn : Fn0_d v W f) : M.mem f h.Ξ :=
  h.stock.admit_l Z t (h.low v ve) (h.prev_l Z) fw fn

theoremₛ trace_of_l {J : M.Domain → Prop} (test : Ra_dec_d W P h.m J) :
    ∃ A, M.mem A B ∧ ∀ i, M.mem i A ↔ M.mem i v ∧ J i := by
  obtain_dep ⟨F,mf,p,pw,eval⟩ := test
  obtainₛ A,cut := ⟪i ∈ v | Ra_pos_d(W,F,p,i)⟫
  have vw := h.low v ve
  have ab := h.degree.low_l h.succ.predecessor_mem ve vw (.inl fun _ a => a) mf
    (show Ra_test_d W F v A from ⟨p,pw,cut⟩)
  exact ⟨A,ab,fun i => (cut i).trans (and_congr_right fun iv =>
    eval i ((h.toRa_measured_m.base_l Z).trans v vw i iv))⟩

variable (pool : ∀ f, M.mem f D ↔ Fn0_d v W f ∧ M.mem f h.Ξ)
include pool

theoremₛ realize_l {u} (cu : Ra_calc_d W P h.m u) :
    ∃ f, M.mem f D ∧ ∀ i, M.mem i v → Rd_entry_d i (u i) f := by
  obtain_dep ⟨f,fa,fn,val⟩ := h.stock.realize_l Z t (h.low v ve) cu
  exact ⟨f,(pool f).mpr ⟨fn,fa⟩,val⟩

theoremₛ pad_l {u} (ov : M.IsOrdinal v) (uv : M.mem u v) (fa : M.mem f h.Ξ) (fn : Fn0_d u W f) :
    ∃ g, M.mem g D ∧ ∀ ⦃i z⦄, Rd_entry_d i z f → Rd_entry_d i z g := by
  obtain_dep ⟨r,cr,read⟩ := h.stock.program_l Z t fa
  obtain_dep ⟨g,gd,val⟩ := h.realize_l Z ve pool cr
  have sub := ov.transitive u uv
  exact ⟨g,gd,fun i z iz => read iz ▸ val i (sub i (fn.bound_l iz).1)⟩

theoremₛ project_l : Dj_projectable_d v W W D := by
  intro p f pw fp fd
  have vw := h.low v ve
  obtain_dep ⟨a,ca,read⟩ := h.toRa_measured_m.apply_l Z (h.prev_l Z) vw pw (fp.mono_target_l ((h.toRa_measured_m.base_l Z).trans v vw))
  obtain ⟨fn,fa⟩ := (pool f).mp fd
  obtain_dep ⟨u,cu,eval⟩ := h.stock.program_l Z t fa
  obtain_dep ⟨g,gd,val⟩ := h.realize_l Z ve pool (ca.comp_l Z t cu)
  refine ⟨g,gd,((pool g).mp gd).1,fun i iv => ?_⟩
  obtain_dep ⟨j,jv,ij⟩ := fp.2.1 i iv
  obtain_dep ⟨x,xw,jx⟩ := fn.2.1 j jv
  exact ⟨j,jv,x,xw,ij,jx,by simpa only [read ij,eval jx] using val i iv⟩

end Dj_active_m
end YesMetaZFC.SetTheory.InnerModel
