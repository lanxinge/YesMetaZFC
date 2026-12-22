import YesMetaZFC.Model.SetTheory.Embedding.ApproachChain
import YesMetaZFC.SetTheory.Ideal.StationaryLimit
import YesMetaZFC.SetTheory.Ideal.StationaryFilter

/-! # 在平稳多站上同时固定壳内参数

表 f 可以是多值关系。第一次压低出现参数的轮次，第二次压低该轮中的编号。
因此每站只要有一个合格的参数，就能在平稳子集上用同一个。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Ideal
universe u
variable {M : Structure.{u}} {ω μ θ X A B T D K R i P H L F : M.Domain}
variable {N U W E S G C' χ κ ν π σ η j α β γ a b c d e f g p q r s x y z : M.Domain}
variable {A' B' C₀ D' H' N' R' P' S' T' U' V V' W' X' Y Y' Z' : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Lr_approach_d.press_l (hw : M.IsOmega ω) (wm : M.mem ω μ)
    (reg : M.IsRegularCardinal I μ) (h : Lr_approach_d k ω μ W A T K R)
    (stat : Oc_stationary_d μ S)
    (hit : ∀ i, M.mem i S → ∀ H, Lr_prefix_d R i H → ∃ x, M.mem x H ∧ Rd_entry_d i x f) :
    ∃ x E, M.mem x W ∧ Oc_stationary_d μ E ∧ M.MemberSubset E S ∧
      ∀ i, M.mem i E → Rd_entry_d i x f ∧ ∀ H, Lr_prefix_d R i H → M.mem x H := by
  have om := reg.isCardinal.1
  obtainₛ G,rel,read := ⟪i,j ∈ μ | j ∈ i ∧ ∃ Y, rd_entry0_sat_l(j,Y,R) ∧
    ∃ x ∈ Y, rd_entry0_sat_l(i,x,f)⟫ using I
  obtain_dep ⟨U,u⟩ := oc_slice_exists_l Z μ S
  have su := (u S).mpr ⟨stat.1,μ,oc_self_club_l reg.isLimitOrdinal,fun _ p _ => p⟩
  obtain_dep ⟨j,B,jm,sb,bs,first⟩ := u.press_l C hw wm reg stat su (f := G) (by
    intro i is'
    have im := stat.1 i is'
    obtain_dep ⟨H,part⟩ := h.prefix_l Z im
    obtain_dep ⟨x,xh,ix⟩ := hit i is' H part
    obtain_dep ⟨j,ji,Y,jy,xy⟩ := (part x).mp xh
    exact ⟨j,ji,(read i j).mpr ⟨im,om.transitive i im _ ji,ji,Y,jy,x,xy,ix⟩⟩)
  obtain_dep ⟨Y,jy⟩ := (h.seq.2.2 j).mp jm
  obtain_dep ⟨_,_,yw,⟨ν,vm,_,g,inj⟩,_⟩ := h.step jy
  have row i (ib : M.mem i B) : M.mem j i ∧ ∃ x, M.mem x Y ∧ Rd_entry_d i x f := by
    obtain_dep ⟨_,_,ji,X,jx,ok⟩ := (read i j).mp (first i ib)
    exact ⟨ji,h.seq.2.1.2 j X Y jx jy ▸ ok⟩
  obtainₛ Q,rel',code := ⟪i,t ∈ μ | ∃ x ∈ Y, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(x,t,g)⟫ using I
  obtain_dep ⟨L,club,tail⟩ := oc_tail_club_l k reg.isLimitOrdinal vm
  obtainₛ D,cut := ⟪i ∈ B | i ∈ L⟫
  obtain_dep ⟨V,v⟩ := oc_slice_exists_l Z μ B
  have dv := (v D).mpr ⟨fun i l => sb.1 i ((cut i).mp l).1,L,club,fun i ib il => (cut i).mpr ⟨ib,il⟩⟩
  obtain_dep ⟨t,E,_,st,eb,second⟩ := v.press_l C hw wm reg sb dv (f := Q) (by
    intro i id'
    obtain ⟨ib,il⟩ := (cut i).mp id'
    obtain_dep ⟨x,xy,ix⟩ := (row i ib).2
    obtain_dep ⟨t,tv,xt⟩ := inj.1.2.2 x xy
    have im := sb.1 i ib
    exact ⟨t,(om.mem im).transitive ν ((tail i).mp il).2 t tv,
      (code i t).mpr ⟨im,om.transitive ν vm _ tv,x,xy,ix,xt⟩⟩)
  obtain_dep ⟨i,ie,_⟩ := st.2 μ (oc_self_club_l reg.isLimitOrdinal)
  obtain_dep ⟨_,_,x,xy,_,xt⟩ := (code i t).mp (second i ie)
  refine ⟨x,E,yw _ xy,st,fun r l => bs r (eb r l),?_⟩
  intro r re
  obtain_dep ⟨_,_,z,_,rz,zt⟩ := (code r t).mp (second r re)
  exact ⟨inj.2 z x t zt xt ▸ rz,fun H part => (part x).mpr ⟨j,(row r (eb r re)).1,Y,jy,xy⟩⟩

end YesMetaZFC.SetTheory
