import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderClip

/-! # 最小下降界是极限序数

若存在最大值，舍去首项。下一项已严格低于这个最大值，从它开始的
整条链都可以在更低的界中重写。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A G T F α β γ f g ξ η R S B P o : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

theoremₛ Dj_long_desc_d.limit_l (r : Dj_region_map_d k ω κ X δ Y j) (oa : M.IsOrdinal α)
    (d : Dj_long_desc_d k ω κ j δ α) (first : ∀ b, M.mem b α → ¬ Dj_long_desc_d k ω κ j δ b) :
    M.IsLimitOrdinal α := by
  obtain_dep ⟨F,T,tn,⟨L,fn⟩,rows,less⟩ := d
  obtain_dep ⟨z,zero,zw⟩ := hw.1.1
  obtain_dep ⟨f,_,zf⟩ := fn.2.1 z zw
  obtain_dep ⟨ξ,xd,zx⟩ := tn.2.1 z zw
  have fa := (rows z f zf).2
  obtain_dep ⟨i,ik⟩ := r.limit.2.1
  obtain_dep ⟨v,va,_⟩ := fa.2.1 i ik
  refine ⟨oa,⟨v,va⟩,fun b ba => ?_⟩
  apply Classical.byContradiction
  intro last
  have upper y (ya : M.mem y α) : M.MemberSubset y b := by
    rcases oa.compare_eq_l Z.1 ya ba with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact (oa.mem ba).transitive y lt
    · exact (last ⟨y,ya,gt⟩).elim
  have same {i m n} (mi : M.SuccessorOf m i) (ni : M.SuccessorOf n i) :=
    Z.1.eq_of_same_members m n (fun x => (mi x).trans (ni x).symm)
  obtainₛ σ, shift, next := ⟪n ∈ ω ↦ m ∈ ω | KP.succ0_sat_l(m,n)⟫ using I
  case total => exact fun n nw => (hw.1.2 n nw).imp (fun _ h => h.1)
  case bound =>
    intro i l iw li
    obtain_dep ⟨u,ui,uw⟩ := hw.1.2 i iw
    exact same ui li ▸ uw
  obtainₛ U,un,up := ⟪F ∘ σ⟫ via shift,(fn0_function_l k fn)
  obtainₛ S,sn,sp := ⟪T ∘ σ⟫ via shift,(fn0_function_l k tn)
  have pair {G H} (eq : ∀ n x, Rd_entry_d n x H ↔
      M.mem n ω ∧ ∃ m, Rd_entry_d n m σ ∧ Rd_entry_d m x G)
      {n m x} (mn : M.SuccessorOf m n) (nx : Rd_entry_d n x H) : Rd_entry_d m x G := by
    obtain_dep ⟨_,l,nl,lx⟩ := (eq n x).mp nx
    exact same ((next n l).mp nl).2 mn ▸ lx
  have tail : Dj_long_chain_d k ω κ j δ α U S := by
    refine ⟨fn0_of_function_l k sn,⟨L,fn0_of_function_l k un⟩,?_,?_⟩
    · intro n u nu
      obtain_dep ⟨_,m,_,mu⟩ := (up n u).mp nu
      exact rows m u mu
    intro n m u w a c mn nu mw na mc
    obtain_dep ⟨l,lm,_⟩ := hw.1.2 m (un.input_mem_of_pairMember mw)
    exact less m l u w a c lm (pair up mn nu) (pair up lm mw) (pair sp mn na) (pair sp lm mc)
  obtain_dep ⟨m,mz,mw⟩ := hw.1.2 z zw
  obtain_dep ⟨g,_,mg⟩ := fn.2.1 m mw
  obtain_dep ⟨η,yd,my⟩ := tn.2.1 m mw
  have zm := (next z m).mpr ⟨zw,mz⟩
  have low := (less z m f g ξ η mz zf mg zx my).down_l Z r.toDj_frame_d xd yd fa
    (β := α) ⟨κ,δ,r.move,xd,fa.2.1⟩ upper
  exact first b ba (tail.clip_l C hw r.toDj_frame_d zero ((up z g).mpr ⟨zw,m,zm,mg⟩)
    ((sp z η).mpr ⟨zw,m,zm,my⟩) (oa.mem ba) low r.limit.1)

end YesMetaZFC.SetTheory.InnerModel
