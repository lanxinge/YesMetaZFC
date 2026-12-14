import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderMeasure
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCoreRank
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 长扩张的非良基性给出实际的可数序数下降链

依赖选择先给出一列有序对。保留每个坐标，只将首分量与 K 中的秩函数复合。
生成的两列都是背景中的集合函数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A G T F α β γ f g ξ η R S B P : M.Domain} (C : M.Models ZFC)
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

variable (a : Extensional M) in
set_predicate Dj_term_lt_d / dj_term_lt_m (κ j g η f ξ) in M using a :=
  ⟪∃ R S, rd_entry0_sat_l(R,S,j) ∧ rd_entry0_sat_l(η,ξ,S) ∧
    ∀ i ∈ κ, ∀ l ∈ κ, rd_entry0_sat_l(i,l,R) →
      ∃ x y, rd_entry0_sat_l(i,x,g) ∧ rd_entry0_sat_l(l,y,f) ∧ x ∈ y⟫

variable (p : M.Models KP) in
set_predicate Dj_long_chain_d / dj_long_chain_m (ω κ j δ α F T) in M using p, p.1 :=
  ⟪Fn0_d(ω,δ,T) ∧ (∃ G, Fn0_d(ω,G,F)) ∧
    (∀ n f, rd_entry0_sat_l(n,f,F) → Dj_core_d(ω,f) ∧ Fn0_d(κ,α,f)) ∧
    ∀ n m f g ξ η, KP.succ0_sat_l(m,n) → rd_entry0_sat_l(n,f,F) → rd_entry0_sat_l(m,g,F) →
      rd_entry0_sat_l(n,ξ,T) → rd_entry0_sat_l(m,η,T) → Dj_term_lt_d(κ,j,g,η,f,ξ)⟫

variable (p : M.Models KP) in
set_predicate Dj_long_desc_d / dj_long_desc_m (ω κ j δ α) in M using p, p.1 :=
  ⟪∃ F T, Dj_long_chain_d(ω,κ,j,δ,α,F,T)⟫

theoremₛ dj_rank_descent_l (ck : Dj_core_d k ω κ) (ca : Dj_core_d k ω A)
    (sp : Dj_reps_d k ω κ A G) (prod : M.IsCartesianProduct I B G δ)
    (edge : ∀ p q, Rd_entry_d p q R ↔ M.mem p B ∧ M.mem q B ∧ Dj_ext_edge_d κ j p q)
    (seq : Fn0_d ω B S) (drop : Wf_desc_d R S) :
    ∃ α, M.IsOrdinal α ∧ Dj_long_desc_d k ω κ j δ α := by
  obtain_dep ⟨α,r,oa,cr,fr,mono⟩ := ca.rank_map_l Z hw
  have co := dj_core_ordinal_l Z (ω := ω) α oa
  obtain_dep ⟨H,_,space⟩ := dj_function_space_l Z hw ck co
  have row i (iw : M.mem i ω) : ∃ t f x, Rd_entry_d i t S ∧ M.mem f G ∧ M.mem x δ ∧ KPair_d M t f x := by
    obtain_dep ⟨t,tb,it⟩ := seq.2.1 i iw
    obtain_dep ⟨f,fg,x,xd,tag⟩ := (prod t).mp tb
    exact ⟨t,f,x,it,fg,xd,tag⟩
  have unique {i t u f g x y} (it : Rd_entry_d i t S) (iu : Rd_entry_d i u S)
      (left : KPair_d M t f x) (right : KPair_d M u g y) : f = g ∧ x = y :=
    kpair_injective_l M ((fn0_function_l k seq).1.2 i t u it iu ▸ left) right
  obtainₛ T, tn, coords := ⟪i ∈ ω ↦ x ∈ δ | x ∈ δ ∧ ∃ t, rd_entry0_sat_l(i,t,S) ∧
    ∃ f ∈ G, kpair0_sat_l(t,f,x)⟫ using I
  case total =>
    intro i iw
    obtain_dep ⟨t,f,x,it,fg,xd,tag⟩ := row i iw
    exact ⟨x,xd,t,it,f,fg,tag⟩
  case unique =>
    rintro i _ x y ⟨_,t,it,_,_,tag⟩ ⟨_,u,iu,_,_,tag'⟩
    exact (unique it iu tag tag').2
  obtainₛ F, fn, read := ⟪i ∈ ω ↦ h ∈ H | h ∈ H ∧ ∃ t, rd_entry0_sat_l(i,t,S) ∧
    ∃ f ∈ G, (∃ x ∈ δ, kpair0_sat_l(t,f,x)) ∧ Cp0_d(κ,A,α,f,r,h)⟫ using I
  case total =>
    intro i iw
    obtain_dep ⟨t,f,x,it,fg,xd,tag⟩ := row i iw
    obtain ⟨ff,cf⟩ := (sp f).mp fg
    obtain_dep ⟨h,ch,cmp⟩ := ck.comp_l Z hw ca co cf cr ff fr
    exact ⟨h,(space h).mpr ⟨ch,cmp.1⟩,t,it,f,fg,⟨x,xd,tag⟩,cmp⟩
  case unique =>
    rintro i _ h l ⟨_,t,it,f,fg,⟨x,_,tag⟩,p⟩ ⟨_,u,iu,g,_,⟨y,_,tag'⟩,q⟩
    obtain rfl := (unique it iu tag tag').1
    exact cp0_unique_l Z.1 ((sp f).mp fg).1 fr p q
  have term i f ξ (if' : Rd_entry_d i f F) (ix : Rd_entry_d i ξ T) :
      ∃ t g, Rd_entry_d i t S ∧ M.mem g G ∧ KPair_d M t g ξ ∧ Cp0_d κ A α g r f := by
    obtain_dep ⟨_,_,t,it,g,gg,⟨x,_,tag⟩,cmp⟩ := (read i f).mp if'
    obtain_dep ⟨_,_,u,iu,_,_,tag'⟩ := (coords i ξ).mp ix
    exact ⟨t,g,it,gg,(unique it iu tag tag').2 ▸ tag,cmp⟩
  refine ⟨α,oa,F,T,fn0_of_function_l k tn,⟨H,fn0_of_function_l k fn⟩,
    fun i f h => (space f).mp (fn.output_mem_of_pairMember h),?_⟩
  intro n m f g ξ η mn nf mg nx my
  obtain_dep ⟨a,u,na,ug,tag,p⟩ := term n f ξ nf nx
  obtain_dep ⟨b,v,mb,vg,tag',q⟩ := term m g η mg my
  let src : Dj_term_m G δ := ⟨u,ξ,ug,tn.output_mem_of_pairMember nx⟩
  let l : Dj_term_m G δ := ⟨v,η,vg,tn.output_mem_of_pairMember my⟩
  obtain_dep ⟨E,P,ep,yx,low⟩ := (Dj_term_m.test_iff_l (x := l) (y := src) tag' tag).mp
    ((edge b a).mp (drop n m a b mn na mb)).2.2
  refine ⟨E,P,ep,yx,fun i ik d dk id => ?_⟩
  obtain_dep ⟨x,y,ix,dy,xy⟩ := low i ik d dk id
  have fu := ((sp u).mp ug).1
  have fv := ((sp v).mp vg).1
  obtain_dep ⟨x',_,xx⟩ := fr.2.1 x (fv.bound_l ix).2
  obtain_dep ⟨y',_,yy⟩ := fr.2.1 y (fu.bound_l dy).2
  exact ⟨x',y',(q.value_l fv fr ix).mpr xx,(p.value_l fu fr dy).mpr yy,mono _ _ _ _ xx yy xy⟩

theoremₛ Dj_region_map_d.descent_l {μ} (r : Dj_region_map_d k ω κ X θ Y j)
    (wt : M.mem ω θ) (reg : M.IsRegularCardinal I θ) (mt : M.mem μ θ)
    (size : M.CardinalLessOrEqual I X μ) (no : ¬ Im_measurable_d Z) :
    ∃ α, M.IsOrdinal α ∧ Dj_long_desc_d k ω κ j θ α := by
  apply Classical.byContradiction
  intro none
  apply no
  apply r.measurable_l C hw wt reg mt size
  intro A G B R ca _ _ sp prod edge
  apply wf_of_no_desc_l Z (ZFC.dc_l I C hw)
  exact fun S seq drop => none (dj_rank_descent_l C hw
    (r.core.transitive_l Z (r.inject.1.input_mem_of_pairMember r.move)) ca sp prod edge seq drop)

end YesMetaZFC.SetTheory.InnerModel
