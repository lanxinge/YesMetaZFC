import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreProjectedHull
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHullUnion

/-! # 投影壳的可数并

在可数并上同时保留层高和初段表，捕获每个下降代表。壳在 ν 处的截面
恰为 κ，而 ν 上的每一个关系都能沿中间图拉回。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ ν μ E H q τ P G T V d S X Y i j B : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw
variable {a W₀ : D.Domain} (reg : D.IsRegularCardinal J a) (wa : M.mem ω a.val) (hh : H_d J a W₀)
  (h : Dj_embedding_d k ω W₀.val H q)
  (chain : Dj_window_chain_d k ω ν τ P d V S G T)
  (hit : Dj_window_hit_d k ω τ P G T q)
  (tv : M.TransitiveSet V) (model : Smem_d I d V S)
include reg wa hh h chain hit tv model

private theoremₛ dj_projected_elementary_l (ix : Rd_entry_d i X T) (p : Dj_projected_d q X Y) :
    ∃ b R, Ssub_d I d b V S Y R ∧ Selem_d I ω d b := by
  obtain_dep ⟨U,f,j,code⟩ := (chain.stage ix).code_l Z hw tv model
  obtain_dep ⟨⟨B,A,xb,ab⟩,⟨tx,u,y,tu,yu⟩,_⟩ := hit.read_l Z hw h chain ix
  obtain rfl := mc_value_unique_l (ZF.models_kpi_l Z) (code.carrier_l Z) xb
  have bu := (code.entry_l Z).mpr ⟨tx,tu⟩
  have keep := h
  obtain_dep ⟨_,_,_,_,_,_,src,dst,map⟩ := keep
  have ya := (map.member_l I Z hw src dst yu ab).mpr (code.inverse.1.1.input_mem_of_pairMember bu)
  have ne : ∃ z, M.mem z A := ⟨y,ya⟩
  obtain_dep ⟨c,r,m⟩ := smdl_membership_l I Z ne
  exact p.elementary_l Z hw h model code m
    (dj_h_truth_l C hw reg wa hh (map.1.1.input_mem_of_pairMember ab) ne) ab

variable (kn : Rd_entry_d κ ν q) (fix : ∀ x, M.mem x κ → Rd_entry_d x x q)
  (tr : M.TransitiveSet ν)
include kn fix tr

theoremₛ Dj_window_hit_d.union_l {F} (fn : Fn0_d ω F G)
    (inf : M.IsInfiniteCardinal I ω μ) (small : M.CardinalLessOrEqual I ν μ) :
    ∃ A b R, Ssub_d I d b V S A R ∧ Selem_d I ω d b ∧ M.CardinalLessOrEqual I A μ ∧
      M.mem ν A ∧ M.mem τ A ∧ M.mem P A ∧ (∀ x, M.mem x κ ↔ M.mem x A ∧ M.mem x ν) ∧
      (∀ i f, Rd_entry_d i f G → M.mem f A) ∧
      ∀ z, M.mem z A → M.IsSetRelationOn I z ν → ∃ x, Rd_entry_d x z q := by
  obtain_dep ⟨L,D,gn,inc,row⟩ := hit.project_l Z hw h chain tv model
  obtain_dep ⟨A,R,ran,un,read,b,S₀,sub,elem⟩ :=
    dj_elementary_chain_l C hw model.1 gn inc (by
      intro i U iu
      obtain_dep ⟨X,ix,p⟩ := row i U iu
      exact dj_projected_elementary_l C hw reg wa hh h chain hit tv model ix p)
  have size : M.CardinalLessOrEqual I A μ := by
    have low := ZF.range_size_l I Z inf.1.1 inf.2 gn ran
    apply ZFC.infinite_union_l I C hw inf low un
    intro U ur
    obtain_dep ⟨n,nu⟩ := (ran U).mp ur
    obtain_dep ⟨X,nx,p⟩ := row n U nu
    obtain_dep ⟨_,f,_,fi⟩ := (chain.stage nx).1
    obtainₛ _,inj := ⟪U ↪ X⟫ using I via (fun x xu => ((p x).mp xu).1)
    obtain_dep ⟨_,nm⟩ := small
    obtain_dep ⟨_,uv⟩ := ZF.exists_compositionInjection Z I inj fi
    exact ZF.exists_compositionInjection Z I uv nm
  obtain_dep ⟨n,_,nw⟩ := hw.1.1
  obtain_dep ⟨U,_,nu⟩ := gn.2.2 n nw
  obtain_dep ⟨X,nx,p⟩ := row n U nu
  obtain ⟨vx,vX,_,_⟩ := chain.base nx
  obtain ⟨vu,ku,_⟩ := p.base_l Z hw h tr vx vX kn fix
  obtain_dep ⟨_,ta,pa,_⟩ := hit.read_l Z hw h chain nx
  have ua : M.MemberSubset U A := fun x xu => (read x).mpr ⟨n,U,nu,xu⟩
  refine ⟨A,b,S₀,sub,elem,size,ua ν vu,ua τ ((p τ).mpr ta),ua P ((p P).mpr pa),?_,?_,?_⟩
  · intro x
    constructor
    · intro xk
      have m := h
      obtain_dep ⟨_,_,_,_,_,_,a,b,g⟩ := m
      exact ⟨ua x (ku x xk),(g.member_l I Z hw a b (fix x xk) kn).mp xk⟩
    · rintro ⟨xa,xv⟩
      obtain_dep ⟨i,Y,iy,xy⟩ := (read x).mp xa
      obtain_dep ⟨W,iw,w⟩ := row i Y iy
      obtain ⟨vw,vW,_⟩ := chain.base iw
      exact (w.base_l Z hw h tr vw vW kn fix).2.2 x xy xv
  · intro i f edge
    have iw := (fn.bound_l edge).1
    obtain_dep ⟨j,s,jw⟩ := hw.1.2 i iw
    obtain_dep ⟨Y,_,iy⟩ := gn.2.2 i iw
    obtain_dep ⟨B,_,jb⟩ := gn.2.2 j jw
    obtain_dep ⟨U,iu,_⟩ := row i Y iy
    obtain_dep ⟨D,jd,p⟩ := row j B jb
    obtain_dep ⟨_,g,ig,sel⟩ := (hit.read_l Z hw h chain iu).2.2.2 j D s jd
    obtain rfl := (fn0_function_l k fn).1.2 i f g edge ig
    exact (read f).mpr ⟨j,B,jb,(p f).mpr sel⟩
  intro z za rel
  obtain_dep ⟨i,Y,iy,zy⟩ := (read z).mp za
  obtain_dep ⟨W,iw,p⟩ := row i Y iy
  obtain_dep ⟨_,_,_,code⟩ := (chain.stage iw).code_l Z hw tv model
  obtain ⟨vw,vW,_⟩ := chain.base iw
  exact p.relation_l Z hw tv model code tr vw vW zy rel

end YesMetaZFC.SetTheory.InnerModel
