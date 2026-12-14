import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHullStep

/-! # 可数壳链的并与各阶段的迹

有限支撑把每个内部公式见证降回某一阶段。壳链作为整体只在背景中存在，
但每个窗口迹在 K 中仍可注入 κ。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω B j c R : M.Domain} (C : M.Models ZFC)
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

theoremₛ dj_elementary_chain_l {V₀ R c H P : M.Domain} (model : Smdl_d I c V₀ R)
    (gn : M.IsSetFunctionFromTo I H ω P) (inc : Cc_increasing_d I H)
    (elem : ∀ i U, Rd_entry_d i U H → ∃ b T, Ssub_d I c b V₀ R U T ∧ Selem_d I ω c b) :
    ∃ Y L, M.IsRangeOf I L H ∧ M.IsUnionOf Y L ∧ Cc_union_d I H Y ∧
      ∃ b T, Ssub_d I c b V₀ R Y T ∧ Selem_d I ω c b := by
  obtain_dep ⟨n,_,nw⟩ := hw.1.1
  obtain_dep ⟨X,_,nx⟩ := gn.2.2 n nw
  obtainₛ L,ran := ⟪ranₛ(H)⟫ via gn
  obtainₛ Y,un := ⟪⋃L⟫
  have read : Cc_union_d I H Y := by
    intro x
    rw [un x]
    exact ⟨fun ⟨U,ul,xu⟩ => ((ran U).mp ul).elim fun i iu => ⟨i,U,iu,xu⟩,
      fun ⟨i,U,iu,xu⟩ => ⟨U,(ran U).mpr ⟨i,iu⟩,xu⟩⟩
  have inL {i U} (iu : Rd_entry_d i U H) := (ran U).mpr ⟨i,iu⟩
  have directed U T (ul : M.mem U L) (tl : M.mem T L) :
      ∃ R, M.mem R L ∧ M.MemberSubset U R ∧ M.MemberSubset T R := by
    obtain_dep ⟨i,iu⟩ := (ran U).mp ul
    obtain_dep ⟨j,jt⟩ := (ran T).mp tl
    have ord := hw.isOrdinal k
    rcases KP.ordinal_trichotomy_l k (ord.mem (gn.input_mem_of_pairMember iu))
        (ord.mem (gn.input_mem_of_pairMember jt)) with rfl | ij | ji
    · obtain rfl := gn.1.2 _ _ _ iu jt
      exact ⟨U,ul,fun _ h => h,fun _ h => h⟩
    · exact ⟨T,tl,inc i j U T ij iu jt,fun _ h => h⟩
    · exact ⟨U,ul,fun _ h => h,inc j i T U ji jt iu⟩
  refine ⟨Y,L,ran,un,read,mh_elementary_union_l I Z hw model ⟨X,inL nx⟩ un directed ?_⟩
  intro U ul
  obtain_dep ⟨i,iu⟩ := (ran U).mp ul
  exact elem i U iu

variable {v A V d S : D.Domain} (inf : D.IsInfiniteCardinal J o v)
  (m : Smem_d J d V S)
include inf m
variable (closed : ∀ y, D.MemberSubset y A → D.mem y V)
include closed

theoremₛ dj_inner_union_l {X F : M.Domain} (h : Dj_inner_hull_d k ω v.val d.val V.val S.val X)
    (fn : Fn0_d ω V.val F) :
    ∃ Y H P, (∃ b R, Ssub_d I d.val b V.val S.val Y R ∧ Selem_d I ω d.val b) ∧
      M.MemberSubset X Y ∧ (∀ i f, Rd_entry_d i f F → M.mem f Y) ∧
      M.IsSetFunctionFromTo I H ω P ∧ Cc_increasing_d I H ∧ Cc_union_d I H Y ∧
      ∀ i U, Rd_entry_d i U H → ∃ T, M.mem T Y ∧ Dj_small_d k ω v.val T ∧
        ∀ z, M.mem z T ↔ M.mem z A.val ∧ M.mem z U := by
  obtain_dep ⟨H,P,gn,inc,elem,⟨n,_,nx⟩,next⟩ := dj_inner_chain_l C hw inf m closed h fn
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨Y,_,_,_,read,sub⟩ := dj_elementary_chain_l C hw (image_smem_l e im.inj im.full l k m).1
    gn inc (fun _ U iu => (elem U (gn.output_mem_of_pairMember iu)).2)
  refine ⟨Y,H,P,sub,fun x hx => (read x).mpr ⟨n,X,nx,hx⟩,?_,gn,inc,read,?_⟩
  · intro i f edge
    have iw := (fn0_function_l k fn).input_mem_of_pairMember edge
    obtain_dep ⟨j,s,jw⟩ := hw.1.2 i iw
    obtain_dep ⟨U,_,iu⟩ := gn.2.2 i iw
    obtain_dep ⟨T,_,jt⟩ := gn.2.2 j jw
    exact (read f).mpr ⟨j,T,jt,(next i j U T s iu jt).1 f edge⟩
  intro i U iu
  obtain_dep ⟨j,s,jw⟩ := hw.1.2 i (gn.input_mem_of_pairMember iu)
  obtain_dep ⟨T,tp,jt⟩ := gn.2.2 j jw
  obtain_dep ⟨R,rt,cut⟩ := (next i j U T s iu jt).2
  let r : D.Domain := ⟨R,(elem T tp).1.1.transitive_l Z rt⟩
  have small := (elem U (gn.output_mem_of_pairMember iu)).1
  let u : D.Domain := ⟨U,small.1⟩
  obtain_dep ⟨_,inj⟩ := dj_small_core_l Z hw (a := u) (d := v) small
  obtainₛ _,inc' := ⟪r ↪ u⟫ using J via W, (fun z hz => ((cut z.val).mp hz).2)
  exact ⟨R,(read R).mpr ⟨j,T,jt,rt⟩,dj_core_small_l Z hw (ZF.exists_compositionInjection W J inc' inj),cut⟩

end YesMetaZFC.SetTheory.InnerModel
