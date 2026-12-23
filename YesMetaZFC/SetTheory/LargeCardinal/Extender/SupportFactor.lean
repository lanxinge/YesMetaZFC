import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportInclusion
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge

/-! # 截取支撑所得的共尾因子图
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R S j d d' f g i x y a r A n h F q p u v : M.Domain}
variable {α χ E J L Q s U G π G₀ J₀ K R₀ l : M.Domain}

/-- 将 j 的支撑限到 χ 所得的超幂及其因子。最后一项给出精确值域，
因此可以用原图中的生成元直接判断因子固定的初段。 -/
structure Eg_cut_d (l : M.Models KP) (ω X Y j d χ U i f : M.Domain) : Prop where
  target : M.TransitiveSet U
  first : Ra_delta_map_d l X U i
  cofinal : Ra_cofinal_d U i
  next : Ra_delta_map_d l U Y f
  upper : Ra_cofinal_d Y f
  comp : Cp0_d X U Y i f j
  range : ∀ y, (∃ u, Rd_entry_d u y f) ↔ Eg_span_d ω X j d χ y

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 同一索引图在两个长度上分别导出测度。长商是给定的 Y，短商经移位
自动良基。短支撑名字在长商中的求值正好列出因子图的全部值。 -/
theoremₛ Eg_hull_d.cut_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (map : Ra_delta_map_d k X Y j) (ty : M.TransitiveSet Y) (crit : Wd_crit_d I X j d d')
    (ld : M.MemberSubset L d') (full : Eg_hull_d ω X j d L Y) (cl : M.MemberSubset χ L) :
    ∃ U i f, Eg_cut_d k ω X Y j d χ U i f := by
  have dx := crit.source
  have ne := (crit.limit_l Z map).2.1
  have measure {r} (rd : M.MemberSubset r d') :
      ∃ F G R, Ew_source_d k ω d r X F ∧ Eg_trace_d ω d r X j F ∧ Ew_raw_d ω d r X X F G R := by
    haveₛ⟨S,seq⟩ := ZF.fseq_space_exists_l I Z hw r
    haveₛ⟨F,fam⟩ := es_family_exists_l I Z hw seq j d
    haveₛ⟨G,R,raw⟩ := ew_raw_l Z hw d r X X F
    exact ⟨F,G,R,fam.direct_l Z hw oa lx ne map crit.image seq rd,fam.trace_l Z seq X,raw⟩
  haveₛ⟨F,G,R,base,trace,raw⟩ := measure ld
  haveₛ⟨J,col,diag,read⟩ := raw.recover_l Z hw oa lx map ty full crit.image ld base trace
  haveₛ⟨E,G₀,R₀,base₀,trace₀,raw₀⟩ := measure (r := χ) (fun _ h => ld _ (cl _ h))
  haveₛ⟨π,ident,_,same⟩ := ra_identity_l Z X A
  haveₛ⟨s,inj,fix,push⟩ := trace₀.inclusion_l Z trace cl same
  have dd := (same _ _).mpr ⟨dx,rfl⟩
  haveₛ⟨U,J₀,i,Q,f,col₀,_,left,co,move,sq,right,comm⟩ :=
    raw₀.shift_to_l Z hw oa lx base₀ ident dd (fun _ h => h) inj push raw oa lx dx base col diag
  have diag' {x y u} (xu : Rd_entry_d x u i) (xy : Rd_entry_d x y j) : Rd_entry_d u y f :=
    comm _ _ _ _ ((same _ _).mpr ⟨map.inject.1.input_mem_of_pairMember xy,rfl⟩) xu xy
  have upper : Ra_cofinal_d Y f := by
    intro y yy
    haveₛ⟨x,v,xv,yv⟩ := full.cofinal_l Z hw (ja_generated_source_l Z hw oa lx dx) map crit.image _ yy
    haveₛ⟨u,_,xu⟩ := left.inject.1.2.2 _ (map.inject.1.input_mem_of_pairMember xv)
    exact ⟨u,v,diag' xu xv,yv⟩
  have comp : Cp0_d X U Y i f j := by
    refine ⟨fn0_of_function_l k map.inject.1,fun x xx => ?_⟩
    haveₛ⟨u,uu,xu⟩ := left.inject.1.2.2 x xx
    haveₛ⟨y,yy,xy⟩ := map.inject.1.2.2 x xx
    exact ⟨u,uu,y,yy,xu,diag' xu xy,xy⟩
  have unchanged {p q} (pq : Rd_entry_d p q Q) : p = q := by
    haveₛ⟨pg,qg⟩ := move.1.bound_l pq
    exact (move.2 pq).unchanged_l Z ident same cl inj.1 fix ((raw₀.node _).mp pg) ((raw.node _).mp qg)
  refine ⟨U,i,f,col₀.transitive,left,co,right,upper,comp,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨u,uy⟩
    haveₛ⟨p,q,_,pq,qy⟩ := (sq _ _).mp uy
    obtain rfl := unchanged pq
    haveₛ⟨n,a,g,tag,nw,inj',gx,fn⟩ := (raw₀.node _).mp (move.1.bound_l pq).1
    haveₛ⟨_,_,_,key,_,val⟩ := (read _ _).mp qy
    obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l key
    exact ⟨n,nw,a,inj',g,gx,fn,val⟩
  rintro ⟨n,nw,a,ha,g,gx,fn,val⟩
  haveₛ⟨p,tag⟩ := pc_triple_exists_l k n a g
  have pg := (raw₀.node _).mpr ⟨n,a,g,tag,nw,ha,gx,fn⟩
  haveₛ⟨u,_,pu⟩ := col₀.function.2.1 _ pg
  haveₛ⟨q,_,pq⟩ := move.1.2.1 _ pg
  obtain rfl := unchanged pq
  have wide := (co_inj0_iff_l k).mpr
    ⟨fn0_function_l k (ha.1.mono_target_l cl),((co_inj0_iff_l k).mp ha).2⟩
  exact ⟨u,(sq _ _).mpr ⟨p,p,pu,pq,(read _ _).mpr ⟨n,a,g,tag,⟨nw,wide,gx,fn⟩,val⟩⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
