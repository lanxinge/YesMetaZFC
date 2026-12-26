import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyRelation
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyHistory
import YesMetaZFC.SetTheory.InnerModel.ProofCode.Construction

/-! # 从复制历史读取原关系复制图
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j f g i x y a b r A V n t h H u v : M.Domain}
variable {w α β w' B L s T U G G' K K' O O' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hist : Ic_history_d Z ω T O G R K' n H S O' G')
include Z hist

/-- 从复制历史中只取站号和实际复制图。工作秩段的额外记录仍可由原历史读回。 -/
theoremₛ Ic_history_d.index_l :
    ∃ L, ∀ i t j, Ilc_link_d L i t j ↔
      i = t ∧ ∃ X A e U α, Ic_at_d H i X A j e U α := by
  have total i (inn : M.mem i n) :
      ∃ w, ∃ X A j e U α, Ic_at_d H i X A j e U α ∧ Rd_triple_d w i i j := by
    haveₛ⟨_,X,A,j,e,U,α,mark,_⟩ := hist.at_l Z inn
    haveₛ⟨w,tag⟩ := pc_triple_exists_l k i i j
    exact ⟨w,X,A,j,e,U,α,mark,tag⟩
  letₛ L := ⟪i ∈ n ↦ w | ∃ X A j e U α, Ic_at_d(H,i,X,A,j,e,U,α) ∧ rd_triple0_sat_l(w,i,i,j)⟫ using I
  case unique =>
    rintro i _ w w' ⟨_,_,j,_,_,_,a,tag⟩ ⟨_,_,j',_,_,_,b,other⟩
    haveₛ⟨_,_,eq,_⟩ := a.unique_l k hist.function b
    exact pn_triple_unique_l Z.1 tag (eq.symm ▸ other)
  refine ⟨L,fun i t j => ?_⟩
  constructor
  · rintro ⟨w,wl,tag⟩
    haveₛ⟨_,_,X,A,_,e,U,α,mark,other⟩ := (hL _).mp wl
    obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l tag other
    exact ⟨rfl,X,A,e,U,α,mark⟩
  rintro ⟨rfl,X,A,e,U,α,mark⟩
  haveₛ⟨w,tag⟩ := pc_triple_exists_l k i i j
  haveₛ⟨c,ic,_⟩ := id mark
  exact ⟨w,(hL _).mpr ⟨i,(hist.domain _).mpr ⟨c,ic⟩,X,A,j,e,U,α,mark,tag⟩,tag⟩

variable (src : It_diagram_d I ω α T O G) (sub : M.MemberSubset B n)
include src sub

/-- 历史中的秩段只占目标站的一部分。其传递性和秩段内的隶属绝对性
足以把图的陪域扩大到整个工作站。 -/
theoremₛ Ic_history_d.raw_l (hw : M.IsOmega ω) :
    ∃ L, Ilc_raw_d k B O G B O' G' L ∧
      ∀ i t j, Ilc_link_d L i t j ↔ i = t ∧ ∃ X A e U β, Ic_at_d H i X A j e U β := by
  haveₛ⟨L,read⟩ := hist.index_l Z
  refine ⟨L,⟨?_,?_,?_,?_⟩,read⟩
  · intro i ib
    haveₛ⟨_,_,_,j,_,_,_,row,_⟩ := hist.at_l Z (sub _ ib)
    exact ⟨i,j,(read _ _ _).mpr ⟨rfl,_,_,_,_,_,row⟩⟩
  · intro i t j ib link
    exact ((read _ _ _).mp link).1 ▸ ib
  · intro i t j c X R e U V ib link ic mx te mu
    haveₛ⟨eq,_,A,_,_,_,at'⟩ := (read _ _ _).mp link
    subst t
    haveₛ⟨_,ic',te',_,_,_,_,_,_,code,small,large,_,model,au,_,_,map⟩ := hist.row_l Z at'
    obtain rfl := src.model_function.2 _ _ _ ic ic'
    obtain rfl := hist.diagram.model_function.2 _ _ _ te te'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx code
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I mu large.1
    have inside := model.source.transitive _ au
    refine ⟨fn0_of_function_l k (map.1.1.mono_target_l I inside),?_⟩
    intro x y u v xu yv xy
    haveₛ⟨ua,va,uv⟩ := (small.2 _ _).mp ((map.relation_l I Z hw mx small.1 xu yv).mp xy)
    exact (large.2 _ _).mpr ⟨inside _ ua,inside _ va,uv⟩
  intro i t j r s h f ib rb a b edge
  haveₛ⟨eq,_,_,_,_,_,at'⟩ := (read _ _ _).mp a
  haveₛ⟨eq',_,_,_,_,_,at''⟩ := (read _ _ _).mp b
  subst t s
  haveₛ⟨g,arrow⟩ := hist.diagram.map_l Z ((hist.order _ _).mpr
    ⟨src.map_bound_l Z edge,sub _ rb⟩)
  haveₛ⟨_,_,ie,_,_,_,_,_,_,_,_,large,_,model,au,_,_,map⟩ := hist.row_l Z at'
  haveₛ⟨_,_,re,_,_,_,_,_,_,_,_,large',_,_,_,_,_,map'⟩ := hist.row_l Z at''
  have target := hist.diagram.elementary _ _ _ _ _ _ _ _ _ arrow ie re large.1 large'.1
  refine ⟨g,arrow,fun x y u v xy xu yv => ?_⟩
  have ux := model.source.transitive _ au _ (map.1.1.output_mem_of_pairMember xu)
  chaseₛ [target.1] at u as ⟨w,_,uw⟩
  haveₛ yw := hist.squares .. at' at'' edge arrow x u y w xu xy uw
  exact map'.1.1.1.2 _ _ _ yw yv ▸ uw

omit src sub in
/-- 复制历史覆盖整张原图时，从工作侧良基枝直接取得原枝良基性。
长度 n 无须为 ω，原模型列也无须预先坍塌。 -/
theoremₛ Ic_history_d.reflect_l (hw : M.IsOmega ω)
    (diagram : It_diagram_d I ω n T O G) (wf : It_wf_branch_d Z ω n S O' G' B) :
    It_wf_branch_d Z ω n T O G B := by
  have branch : It_branch_d n T B := by
    have up := wf.1
    refine ⟨up.subset,fun i j ib jb => ?_,fun i j ij jb => ?_,up.cofinal⟩
    · exact (up.chain i j ib jb).imp (fun h => ((hist.order _ _).mp h).1)
        (fun h => ((hist.order _ _).mp h).1)
    exact up.down _ _ ((hist.order _ _).mpr ⟨ij,up.subset _ jb⟩) jb
  haveₛ⟨_,raw,_⟩ := hist.raw_l Z diagram branch.subset hw
  refine raw.well_founded_l Z diagram hist.diagram hw branch ?_ wf
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,sys,_,lim,model,_⟩ := wf
  haveₛ⟨_,xx⟩ := model.2.1
  haveₛ⟨_,xy⟩ := (lim.range _).mp xx
  haveₛ⟨i,_,ib,_⟩ := (sys.tags.nodes _).mp (lim.projection.bound_l xy).1
  exact ⟨i,ib⟩

end YesMetaZFC.SetTheory.LargeCardinal
