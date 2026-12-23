import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchAcceptable
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchEnd
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.OriginalLimit
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredicateCone
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.SelectionLimit

/-! # 由给定首边与末端参数像回收实际的良基共尾枝
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} {Q₀ : M.Domain}
variable {ω X Y c e R S j d f g g' P i x y a b r A V z h : M.Domain}
variable {H D F q p u v w α β E B B' C L Q s T c' U W G N : M.Domain}
variable {S₀ F₀ π O K γ j₀ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z
variable (stage : Itp_tree_d Z ω c α T O G R)
include stage
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include empty pred

/-- 从有索引的良基枝构造带谓词末模型。可数坍塌只须含树、根谓词和末模型两部分。
搜索标记及各站谓词由这些数据构造，最终收回原枝和原来的起点图。 -/
theoremₛ It_wf_branch_d.recover_l (step : Itp_edge_d k ω T O G R P i j V D W E h d L F)
    (gen : Ra_generated_d k ω D V d a) (wf : It_wf_branch_d Z ω α T O G B) (jb : M.mem j B) :
    ∃ e Y S H B' γ j₀ g, It_end_d Z ω α T O G B e Y S H ∧
      M.MemberSubset B' Y ∧ M.IsOrdinal γ ∧ InnerModel.Ja_value_d B' γ Y ∧ Ra_acceptable_d k B' γ ∧
      Rd_entry_d z j₀ H ∧ Ra_cofinal_d Y j₀ ∧ Ra_fin_map_d k X A Y B' j₀ ∧
      Ra_level_d D V ∧ Rd_entry_d i g H ∧ Ra_cofinal_d Y g ∧
      Ra_fin_map_d k V D Y B' g ∧ Spred_s1_emb_d I V D Y B' g ∧
      ∀ N, M.TransitiveSet N → ∀ ne : Nonempty {x // M.mem x N},
        (rt_model_l N ne).Models KP → Lr_choices_d N →
        M.mem α N → M.mem T N → M.mem O N → M.mem G N → M.mem A N →
        M.mem Y N → M.mem B' N → M.mem g N ∧ M.mem B N := by
  obtain ⟨tree,models,sel,idx⟩ := stage
  haveₛ⟨e,Y,S,H,last⟩ := wf.end_l Z tree root.1
  haveₛ⟨j₀,B',γ,zj,cf,direct,sub,og,ly,accept⟩ := last.acceptable_l CM tree models root lim lx acc empty
  have branch := last.branch
  have cone := last.cone
  have my := last.model
  have ty := last.transitive
  haveₛ⟨K,U,π,F₀,r,q,C,S₀,f,w,ord,full,limit,iso,read,legs⟩ := last.data
  have ib := branch.down _ _ (tree.diagram.map_bound_l Z step.map) jb
  have za := branch.subset _ ib
  have zb := branch.down _ _ (tree.diagram.order.root_l Z empty _ za) ib
  haveₛ⟨b,Q₀,ic,mv,tv⟩ := step.source.model_l Z tree.diagram models za
  haveₛ⟨g,ig⟩ := (cone.domain i).mp ib
  have start := cone.elementary _ _ _ _ _ ig ic mv.1
  have base : Ra_level_d A X := ⟨β,lim.1,lx⟩
  have rows := pred.cone_l CM tree models root base empty branch cone my ty sub zj cf direct
  have target : Ra_level_d B' Y := ⟨γ,og,ly⟩
  haveₛ⟨_,_,node,src,co,edge,emb⟩ := rows i g ig
  obtain ⟨rfl,rfl⟩ := step.source.unique_l k node
  refine ⟨e,Y,S,H,B',γ,j₀,g,last,sub,og,ly,accept,zj,cf,direct,src,ig,co,edge,emb,?_⟩
  intro N tn ne l solve al nt on gn an yn bn
  haveₛ⟨_,inside,table⟩ := itp_predicate_l k tn ne l al on gn (branch.subset _ zb) an
  have pn := table.unique_l Z.1 pred ▸ inside
  have label ⦃s u y⦄ (su : Rd_entry_d s u q) (uy : Rd_entry_d u y f) : M.mem s P ↔ M.mem y B' := by
    have su' := (limit.projection.bound_l su).1
    haveₛ⟨v,x,vb,key,ax⟩ := (full.tags.nodes s).mp su'
    haveₛ⟨p,vp⟩ := (cone.domain v).mp vb
    haveₛ⟨_,_,src,lv,_,fin,_⟩ := rows v p vp
    have xy := (((legs v p).mp vp).2.2 x y).mpr ⟨s,key,(read _ _).mpr ⟨su',u,su,uy⟩⟩
    exact (src.tag ((src.domain _).mpr ax) key).symm.trans (fin.predicate_l Z (lv.closed_l K₀) xy)
  haveₛ⟨⟨g',gn',emb',value⟩,answer⟩ := (step.from_limit_l CM tree models tn ne l solve al nt on gn yn
    pn bn gen branch jb ord full limit iso target sub
    (fun {_} tail => pred.maps_l CM tree models root base empty tail.sub) label).resolve_left
      (sel.disjoint_l Z tree P)
  have same : g = g' := by
    apply (fn0_of_function_l k start.1.1).ext_l Z.1 (fn0_of_function_l k (emb'.bounded_l k tv ty).inject.1)
    intro x xv
    haveₛ⟨y,_,xy⟩ := start.1.1.2.2 _ xv
    haveₛ⟨s,key,sy⟩ := (((legs _ _).mp ig).2.2 x y).mp xy
    haveₛ⟨_,u,su,uy⟩ := (read _ _).mp sy
    exact ⟨y,xy,value _ _ _ _ key su uy⟩
  refine ⟨same.symm ▸ gn',answer.resolve_right ?_⟩
  intro fail
  have pair := fail.resolve_left (sel.no_pad_l Z tree P)
  exact idx.sound_l k (pair.obstruction_l CM tree models root lim lx acc)

end YesMetaZFC.SetTheory.LargeCardinal
