import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredicateLevel

/-! # 把供体的后继层带到真实作用边
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d γ P i x b A V z h D D' F α β E : M.Domain}
variable {E' B J L Q T U W G N ξ V' W' θ K O : M.Domain}

/-- 实际使用的行，连同供体自己的层、模型码和内部扩张子判断。 -/
structure Itc_row_d (l : M.Models KP) (ω T O R P ξ j i d L F N B : M.Domain) : Prop where
  use : Itp_use_d T R j i ξ d L F
  owner : Itp_node_d O P ξ N B
  level : ∃ γ, M.IsLimitOrdinal γ ∧ InnerModel.Ja_value_d B γ N ∧ Ra_acceptable_d l B γ
  localRow : ∃ b S H, Rd_entry_d ξ b O ∧ Smem_d (kp_pair_l l) b N S ∧
    Ep_source_d (kp_pair_l l) ω d H N S ∧ It_local_d (kp_pair_l l) ω N S d L F

/-- 供体计算的 d⁺ 层 U 同时包含真实前驱 V 的 J_d。 -/
structure Itc_floor_d (N B d θ U V D C : M.Domain) : Prop where
  above : M.mem d θ
  card : Ra_card_d θ N
  numbers : Ra_local_size_d d θ N
  level : InnerModel.Ja_value_d B θ U
  height : Ra_height_d θ U
  owner : Ra_agree_d d U N
  source : Ra_agree_d d U V
  critical : InnerModel.Ja_value_d D d C
  ordinals : Ra_height_d d C
  inside : M.mem C U

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (ordered : Itp_length_order_d O R)
include ordered
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include empty pred
local_alias "K" => ZF.models_kpi_l Z

omit sel ordered lim lx acc in
/-- 两个节点的谓词都来自根。先得到带谓词的一阶图，再取有限基部分。 -/
theoremₛ Itp_edge_d.fin_l (base : Ra_level_d A X)
    (step : Itp_edge_d k ω T O G R P i j V D W E h d L F) :
    Ra_fin_map_d k V D W E h := by
  have graph := tree.diagram
  haveₛ⟨ia,ja⟩ := graph.order.bound _ _ (graph.map_bound_l Z step.map)
  have maps := pred.maps_l CM tree models root base empty (J := α) (fun _ h => h)
  haveₛ⟨V',D',W',E',src,dst,_,_,_,_,sx,sy,emb⟩ := maps ia ja step.map
  obtain ⟨rfl,rfl⟩ := src.unique_l k step.source
  obtain ⟨rfl,rfl⟩ := dst.unique_l k step.target
  exact emb.s0_l.fin_map_l k sx sy step.action.src.transitive step.action.target

omit sel ordered in
/-- 从供体所持的整行及实际作用边得到同一个低层。 -/
theoremₛ Itp_edge_d.common_level_l (use : Itp_use_d T R j i ξ d L F)
    (step : Itp_edge_d k ω T O G R P i j V D W E h d L F) :
    ∃ N B θ U C, Itc_row_d k ω T O R P ξ j i d L F N B ∧
      Itc_floor_d N B d θ U V D C ∧ Ra_level_d D V := by
  have sj := use.1
  have graph := tree.diagram
  have ja := (graph.order.bound _ _ (graph.map_bound_l Z step.map)).2
  have xa := graph.order.ordinal.transitive _ ja _ sj.predecessor_mem
  haveₛ⟨ξ',_,b,N,S,K₁,_,_,su,_,_,xb,mn,own,src,agree,loc,_⟩ := step.owner_l Z tree models
  obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 (graph.order.ordinal.mem xa) sj su
  haveₛ⟨B,node⟩ := itp_node_l k graph.model_function xb mn P
  haveₛ⟨γ,lg,ln,good,_⟩ := node.limit_l CM tree models root lim lx acc empty pred xa
  haveₛ⟨_,crit,_⟩ := step.action.critical
  have ia := graph.order.ordinal.transitive _ ja _ step.pred.1
  haveₛ⟨a,la,lv,_⟩ := step.source.limit_l CM tree models root lim lx acc empty pred ia
  haveₛ⟨θ,U,dt,_,card,num,lu,ht,old,low,hered⟩ :=
    loc.common_l Z (crit.limit_l Z step.action.map) lg ln good own src ⟨a,la.1,lv⟩ agree
  have co := step.action.hull.cofinal_l Z tree.omega step.action.src step.action.map crit.image
  haveₛ⟨da,C,_,_,lc,hc,_⟩ := crit.critical_level_l Z tree.omega step.action.map
    step.action.target co la.1 lv
  have cv := ja_value_mem_l K da lc lv
  have ld := crit.limit_l Z step.action.map
  haveₛ⟨f,fv,inj⟩ := ja_level_number_l Z tree.omega crit.ordinal lc ld hc la.1 lv cv
  have small := src.hered_l Z ld cv (ja_value_trans_l K lc) fv inj cv (fun _ h => h)
  exact ⟨N,B,θ,U,C,⟨use,node,⟨γ,lg,ln,good⟩,b,S,K₁,xb,mn,own,loc⟩,
    ⟨dt,card,num,lu,ht,old,low,lc,hc,hered _ small⟩,a,la.1,lv⟩

end YesMetaZFC.SetTheory.LargeCardinal
