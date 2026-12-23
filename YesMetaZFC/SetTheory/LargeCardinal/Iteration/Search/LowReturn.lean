import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.HistoryPresence

/-! # 沿实际超幂与树的过渡图回收低幂集
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e R S j d P i x y b r V n z t h D F u v α : M.Domain}
variable {μ E L Q T W G N ξ O : M.Domain}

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

omit sel ordered in
/-- 消耗已给定的实际超幂。把后继中的任意有限 L 幂子集送回所属模型。 -/
theoremₛ Itp_edge_d.subsets_l (step : Itp_edge_d k ω T O G R P i j V D W E h d L F) (sj : M.SuccessorOf j ξ)
    (xb : Rd_entry_d ξ b O) (mn : Smem_d I b N S) : Ea_subset_d ω L W N := by
  haveₛ⟨_,_,_,_,_,_,_,_,sr,_,_,rb,m,owner,source,agree,loc,_,next⟩ := step.owner_l Z tree models
  have ja := (tree.diagram.order.bound _ _ (tree.diagram.map_bound_l Z step.map)).2
  obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1
    ((tree.diagram.order.ordinal.mem ja).mem sj.predecessor_mem) sj sr
  obtain rfl := tree.diagram.model_function.2 _ _ _ xb rb
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I mn.1 m.1
  exact loc.subsets_l CM source owner agree next

/-- 对于已有命中点 μ，从命中行之后的任何站出发，旧图都固定有限 μ 列。
若某集合的像只含这些列，那么这个像就是原集合。 -/
theoremₛ Itp_reach_d.pull_l (hit : Itp_reach_d ω T O G R r μ)
    (rj : M.mem r j) (edge : It_map_d G j u h) (xy : Rd_entry_d x y h)
    (nw : M.mem n ω) (low : Eg_arity_d μ n y) : x = y := by
  have graph := tree.diagram
  obtain ⟨ja,ua⟩ := graph.order.bound _ _ (graph.map_bound_l Z edge)
  haveₛ⟨b,jb⟩ := (graph.model_domain j).mp ja
  haveₛ⟨e,ue⟩ := (graph.model_domain u).mp ua
  haveₛ⟨V,S,_,mv,src⟩ := (tree.sources _ _ jb).mem_l Z (models _ _ jb)
  haveₛ⟨W,Q,mw,tw⟩ := models _ _ ue
  have step := graph.elementary _ _ _ _ _ _ _ _ _ edge jb ue mv.1 mw.1
  have map : Ra_delta_map_d k V W h := ⟨step.1,fun {_ φ} hd hc =>
    smap_delta_l I Z tree.omega src.transitive tw mv mw step φ hc hd⟩
  have cl := src.theory.rud_l Z tree.omega src.transitive mv
  have fix t (ty : M.mem t y) :=
    map.fixed_tuple_l Z tree.omega src.transitive cl src.omega_mem
      (fun z zm => (hit.lower_l CM tree models zm).fixed_l CM tree models sel (ordered.strict_l Z tree) rj edge)
      nw (low t ty)
  apply Z.1.eq_of_same_members
  intro t
  constructor
  · intro tx
    haveₛ⟨v,_,tv⟩ := map.inject.1.2.2 _ (src.transitive _ (map.inject.1.input_mem_of_pairMember xy) _ tx)
    have vy := (step.member_l I Z tree.omega mv mw tv xy).mp tx
    exact (map.inject.2 _ _ _ tv (fix v vy)).symm ▸ vy
  · intro ty
    exact (step.member_l I Z tree.omega mv mw (fix _ ty) xy).mpr ty

end YesMetaZFC.SetTheory.LargeCardinal
