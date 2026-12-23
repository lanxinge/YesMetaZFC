import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Predicate
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.AcceptableTree
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CofinalCone
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceFactor
open scoped YesMetaZFC.Tactic.Slim

/-! # 由根谓词自动恢复任意两站间的带谓词初等性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j f g P i x a b A V z h D u v α β : M.Domain}
variable {E J Q s T c' U W G O : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lev : Ra_level_d A X)
    (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include root lev empty pred

theoremₛ Itp_predicate_d.node_l (ia : M.mem i α) :
    ∃ V D f, Itp_node_d O P i V D ∧ Ra_level_d D V ∧ It_map_d G z i f ∧
      Ra_cofinal_d V f ∧ Ra_fin_map_d k X A V D f := by
  have graph := tree.diagram
  have zi := graph.order.root_l Z empty i ia
  have zc := tree.root z empty
  haveₛ⟨f,edge⟩ := graph.map_l Z zi
  haveₛ⟨b,ib⟩ := (graph.model_domain i).mp ia
  haveₛ⟨V,S,mv,_⟩ := models _ _ ib
  obtain ⟨co,map,tv⟩ := tree.cofinal_map_l CM models zc root lev ib mv edge
  haveₛ⟨β,ob,lx⟩ := lev
  haveₛ⟨_,D,_,dv,level,_,fin⟩ := map.passive_l Z tree.omega ob lx tv co root.1.2.1
  haveₛ⟨_,node⟩ := itp_node_l k graph.model_function ib mv P
  haveₛ⟨_,family⟩ := graph.family_l Z
  refine ⟨V,D,f,⟨node.domain,node.relation,dv,?_⟩,level,edge,co,fin⟩
  intro x s xv tag
  rw [pred.read ia tag ((node.domain _).mp xv),fin.trace_iff_l Z (ja_value_closed_l K₀ ob lx) co dv]
  constructor
  · rintro ⟨u,v,sub,uv,xv⟩
    have ux := fin.inject.1.input_mem_of_pairMember uv
    have vv := fin.inject.1.output_mem_of_pairMember uv
    exact ⟨u,v,(ep_at_read_l family zc root.1.1).mpr ux,(node.domain _).mp vv,sub,⟨f,edge,uv⟩,xv⟩
  · rintro ⟨u,v,_,_,sub,⟨g,zg,uv⟩,xv⟩
    exact ⟨u,v,sub,graph.map_unique_l Z zg edge ▸ uv,xv⟩

/-- 两端都从同一个根读取截面。对根处的截面作两次搬运，
由共尾性知其并就是直接从根搬运的谓词。 -/
theoremₛ Itp_predicate_d.maps_l (sub : M.MemberSubset J α) : Itp_maps_d k J O G P := by
  intro i j h ii jj ij
  haveₛ⟨V,D,f,src,lv,zf,_,first⟩ := pred.node_l CM tree models root lev empty (sub _ ii)
  haveₛ⟨W,E,g,dst,lw,zg,co,direct⟩ := pred.node_l CM tree models root lev empty (sub _ jj)
  haveₛ⟨b,U,ib,mv,_⟩ := src.model_l Z tree.diagram models (sub _ ii)
  haveₛ⟨e,S,je,mw,_⟩ := dst.model_l Z tree.diagram models (sub _ jj)
  obtain ⟨cf,move,tw⟩ := tree.cofinal_map_l CM models ib mv lv je mw ij
  have fin := direct.factor_l Z (lev.closed_l K₀) co dst.sub tw first move
    (fun {_ _ _} => tree.diagram.comp _ _ _ _ _ _ zf ij zg _ _ _)
  haveₛ⟨a,R,md⟩ := spred_exists_l I Z mv.1.2.1 src.sub
  haveₛ⟨c',S',me⟩ := spred_exists_l I Z mw.1.2.1 dst.sub
  exact ⟨V,D,W,E,src,dst,a,R,c',S',md,me,fin.sigma1_l Z lv (lv.closed_l K₀) tw cf md me⟩

end YesMetaZFC.SetTheory.LargeCardinal
