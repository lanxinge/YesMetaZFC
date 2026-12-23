import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CofinalImage
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # 从任意 Jensen 节点到整枝末模型的共尾性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S f g P i x y a b V z t h H D u w : M.Domain}
variable {α B Q T c' U G R' O : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
theoremₛ Itp_node_d.model_l (graph : It_diagram_d I ω α T O G)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
    (ia : M.mem i α) (src : Itp_node_d O P i V D) :
    ∃ b Q, Rd_entry_d i b O ∧ Smem_d I b V Q ∧ M.TransitiveSet V := by
  haveₛ⟨b,ib'⟩ := (graph.model_domain _).mp ia
  haveₛ⟨X,Q,mx,tx⟩ := models i b ib'
  haveₛ⟨_,family⟩ := graph.family_l Z
  obtain rfl := Z.1.eq_of_same_members V X fun x =>
    (src.domain _).trans (ep_at_read_l family ib' mx.1.1)
  exact ⟨b,Q,ib',mx,tx⟩
end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (src : Itp_node_d O P i V D) (lev : Ra_level_d D V)
    (branch : It_branch_d α T B) (cone : It_cone_d I ω B O G e Y S H)
    (my : Smem_d I e Y S) (ig : Rd_entry_d i g H)
include src lev branch cone my ig

omit src in
/-- 共尾性传到枝的实际坍塌图。若代表落在起点以前，先送到起点。 -/
theoremₛ It_cone_d.cofinal_l (ib' : Rd_entry_d i b O) (mx : Smem_d I b V Q) : Ra_cofinal_d Y g := by
  have graph := tree.diagram
  have ib := (cone.domain _).mpr ⟨g,ig⟩
  haveₛ⟨_,family⟩ := graph.family_l Z
  have root := cone.elementary _ _ _ _ _ ig ib' mx.1
  intro y yy
  haveₛ⟨u,f,x,uf,xy⟩ := cone.cover _ yy
  have ub := (cone.domain _).mpr ⟨f,uf⟩
  haveₛ⟨c',uc⟩ := (graph.model_domain _).mp (branch.subset _ ub)
  haveₛ⟨U,R',mu,_⟩ := models u c' uc
  have next := cone.elementary _ _ _ _ _ uf uc mu.1
  have xu := next.1.1.input_mem_of_pairMember xy
  rcases branch.chain _ _ ib ub with iu | ui
  · have co := tree.cofinal_image_l CM models (fun x => (ep_at_read_l family ib' mx.1.1).symm) lev iu
    haveₛ⟨a,z,⟨h,ih,az⟩,_,xz⟩ := co x ⟨c',U,R',uc,mu.1.1,xu⟩
    have zu := (graph.elementary _ _ _ _ _ _ _ _ _ ih ib' uc mx.1 mu.1).1.1.output_mem_of_pairMember az
    haveₛ⟨t,_,zt⟩ := next.1.1.2.2 _ zu
    exact ⟨a,t,cone.commute _ _ _ _ _ ih ig uf _ _ _ az zt,
      (next.member_l I Z tree.omega mu my xy zt).mp xz⟩
  haveₛ⟨h,uh⟩ := graph.map_l Z ui
  haveₛ⟨z,zv,xz⟩ := (graph.elementary _ _ _ _ _ _ _ _ _ uh uc ib' mu.1 mx.1).1.1.2.2 x xu
  haveₛ⟨w,_,zw⟩ := root.1.1.2.2 z zv
  obtain rfl := next.1.1.1.2 _ _ _ xy (cone.commute _ _ _ _ _ uh uf ig _ _ _ xz zw)
  haveₛ⟨_,_,lv⟩ := lev
  haveₛ⟨a,av,_,za⟩ := ja_transitive_enclosure_l Z lv zv
  haveₛ⟨t,_,at'⟩ := root.1.1.2.2 a av
  exact ⟨a,t,at',(root.member_l I Z tree.omega mx my zw at').mp za⟩

theoremₛ It_cone_d.level_l (ty : M.TransitiveSet Y) (image : Rd_entry_d D Q g) :
    Ra_level_d Q Y ∧ Spred_s1_emb_d I V D Y Q g := by
  have ib := (cone.domain _).mpr ⟨g,ig⟩
  haveₛ⟨b,U,ib',mx,tx⟩ := src.model_l Z tree.diagram models (branch.subset _ ib)
  have root := cone.elementary _ _ _ _ _ ig ib' mx.1
  have map : Ra_delta_map_d k V Y g :=
    ⟨root.1,fun {_ φ} hd hc => smap_delta_l I Z tree.omega tx ty mx my root φ hc hd⟩
  have co := cone.cofinal_l CM tree models lev branch my ig ib' mx
  haveₛ⟨_,oa,lx⟩ := lev
  exact map.level_l Z image oa lx ty co tree.omega

end YesMetaZFC.SetTheory.LargeCardinal
