import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CofinalImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCommonImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptanceImage

/-! # 可接受极限根沿整棵普通树的传播
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ f g i x y b A z D α β Q T G : M.Domain}
variable {O : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

theoremₛ It_tree_d.cofinal_map_l (xi : Rd_entry_d i b O) (src : Smem_d I b X Q)
    (lev : Ra_level_d A X) (yj : Rd_entry_d j e O) (dst : Smem_d I e Y S) (edge : It_map_d G i j f) :
    Ra_cofinal_d Y f ∧ Ra_delta_map_d k X Y f ∧ M.TransitiveSet Y := by
  have graph := tree.diagram
  haveₛ⟨_,family⟩ := graph.family_l Z
  have view x : M.mem x X ↔ Ep_at_d O i x := (ep_at_read_l family xi src.1.1).symm
  have co := tree.cofinal_image_l CM models view lev (graph.map_bound_l Z edge)
  have cf : Ra_cofinal_d Y f := by
    intro y yy
    haveₛ⟨x,z,⟨g,ig,xz⟩,_,yz⟩ := co y ⟨e,Y,S,yj,dst.1.1,yy⟩
    exact ⟨x,z,graph.map_unique_l Z ig edge ▸ xz,yz⟩
  haveₛ⟨_,_,code,ty⟩ := models j e yj
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I dst.1 code.1
  haveₛ⟨_,_,lx⟩ := lev
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) lx
  have step := graph.elementary _ _ _ _ _ _ _ _ _ edge xi yj src.1 dst.1
  have emb : Ra_delta_map_d k X Y f :=
    ⟨step.1,fun {_ φ} hd hc => smap_delta_l I Z tree.omega tx ty src dst step φ hc hd⟩
  exact ⟨cf,emb,ty⟩

/-- 共尾过渡图从源的被动层级产生目标谓词及全部可接受性判据。 -/
theoremₛ It_tree_d.acceptable_image_l (xi : Rd_entry_d i b O) (src : Smem_d I b X Q)
    (lim : M.IsLimitOrdinal β) (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
    (yj : Rd_entry_d j e O) (dst : Smem_d I e Y S) (edge : It_map_d G i j f) :
    Ra_cofinal_d Y f ∧ ∃ D γ, M.MemberSubset D Y ∧ M.IsOrdinal γ ∧ InnerModel.Ja_value_d D γ Y ∧
      Ra_acceptable_d k D γ ∧ Ra_fin_map_d k X A Y D f := by
  obtain ⟨cf,emb,ty⟩ := tree.cofinal_map_l CM models xi src ⟨β,lim.1,lx⟩ yj dst edge
  haveₛ⟨_,D,_,dy,⟨γ,og,ly⟩,_,fin⟩ := emb.passive_l Z tree.omega lim.1 lx ty cf src.1.2.1
  exact ⟨cf,D,γ,dy,og,ly,emb.acceptable_l Z fin cf lim lx og ly acc,fin⟩

variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc

theoremₛ It_tree_d.acceptable_l (yj : Rd_entry_d j e O) (dst : Smem_d I e Y S) :
    ∃ D γ, M.MemberSubset D Y ∧ M.IsOrdinal γ ∧ InnerModel.Ja_value_d D γ Y ∧ Ra_acceptable_d k D γ := by
  haveₛ⟨z,empty,_⟩ := tree.omega.1.1
  have ja := (tree.diagram.model_domain _).mpr ⟨e,yj⟩
  have zj := tree.diagram.order.root_l Z empty j ja
  haveₛ⟨f,edge⟩ := tree.diagram.map_l Z zj
  haveₛ⟨_,D,γ,dy,og,ly,good,_⟩ := tree.acceptable_image_l CM models (tree.root z empty)
    root lim lx acc yj dst edge
  exact ⟨D,γ,dy,og,ly,good⟩

end YesMetaZFC.SetTheory.LargeCardinal
