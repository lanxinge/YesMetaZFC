import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.FirstMovement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage

/-! # 树上复合图的成员共尾性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d f g P i x y a b A V z t h D F : M.Domain}
variable {u α E J L Q T U W G O : M.Domain}

/-- 后节点的每个值都落在某个起点元素的传递像内。 -/
set_predicate Itp_cofinal_d / itp_cofinal_m (O G i j) in M :=
  ⟪∀ y, Ep_at_d(O,j,y) → ∃ x z, It_arrow_d(G,i,j,x,z) ∧
    Formula.satisfies_isTransitive_iff(z) ∧ y ∈ z⟫

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (graph : It_diagram_d I ω α T O G)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include graph models
variable (hw : M.IsOmega ω)
include hw

/-- 传递界可以通过任意已知的过渡箭头送到后站。 -/
theoremₛ Itp_cofinal_d.push_l (co : Itp_cofinal_d O G i u) (xu : Ep_at_d O u x)
    (xy : It_arrow_d G u j x y) :
    ∃ a b, It_arrow_d G i j a b ∧ M.TransitiveSet b ∧ M.mem y b := by
  haveₛ⟨a,z,⟨f,iu,az⟩,tz,xz⟩ := co x xu
  haveₛ⟨g,uj,xy⟩ := xy
  have order := graph.order
  have prev := graph.map_bound_l Z iu
  have edge := graph.map_bound_l Z uj
  haveₛ⟨ua,ja⟩ := order.bound _ _ edge
  haveₛ⟨h,ij⟩ := graph.map_l Z (order.trans _ _ _ prev edge)
  haveₛ⟨c,ic⟩ := (graph.model_domain _).mp (order.bound _ _ prev).1
  haveₛ⟨d,ud⟩ := (graph.model_domain _).mp ua
  haveₛ⟨e,je⟩ := (graph.model_domain _).mp ja
  haveₛ⟨V,Q,mv⟩ := graph.models _ _ ic
  haveₛ⟨U,R,mu,tu⟩ := models _ _ ud
  haveₛ⟨W,S,mw,tw⟩ := models _ _ je
  have zu := (graph.elementary _ _ _ _ _ _ _ _ _ iu ic ud mv mu.1).1.1.output_mem_of_pairMember az
  have step := graph.elementary _ _ _ _ _ _ _ _ _ uj ud je mu.1 mw.1
  have map : Ra_delta_map_d k U W g :=
    ⟨step.1,fun {_ φ} hd hc => smap_delta_l I Z hw tu tw mu mw step φ hc hd⟩
  haveₛ⟨b,_,zb⟩ := step.1.1.2.2 z zu
  refine ⟨a,b,⟨h,ij,graph.comp _ _ _ _ _ _ iu uj ij _ _ _ az zb⟩,?_,?_⟩
  · transferₛ from tz via map.delta using [zb] reading Formula.satisfies_isTransitive_iff
  · transferₛ from xz via map.delta using [xy,zb] reading Formula.satisfies_mem_iff

end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

/-- 沿树序作内部强归纳。超幂后继多用一次传递性，
把包含新值的代表界再包含在同一个旧像内。 -/
theoremₛ It_tree_d.cofinal_image_l (src : ∀ x, M.mem x V ↔ Ep_at_d O i x)
    (lev : Ra_level_d D V) (ij : Rd_entry_d i j T) : Itp_cofinal_d O G i j := by
  have graph := tree.diagram
  have order := graph.order
  obtain ⟨ia,ja⟩ := order.bound _ _ ij
  haveₛ⟨J,start,_,between,above⟩ := order.above_l k ia
  letₛ A := ⟪u ∈ J | ¬ Itp_cofinal_d(O,G,i,u)⟫ with bad
  apply Classical.byContradiction
  intro no
  haveₛ⟨t,ta,min⟩ := KP.mem_minimal_exists_d k (set := A) ⟨j,(bad j).mpr ⟨(above _).mpr ij,no⟩⟩
  obtain ⟨tj,miss⟩ := (bad _).mp ta
  have prior u (uj : M.mem u J) (ut : M.mem u t) : Itp_cofinal_d O G i u :=
    Classical.byContradiction fun fail => min _ ((bad _).mpr ⟨uj,fail⟩) ut
  have it := (above _).mp tj
  apply miss
  intro y yt
  rcases order.forward _ _ it with eq | lt
  · subst t
    haveₛ⟨_,_,lv⟩ := lev
    haveₛ⟨z,zv,tz,yz⟩ := ja_transitive_enclosure_l Z lv ((src y).mpr yt)
    haveₛ⟨f,ii⟩ := graph.map_l Z it
    exact ⟨z,z,⟨f,ii,graph.identity_at_l Z ii ((src _).mp zv)⟩,tz,yz⟩
  rcases tree.growth_l CM models D start between tj it lt with cover | ⟨u,X,Q,W,E,h,d,L,F,uj,_,step⟩
  · haveₛ⟨u,x,uj,ut,_,xu,xy⟩ := cover _ yt
    exact (prior _ uj ut).push_l Z graph models tree.omega xu xy
  · have e := step.action
    haveₛ⟨_,crit,_⟩ := e.critical
    have cf := e.hull.cofinal_l Z tree.omega e.src e.map crit.image
    haveₛ⟨x,z,xz,yz⟩ := cf y ((step.target.domain _).mpr yt)
    have xu := (step.source.domain x).mp (e.map.inject.1.input_mem_of_pairMember xz)
    haveₛ⟨a,b,arrow,tb,zb⟩ := (prior u uj step.pred.1).push_l Z graph models tree.omega xu ⟨h,step.map,xz⟩
    exact ⟨a,b,arrow,tb,tb _ zb _ yz⟩

end YesMetaZFC.SetTheory.LargeCardinal
