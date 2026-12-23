import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.System
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredicateCone

/-! # 从共尾分支得到次数计算的直极限
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f g P i x y a b A V z t h H D : M.Domain}
variable {q p u v w α m E B Q T W G O C : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e) (root : Smem_d I c X Q)
    (lev : Ra_level_d A X) (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
    (branch : It_branch_d α T B) (cone : It_cone_d I ω B O G e Y S H)
    (my : Smem_d I e Y S) (ty : M.TransitiveSet Y)
include CM tree models root lev empty pred branch cone my ty

/-- 从整枝的实际坍塌读出带谓词的直极限。若新元素的代表早于指定站，
先沿枝把代表送到指定站，再取该站的恒等箭头。 -/
theoremₛ It_cone_d.degree_l (target : Ra_level_d E Y) (ey : M.MemberSubset E Y)
    (zf : Rd_entry_d z f H) (cf : Ra_cofinal_d Y f) (direct : Ra_fin_map_d k X A Y E f) :
    Ild_limit_d k G H P Y E ∧ ∃ D, Ra_cut_d A X D ∧ Ild_leg_d H P z X D f := by
  have graph := tree.diagram
  have rows := pred.cone_l CM tree models root lev empty branch cone my ty ey zf cf direct
  have maps := pred.maps_l CM tree models root lev empty branch.subset
  have node {i g} (ig : Rd_entry_d i g H) :
      ∃ V D, Ild_leg_d H P i V D g ∧ Itp_node_d O P i V D ∧
        Ra_level_d D V ∧ Spred_s1_emb_d I V D Y E g := by
    haveₛ⟨V,D,src,lv,_,_,emb⟩ := rows _ _ ig
    haveₛ⟨_,_,_,_,_,_,m⟩ := id emb
    refine ⟨V,D,⟨ig,m.inject.1.2.1,?_⟩,src,lv,emb⟩
    intro x
    constructor
    · intro xd
      haveₛ⟨u,tag⟩ := I.total i x
      exact ⟨src.sub _ xd,u,tag,(src.tag (src.sub _ xd) tag).mp xd⟩
    rintro ⟨xv,u,tag,up⟩
    exact (src.tag xv tag).mpr up
  have data {i g V D} (leg : Ild_leg_d H P i V D g) :
      Itp_node_d O P i V D ∧ Ra_level_d D V ∧ Spred_s1_emb_d I V D Y E g := by
    haveₛ⟨_,_,same,rest⟩ := node leg.1
    obtain ⟨rfl,rfl⟩ := leg.unique_l Z.1 same
    exact rest
  have index {i g} (ig : Rd_entry_d i g H) := (cone.domain i).mpr ⟨g,ig⟩
  haveₛ⟨V,D,leg,_,_,_,_,_,_,sx,sy,m⟩ := node zf
  have eq := Z.1.eq_of_same_members V X fun x => (leg.2.1 x).trans (direct.inject.1.2.1 x).symm
  subst V
  have cut : Ra_cut_d A X D := by
    refine ra_cut_iff_l.mpr fun x => ?_
    have same (xx : M.mem x X) : M.mem x D ↔ M.mem x A := by
      haveₛ⟨y,_,xy⟩ := m.inject.1.2.2 _ xx
      exact ((m.s0_l I).pred_l k sx sy xy).trans
        (direct.predicate_l Z (lev.closed_l (ZF.models_kpi_l Z)) xy).symm
    exact ⟨fun h => ⟨sx.2.1 _ h,(same (sx.2.1 _ h)).mp h⟩,fun h => (same h.1).mpr h.2⟩
  refine ⟨⟨target,fun {_ _ _ _} h => (data h).2,?_,?_⟩,D,cut,leg⟩
  · intro i V D g w W C q j start dest ij
    have step := maps.step_l k (index start.1) (index dest.1) ij (data start).1 (data dest).1
    refine ⟨step,?_⟩
    haveₛ⟨_,_,_,_,_,_,src⟩ := (data start).2.2
    haveₛ⟨_,_,_,_,_,_,m⟩ := (data dest).2.2
    haveₛ⟨_,_,_,_,_,_,arrow⟩ := step
    refine ⟨fn0_of_function_l k src.inject.1,fun a av => ?_⟩
    haveₛ⟨b,bw,ab⟩ := arrow.inject.1.2.2 _ av
    haveₛ⟨u,uu,bu⟩ := m.inject.1.2.2 _ bw
    exact ⟨b,bw,u,uu,ab,bu,cone.commute _ _ _ _ _ ij start.1 dest.1 _ _ _ ab bu⟩
  intro i V D g start y yy
  have ib := index start.1
  haveₛ⟨t,h,u,th,uy⟩ := cone.cover y yy
  have tb := index th
  have later : ∃ w q x, Rd_entry_d w q H ∧ Rd_entry_d i w T ∧ Rd_entry_d x y q := by
    rcases branch.chain _ _ ib tb with it | ti
    · exact ⟨t,h,u,th,it,uy⟩
    haveₛ⟨j,tj⟩ := graph.map_l Z ti
    haveₛ⟨W,C,_,dest,_,_,_,_,_,_,_,m⟩ := node th
    haveₛ⟨_,_,_,_,_,_,step⟩ := maps.step_l k tb ib tj dest (data start).1
    haveₛ⟨v,vv,uv⟩ := step.inject.1.2.2 _ (m.inject.1.input_mem_of_pairMember uy)
    haveₛ⟨_,_,_,_,_,_,fm⟩ := (data start).2.2
    haveₛ⟨p,_,vp⟩ := fm.inject.1.2.2 _ vv
    have same := m.inject.1.1.2 _ _ _ (cone.commute _ _ _ _ _ tj th start.1 _ _ _ uv vp) uy
    exact ⟨i,g,v,start.1,graph.order.refl _ (branch.subset _ ib),same ▸ vp⟩
  haveₛ⟨w,q,x,wq,iw,xy⟩ := later
  haveₛ⟨W,C,end',_⟩ := node wq
  haveₛ⟨j,ij⟩ := graph.map_l Z iw
  exact ⟨w,W,C,q,j,x,end',ij,xy⟩

end YesMetaZFC.SetTheory.LargeCardinal
