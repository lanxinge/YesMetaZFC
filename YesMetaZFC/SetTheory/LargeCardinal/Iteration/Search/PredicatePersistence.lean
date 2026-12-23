import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredicateLoss
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeightInclusion

/-! # 可比节点间的逐点固定与谓词保持
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R j d f P i x y a b A V z h D α E E' B : M.Domain}
variable {J Q T U W G V' K O C : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lev : Ra_level_d A X)
include root lev
variable (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include empty pred
local_alias "K" => ZF.models_kpi_l Z
variable (ld : M.IsLimitOrdinal d) (lc : InnerModel.Ja_value_d D d C) (ht : Ra_height_d d C)
include ld lc ht

/-- 过渡图逐点固定 d 以下的序数时，先用上一层的内部编号固定 C 中
的对象，再由截面相同推出各个标签不变。 -/
theoremₛ Itp_predicate_d.keep_l (edge : It_map_d G i j h) (present : Ep_at_d O i d)
    (fixed : ∀ y, M.mem y d → Rd_entry_d y y h)
    (ok : ¬ Itc_miss_d P D C i) : ¬ Itc_miss_d P D C j := by
  have graph := tree.diagram
  haveₛ⟨ia,ja⟩ := graph.order.bound _ _ (graph.map_bound_l Z edge)
  have maps := pred.maps_l CM tree models root lev empty (J := α) (fun _ h => h)
  haveₛ⟨V,E,W,B,src,dst,_,_,_,_,sx,sy,emb⟩ := maps ia ja edge
  haveₛ⟨_,_,_,_,tv⟩ := src.model_l Z graph models ia
  haveₛ⟨_,_,_,_,tw⟩ := dst.model_l Z graph models ja
  haveₛ⟨V',E',_,node,⟨b,ob,lv⟩,_⟩ := pred.node_l CM tree models root lev empty ia
  obtain ⟨eq,eq'⟩ := node.unique_l k src
  subst V' E'
  have lev' : Ra_level_d E V := ⟨b,ob,lv⟩
  have level : InnerModel.Ja_value_d E d C := ja_value_congr_l K ld.1 lc fun x xc =>
    (Itc_miss_d.agree_l ok _ xc).symm.trans (src.labels_l k pred x).symm
  haveₛ⟨_,cv⟩ := ht.inside_l Z ld.1 level ld.1 ob lv ((src.domain d).mpr present)
  rintro ⟨x,xc,bad⟩
  haveₛ⟨U,a,f,uc,tr,xu,ad,fc,inj⟩ := ja_earlier_number_l Z tree.omega ld lc ht xc
  have xx := (emb.s0_l.fixed_container_l Z sx sy tv tw lev' (fixed a ad)
    (fun y ya => fixed y (ld.1.transitive _ ad _ ya)) tr (tv _ cv _ uc) (tv _ cv _ fc)
    ((co_inj0_iff_l k).mpr inj)).2 x xu
  have fin := emb.s0_l.fin_map_l k sx sy tv tw
  exact bad (((dst.labels_l k pred x).symm.trans
    (fin.predicate_l Z (lev'.closed_l K) xx).symm).trans
      ((src.labels_l k pred x).trans (Itc_miss_d.agree_l ok _ xc)))

end YesMetaZFC.SetTheory.LargeCardinal
