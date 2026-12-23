import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecurringSets
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredicateCone
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchAcceptable
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchFixed
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedHereditary

/-! # 共同对象在任意晚节点的谓词标签
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d f g P i x y b r δ A V z t H D : M.Domain}
variable {q p α β E B B' C Q T U W G T' W' O : M.Domain}

theoremₛ Itp_node_d.label_l (k : M.Models KP) (node : Itp_node_d O P i V D)
    (xv : M.mem x V) : Rd_entry_d i x P ↔ M.mem x D := by
  constructor
  · rintro ⟨p,key,pp⟩
    exact (node.tag xv key).mpr pp
  intro xd
  haveₛ⟨p,key⟩ := (kp_pair_l k).total i x
  exact ⟨p,key,(node.tag xv key).mp xd⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (last : It_end_d Z ω α T O G B e Y S H)
include last
local_alias "kp" => ZF.models_kpi_l Z
variable (sel : Itp_selected_parent_d ω α T O G R) (ordered : Itp_length_order_d O R)
    (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
    (ey : M.MemberSubset E Y) (zf : Rd_entry_d z f H) (cf : Ra_cofinal_d Y f)
    (direct : Ra_fin_map_d k X A Y E f)
include sel ordered empty pred ey zf cf direct

/-- 取任一足够晚的作用段，使 x 在其内部由 d 编号，且到末端的图固定 d+1。
于是图在 x 的整个传递容器上逐点不动，可以按原坐标读取谓词。 -/
theoremₛ Itv_common_d.label_l (other : It_branch_d α T B') (diff : B ≠ B')
    (all : Itp_delta_d R δ) (common : Itv_common_d ω T O G R δ C) (xc : M.mem x C)
    (ta : M.mem t α) :
    ∃ i g, M.mem i B ∧ M.mem t i ∧ Rd_entry_d i g H ∧ Rd_entry_d x x g ∧
      Ep_at_d O i x ∧ (Rd_entry_d i x P ↔ M.mem x E) := by
  haveₛ⟨d,V,sv,small⟩ := (common x).mp xc
  haveₛ⟨i,r,b,W,U,ib,ti,ri,hit,bi,mw,T',tw,tt,xt,q,qw,num⟩ :=
    sv.recur_l CM tree models sel root lim lx acc last.branch other diff all small ta
  haveₛ⟨g,ig⟩ := (last.cone.domain _).mp ib
  haveₛ⟨dd,fixed⟩ := hit.cone_l CM tree models sel ordered last.branch last.cone
    last.model last.transitive sv.2.2.2.1.2.1 ri ib ig
  have lev : Ra_level_d A X := ⟨β,lim.1,lx⟩
  haveₛ⟨W',D,node,lv,_,fin,_,_,_,_,sw,sy,map⟩ :=
    pred.cone_l CM tree models root lev empty last.branch last.cone last.model last.transitive
      ey zf cf direct _ _ ig
  haveₛ⟨_,family⟩ := tree.diagram.family_l Z
  have eq : W' = W := Z.1.eq_of_same_members _ _ fun y =>
    (node.domain _).trans (ep_at_read_l family bi mw.1.1)
  subst W'
  have tr : M.TransitiveSet W := by
    haveₛ⟨_,_,lw⟩ := lv
    exact ja_value_trans_l kp lw
  have xx := (map.s0_l.fixed_container_l Z sw sy tr last.transitive lv dd fixed tt tw qw num).2 _ xt
  have xw := tr _ tw _ xt
  exact ⟨i,g,ib,ti,ig,xx,(node.domain _).mp xw,
    (node.label_l k xw).trans (fin.predicate_l Z (lv.closed_l kp) xx)⟩

end YesMetaZFC.SetTheory.LargeCardinal
