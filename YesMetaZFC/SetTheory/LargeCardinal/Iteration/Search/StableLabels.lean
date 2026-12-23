import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecurringPredicate

/-! # 晚站中的遗传大小稳定与树边上的谓词一致性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d f P i x y b r δ A V z h D p u : M.Domain}
variable {α β E B B' J Q T U W G T' O : M.Domain}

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
variable (branch : It_branch_d α T B) (other : It_branch_d α T B') (diff : B ≠ B')
    (all : Itp_delta_d R δ) (sv : Itv_stable_d ω T O G R δ d V)
    (first : Itv_origin_d ω T O G R d r) (small : Ra_hered_d d V x)
include branch other diff all sv first small

/-- 在任何晚于命中行的站都能用同一个界。先沿指定枝往后取，
再把传递包络和编号一起沿时间往回送。 -/
theoremₛ Itv_stable_d.persistent_l (ri : M.mem r i) (bi : Rd_entry_d i b O)
    (key : KPair_d M b W S) : Ra_hered_d d W x := by
  have ia := (tree.diagram.model_domain _).mpr ⟨b,bi⟩
  haveₛ⟨u,_,_,_,_,_,iu,_,_,bu,model,low⟩ :=
    sv.recur_l CM tree models sel root lim lx acc branch other diff all small ia
  have od := sv.2.2.2.1.2.1
  exact first.1.hered_back_l CM tree models sel root lim lx acc ordered od
    (od.transitive _ sv.2.2.1) (.inr ri) iu bi key bu model.1.1 low

variable (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include empty pred

/-- 命中行之后，只要两个节点在树上可比，二者对同一对象的谓词判定就相同。
此处并未将时间相邻的站当作树上相邻。 -/
theoremₛ Itv_stable_d.label_edge_l (ri : M.mem r i) (ij : Rd_entry_d i j T) :
    Rd_entry_d i x P ↔ Rd_entry_d j x P := by
  have graph := tree.diagram
  haveₛ⟨ia,ja⟩ := graph.order.bound _ _ ij
  haveₛ⟨h,edge⟩ := graph.map_l Z ij
  have rootLev : Ra_level_d A X := ⟨β,lim.1,lx⟩
  have maps := pred.maps_l CM tree models root rootLev empty (J := α) (fun _ h => h)
  haveₛ⟨U,D,W,E,src,dst,_,_,_,_,sx,sy,emb⟩ := maps ia ja edge
  haveₛ⟨b,S,bi,mv,tu⟩ := src.model_l Z graph models ia
  haveₛ⟨_,_,_,_,tw⟩ := dst.model_l Z graph models ja
  haveₛ⟨T',tt,tr,xt,f,fu,inj⟩ :=
    sv.persistent_l CM tree models sel ordered root lim lx acc branch other diff all first small ri bi mv.1.1
  haveₛ⟨_,_,_,node,lv,_⟩ := pred.node_l CM tree models root rootLev empty ia
  obtain ⟨rfl,rfl⟩ := node.unique_l k src
  have dd := first.1.fixed_l CM tree models sel (ordered.strict_l Z tree) ri edge
  have fix y (yd : M.mem y d) := (first.1.lower_l CM tree models yd).fixed_l CM tree models sel (ordered.strict_l Z tree) ri edge
  have xx := (emb.s0_l.fixed_container_l Z sx sy tu tw lv dd fix tr tt fu inj).2 x xt
  have fin := emb.s0_l.fin_map_l k sx sy tu tw
  exact (src.label_l k (tu _ tt _ xt)).trans ((fin.predicate_l Z (lv.closed_l (ZF.models_kpi_l Z)) xx).trans
    (dst.label_l k (fin.inject.1.output_mem_of_pairMember xx)).symm)

end YesMetaZFC.SetTheory.LargeCardinal
