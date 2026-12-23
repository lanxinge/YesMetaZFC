import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentHeight
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.LargestCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSingularLimit
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedTree

/-! # 整层超幂下降时的根基数与测度图
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d γ f P i a b r δ A V n z t h : M.Domain}
variable {H D F q p u α β η μ B J L Q T U G N ξ Q' Y' H' U' : M.Domain}
variable {A' S₀ S' π κ θ T₀ K O C R₀ : M.Domain}

/-- 若前驱含有测度图而超幂失败，最大基数的内部共尾度决定临界点。
前驱的临界点和最大基数分别是根中两个唯一确定的序数的像。 -/
structure Itq_top_d (l : M.Models KP) (ω β X G z i V d θ L F : M.Domain) : Prop where
  countable : M.IsCofinality (kp_pair_l l) ω β
  root : ¬ Sc_power_d X
  source : ¬ Sc_power_d V
  singular : ∃ r κ μ j, Ra_largest_d κ X ∧ Ra_largest_d μ V ∧
    M.mem ω r ∧ M.mem r κ ∧ M.mem θ μ ∧ Ra_cf_d r κ X ∧ Ra_cf_d d μ V ∧
    It_map_d G z i j ∧ Rd_entry_d κ μ j ∧ Rd_entry_d r d j ∧
    (∀ t, M.mem t κ → ∃ u, M.mem t u ∧ M.mem u κ ∧ Ra_card_d u X) ∧
    (∀ t, M.mem t μ → ∃ u, M.mem t u ∧ M.mem u μ ∧ Ra_card_d u V) ∧
    ∃ n a D U h, M.mem n ω ∧ Co_inj0_d n L a ∧ Rd_entry_d a U F ∧
      Ep_space_d d n D ∧ M.mem h V ∧ Eb_unbounded_d D μ U h

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
/-- 从已呈示的树节点直接在任意已有的无限序数上读取源公理。 -/
theoremₛ It_source_d.ordinal_l (ready : It_source_d Z ω c) (literal : It_mem_d I c)
    (model : Smem_d I c X R) (ld : M.IsLimitOrdinal d) (dx : M.mem d X) :
    ∃ K, Ep_source_d I ω d K X R := by
  haveₛ⟨_,_,_,code,source⟩ := ready.mem_l Z literal
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I model.1 code.1
  exact source.rebase_l dx (ready.omega.subset_limitOrdinal k ld)
    (sc_ordinal_small_l Z ready.omega source.transitive model source.theory dx ld.1)

end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (stage : Itq_tree_d Z ω c z A α T O G R P)
    (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include stage root lim lx acc

/-- 整层超幂若有下降列，则前驱不含测度图，或者根与前驱都缺少幂集且层号可数共尾。
第一种情形必严格回跳。第二种情形在两个模型中均给出奇异的最大基数及其内部共尾度。 -/
theoremₛ Itq_tree_d.obstruction_l (xa : Rd_entry_d ξ a O) (own : Smem_d I a N S')
    (node : Itp_node_d O P ξ N B) (ib : Rd_entry_d i b O) (mv : Smem_d I b V S)
    (src : Itp_node_d O P i V D) (parent : Itp_parent_d ω T O G R ξ d i)
    (loc : It_local_d I ω N S' d L F) (ld : M.IsLimitOrdinal d)
    (inside : M.mem L N) (row : Eg_record_d k ω B L d F Y) (large : ¬ Ra_number_d d N L)
    (floor : Eg_floor_d D B N d η V θ H) (agree : Ea_agree_d ω d N V)
    (base : Ew_source_d k ω d L V F)
    (sys : Ep_system_d I ω d L V S F J U H' A' p T₀ R₀)
    (built : Di_limit_d A' p T₀ R₀ q C S₀) (model : Smdl_d I e C S₀)
    (fn : Fn0_d ω C f) (desc : Wf_desc_d S₀ f) :
    (M.mem i ξ ∧ ¬ M.mem F V) ∨
      Itq_top_d k ω β X G z i V d θ L F := by
  by_cases fv : M.mem F V
  · have tree := stage.stage.tree
    have graph := tree.diagram
    have models := stage.stage.models
    have hw := tree.omega
    have ia := (graph.model_domain _).mpr ⟨b,ib⟩
    haveₛ⟨γ,lg,ln,accept,_⟩ := node.limit_l CM tree models root lim lx acc stage.zero stage.labels
      ((graph.model_domain _).mpr ⟨a,xa⟩)
    haveₛ⟨δ,le,lv,av,cf⟩ := src.limit_l CM tree models root lim lx acc stage.zero stage.labels ia
    haveₛ⟨_,source⟩ := (tree.sources _ _ ib).ordinal_l Z (models _ _ ib) mv ld
      (floor.agree.sub _ floor.agree.index)
    haveₛ⟨_,owner⟩ := (tree.sources _ _ xa).ordinal_l Z (models _ _ xa) own ld
      (floor.low.sub _ floor.low.index)
    have elem := sys.toEp_graph_d.elementary_l Z source base.measures base.coherent
    have no (power : Sc_power_d V) : False := by
      have wf := loc.level_wf_l Z (ZFC.dc_l I CM hw) source owner le lv lg ln power fv agree
        sys built model elem
      exact wf_no_desc_l Z hw wf fn desc
    haveₛ⟨j,edge⟩ := graph.map_l Z (graph.order.root_l Z stage.zero _ ia)
    have leg := graph.elementary _ _ _ _ _ _ _ _ _ edge (tree.root _ stage.zero) ib root.1 mv.1
    have back : ¬ Sc_power_d X := fun power => no
      ((sc_power_iff_l Z hw (ja_value_trans_l (ZF.models_kpi_l Z) lx) source.transitive root mv leg).mp power)
    haveₛ⟨κ,top⟩ := (ja_power_or_largest_l Z hw lim lx acc).resolve_left back
    haveₛ⟨μ,high⟩ := (ja_power_or_largest_l Z hw le lv av).resolve_left no
    have branch := owner.level_branch_l Z lg ln
    have dc := ZFC.dc_l I CM hw
    haveₛ⟨low,_⟩ := loc.descent_height_l Z source owner dc le lv branch fv agree sys built fn desc
    haveₛ⟨_,wd,_,Y',π,idx,_⟩ := floor.edge_l Z hw lg.1 ln accept inside row large
    haveₛ⟨_,sub⟩ := floor.largest_l Z hw idx.length (base.measures.length_l Z source fv) large high
    have dm := sub _ floor.above
    have wm := high.1.2.1.transitive _ dm _ wd
    have unb := loc.unbounded_l Z source owner dc le lv av high wd dm branch fv agree sys built
      model elem fn desc
    haveₛ⟨n,u,Q',U',h,nw,key,au,sp,hv,big⟩ := id unb
    have cf' := big.cofinality_l Z source le.1 lv floor.limit.1 floor.source floor.agree idx
      base.measures high.1.1 (high.1.limit_l Z hw le.1 lv wm) nw key au sp hv
    have tm := floor.above_successor_l Z hw ld sub cf'
    haveₛ⟨co,map,tv⟩ := tree.cofinal_map_l CM models (tree.root _ stage.zero) root ⟨β,lim.1,lx⟩ ib mv edge
    have km := top.image_l Z lim.1 lx tv map co hw high
    have tx := ja_value_trans_l (ZF.models_kpi_l Z) lx
    haveₛ⟨r,rk,early,rd⟩ := cf'.preimage_l Z map co tx km dm
    haveₛ⟨_,_,_,src',root'⟩ := (tree.sources _ _ (tree.root _ stage.zero)).mem_l Z
      (models _ _ (tree.root _ stage.zero))
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I root.1 src'.1
    have wr : M.mem ω r := by
      transferₛ from wd via map.delta using [map.omega_l k Z hw root'.omega_mem,rd]
        reading Formula.satisfies_mem_iff
    have wk := top.1.2.1.transitive _ rk _ wr
    exact .inr ⟨(cf ω).mpr low,back,no,r,κ,μ,j,top,high,wr,rk,tm,early,cf',edge,km,rd,
      early.limit_cardinals_l Z hw lim.1 lx acc wk top.1 rk,
      cf'.limit_cardinals_l Z hw le.1 lv av wm high.1 dm,unb⟩
  left
  refine ⟨?_,fv⟩
  rcases parent.1 with rfl | earlier
  · obtain ⟨rfl,rfl⟩ := src.unique_l k node
    exact (fv loc.2.2.2.1).elim
  exact earlier.1

end YesMetaZFC.SetTheory.LargeCardinal
