import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CommonSuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.LaterCardinal

/-! # 所有足够晚的站都有同一个后继层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S d γ f P i x a b r δ A V z h H D α : M.Domain}
variable {β η μ B B' C J Q T U W G T' W' θ O K : M.Domain}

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
variable (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include empty pred

omit sel ordered in
/-- 按统一标签表读取的就是由根传来的可接受谓词。 -/
theoremₛ Itp_predicate_d.acceptable_l (bi : Rd_entry_d i b O) (key : KPair_d M b W S) :
    ∃ D γ, Itp_node_d O P i W D ∧ M.IsOrdinal γ ∧ InnerModel.Ja_value_d D γ W ∧
      Ra_acceptable_d k D γ := by
  have ia := (tree.diagram.model_domain _).mpr ⟨b,bi⟩
  have base : Ra_level_d A X := ⟨β,lim.1,lx⟩
  haveₛ⟨W',D,h,node,⟨γ,og,lw⟩,edge,co,fin⟩ := pred.node_l CM tree models root base empty ia
  haveₛ⟨a,U,ia',mw,_⟩ := node.model_l Z tree.diagram models ia
  obtain rfl := tree.diagram.model_function.2 _ _ _ ia' bi
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M mw.1.1 key
  haveₛ⟨_,map,_⟩ := tree.cofinal_map_l CM models (tree.root _ empty) root base bi mw edge
  exact ⟨D,γ,node,og,lw,map.acceptable_l Z fin co lim lx og lw acc⟩

variable (branch : It_branch_d α T B) (other : It_branch_d α T B') (diff : B ≠ B')
    (all : Itp_delta_d R δ)
include branch other diff all
local_alias "K" => ZF.models_kpi_l Z

/-- 一旦命中更高的稳定点，所有晚站算出的 d 的后继都等于 θ，
而且用本站的真实谓词计算的 Jθ 逐集合等于共同的 H。 -/
theoremₛ Itv_stable_d.same_level_l (sv : Itv_stable_d ω T O G R δ d V)
    (sm : Itv_stable_d ω T O G R δ μ U) (dm : M.mem d μ)
    (hit : Itp_reach_d ω T O G R r μ) (ri : M.mem r i)
    (level : Ek_level_d ω C d θ H) (eq : ∀ x, M.mem x H ↔ Ra_hered_d d V x)
    (bi : Rd_entry_d i b O) (key : KPair_d M b W S) :
    ∃ D γ, Itp_node_d O P i W D ∧ M.IsOrdinal γ ∧ InnerModel.Ja_value_d D γ W ∧
      Ra_card_d θ W ∧ M.mem H W ∧ InnerModel.Ja_value_d D θ H := by
  have low := hit.lower_l CM tree models dm
  have cd := sv.later_card_l CM tree models sel ordered low ri bi key
  have cm := sm.later_card_l CM tree models sel ordered hit ri bi key
  haveₛ⟨D,γ,node,og,lw,acc'⟩ := pred.acceptable_l CM tree models root lim lx acc empty bi key
  have ld := cd.limit_l Z tree.omega og lw sv.2.2.1
  haveₛ⟨η,dh,_,card,num⟩ := ja_internal_next_l Z og lw ld.1 cd.1 cm.2.1 cm.1 (cm.2.2 _ dm)
  haveₛ⟨hg,lh,J,lj,ht,small,cut⟩ := card.successor_level_l Z tree.omega ld og lw dh num acc'
  have same : H = J := by
    apply Z.1.eq_of_same_members
    intro x
    have back := sv.later_hered_l CM tree models sel ordered root lim lx acc branch other diff all low ri bi key x
    refine ((eq x).trans back).trans (Iff.trans ?_ (cut.hereditary_l Z tree.omega ld lh lj ht dh small).symm)
    exact ⟨fun ⟨T',tw,tr,xt,f,fw,idx⟩ => ⟨T',tw,tr,xt,f,fw,(co_inj0_iff_l k).mp idx⟩,
      fun ⟨T',tw,tr,xt,f,fw,idx⟩ => ⟨T',tw,tr,xt,f,fw,(co_inj0_iff_l k).mpr idx⟩⟩
  subst J
  have height := Z.1.eq_of_same_members θ η fun x => (level.height _).trans (ht x).symm
  subst η
  exact ⟨D,γ,node,og,lw,card,ja_value_mem_l K hg lj lw,lj⟩

end YesMetaZFC.SetTheory.LargeCardinal
