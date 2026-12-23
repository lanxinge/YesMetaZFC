import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.FirstLoss
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.FirstCardinalLoss
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeightInclusion
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalModels

/-! # 由行长处的基数性和低层一致性保留所有旧基数
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d γ P i x a b A V z h D F α β E : M.Domain}
variable {B L Q T c' U W G N ξ Q' W' S' K O C : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include empty pred
local_alias "K" => ZF.models_kpi_l Z

omit sel in
/-- 行长 U 在后继为基数且行下没有谓词分歧时，供体的每个更低基数
都仍是后继的基数。这一步对照供体，不把它当作树前驱。 -/
theoremₛ Itc_card_d.stays_l (use : Itp_use_d T R j i ξ d U F)
    (good : ¬ Itc_loss_d T R P ξ) (new : Itc_card_d O j U)
    (lu : M.mem L U) (old : Itc_card_d O ξ L) : Itc_card_d O j L := by
  have graph := tree.diagram
  have ja := use.index_l Z tree
  have xa := graph.order.ordinal.transitive _ ja _ use.1.predecessor_mem
  haveₛ⟨V,D,W,E,h,step⟩ := use.edge_l CM tree models P
  haveₛ⟨_,_,b,N,S,_,_,_,sj,_,_,xb,mn,_,_,_,loc,_⟩ := step.owner_l Z tree models
  obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 (graph.order.ordinal.mem xa) use.1 sj
  haveₛ⟨B,owner⟩ := itp_node_l k graph.model_function xb mn P
  haveₛ⟨γ,lg,ln,_⟩ := owner.limit_l CM tree models root lim lx acc empty pred xa
  haveₛ⟨a,la,lw,good',_⟩ := step.target.limit_l CM tree models root lim lx acc empty pred ja
  haveₛ⟨C,lc⟩ := ja_value_exists_l K B U
  have same x (xc : M.mem x C) : M.mem x B ↔ M.mem x E := by
    have tags := owner.labels_l k pred
    have ok : ¬ Itc_miss_d P B C j := fun miss =>
      good ⟨j,i,d,U,F,B,C,use,tags,lc,miss⟩
    exact (Itc_miss_d.agree_l ok x xc).symm.trans ((step.target.labels_l k pred) x).symm
  haveₛ⟨_,crit,_⟩ := step.action.critical
  have wu := step.action.length.transitive _ step.action.above _
    (crit.above_omega_l Z tree.omega step.action.map)
  haveₛ⟨e,Q',je,mw,_⟩ := step.target.model_l Z graph models ja
  have card := new _ _ _ je mw.1.1
  have kept := card.preserved_l Z tree.omega lg.1 ln loc.2.2.1 la.1 lw good'
    wu lc same lu (old _ _ _ xb mn.1.1)
  intro c' W' S' jc' key
  obtain rfl := graph.model_function.2 _ _ _ je jc'
  exact (kpair_injective_l M mw.1.1 key).1 ▸ kept

/-- 假定实际行长严格递增。只要所有活动后继都保住自己的新行长，
且没有低层谓词分歧，每个节点都保留此前每条行长的基数性。 -/
theoremₛ It_tree_d.cardinal_cases_l (strict : ¬ Itc_reversal_d R) :
    (∃ ξ, M.mem ξ α ∧ Itc_loss_d T R P ξ) ∨
    (∃ ξ j i d L F, Itp_use_d T R j i ξ d L F ∧ ¬ Itc_card_d O j L) ∨
    ∀ ⦃j ξ L⦄, M.mem j α → M.mem ξ j → Itp_length_d R ξ L → Itc_card_d O j L := by
  by_cases problem : ∃ j, M.mem j α ∧ Itc_drop_d O R j
  · obtainₛ B,read := ⟪j ∈ α | Itc_drop_d(O,R,j)⟫
    haveₛ⟨s,sa,bad⟩ := problem
    haveₛ⟨j,jb,min⟩ := KP.mem_minimal_exists_d k ⟨s,(read _).mpr ⟨sa,bad⟩⟩
    haveₛ⟨ja,drop⟩ := (read _).mp jb
    have before r (rj : M.mem r j) (h : Itc_drop_d O R r) :=
      min r ((read _).mpr ⟨tree.diagram.order.ordinal.transitive _ ja _ rj,h⟩) rj
    haveₛ⟨ξ,i,d,U,F,use,why⟩ := drop.first_l CM tree models sel root lim lx acc strict ja before
    have xa := tree.diagram.order.ordinal.transitive _ ja _ use.1.predecessor_mem
    by_cases new : Itc_card_d O j U
    · haveₛ⟨L,lu,old,miss⟩ := why.resolve_left (fun nope => nope new)
      exact .inl ⟨ξ,xa,Classical.byContradiction fun good =>
        miss (new.stays_l CM tree models root lim lx acc empty pred use good lu old)⟩
    exact .inr (.inl ⟨ξ,j,i,d,U,F,use,new⟩)
  exact .inr (.inr fun {_ _ _} ja xj len => Classical.byContradiction fun bad =>
    problem ⟨_,ja,_,xj,_,len,bad⟩)

end YesMetaZFC.SetTheory.LargeCardinal
