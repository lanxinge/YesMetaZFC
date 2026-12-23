import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageCofinality
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChangeTrace
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.StableLabels
import YesMetaZFC.SetTheory.LargeCardinal.Extender.OwnerSuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RestrictedEdge

/-! # 从统一谓词表取得节点的极限层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R γ P i x y a b A V z h D u α β m Q T : M.Domain}
variable {W G K O : M.Domain}

variable (l : M.Models KP) in
/-- 直接从统一标签表读一站的完整谓词。 -/
set_predicate Itc_label_d / itc_label_m (P i D) in M using l,l.1 :=
  ⟪∀ x, x ∈ D ↔ rd_entry0_sat_l(i,x,P)⟫

theoremₛ Itp_node_d.labels_l (k : M.Models KP)
    (pred : Itp_predicate_d α z O G A P) (node : Itp_node_d O P i V D) :
    Itc_label_d P i D := by
  intro x
  by_cases xv : M.mem x V
  · exact (node.label_l k xv).symm
  refine iff_of_false (fun h => xv (node.sub _ h)) ?_
  rintro ⟨u,tag,up⟩
  haveₛ⟨_,_,_,pair,h⟩ := pred.domain u up
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag pair
  exact xv ((node.domain _).mpr h)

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
local_alias "K" => ZF.models_kpi_l Z

omit sel ordered in
/-- 根层按极限下标给出。其层级沿共尾图的像仍有极限下标，
所得整个载体正是给定节点，宏层号与根层号有相同共尾度。 -/
theoremₛ Itp_node_d.limit_l (ia : M.mem i α) (node : Itp_node_d O P i V D) :
    ∃ γ, M.IsLimitOrdinal γ ∧ InnerModel.Ja_value_d D γ V ∧ Ra_acceptable_d k D γ ∧
      ∀ ρ, M.IsCofinality I ρ β ↔ M.IsCofinality I ρ γ := by
  have graph := tree.diagram
  have base : Ra_level_d A X := ⟨β,lim.1,lx⟩
  haveₛ⟨W₀,D₀,h,m,_,edge,co,fin⟩ := pred.node_l CM tree models root base empty ia
  obtain ⟨eq₁,eq₂⟩ := m.unique_l k node
  subst W₀ D₀
  haveₛ⟨b,_,bi,mv,tv⟩ := node.model_l Z graph models ia
  haveₛ⟨_,map,_⟩ := tree.cofinal_map_l CM models (tree.root _ empty) root base bi mv edge
  haveₛ⟨γ,lg,lw,sup⟩ := fin.limit_level_l Z co lim lx tv
  exact ⟨γ,lg,lw,map.acceptable_l Z fin co lim lx lg.1 lw acc,
    sup.cofinality_l Z map lim (ja_value_ordinals_l K lim.1 lx) lg⟩

end YesMetaZFC.SetTheory.LargeCardinal
