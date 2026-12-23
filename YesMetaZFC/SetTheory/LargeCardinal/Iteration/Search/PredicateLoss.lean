import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredicateLevel
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RepeatedDisagreement

/-! # 相邻行谓词的首次分歧
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R j d P i x y A V z h H D F u α E B L : M.Domain}
variable {Q T G ξ θ K O C : M.Domain}

set_predicate Itc_miss_d / itc_miss_m (P D C i) in M :=
  ⟪∃ x ∈ C, ¬ (rd_entry0_sat_l(i,x,P) ↔ x ∈ D)⟫

variable (l : M.Models KP) in
/-- 行的供体和后继在行长以下的实际谓词分歧。层按供体谓词计算。 -/
set_predicate Itc_loss_d / itc_loss_m (T R P ξ) in M using l,l.1 :=
  ⟪∃ j i d L F D C, Itp_use_d(T,R,j,i,ξ,d,L,F) ∧ Itc_label_d(P,ξ,D) ∧
    InnerModel.ja_value_sat_l(D,L,C) ∧ Itc_miss_d(P,D,C,j)⟫

theoremₛ Itc_miss_d.agree_l (h : ¬ Itc_miss_d P D C i) (x : M.Domain) (xc : M.mem x C) :
    Rd_entry_d i x P ↔ M.mem x D := Classical.byContradiction fun no => h ⟨x,xc,no⟩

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

/-- 反复分歧给出的固定内部后继层，确实包含在行长处的供体层中。 -/
theoremₛ Itv_split_d.loss_l (split : Itv_split_d α T O R P B C θ H x) :
    ∃ ξ, M.mem ξ α ∧ Itc_loss_d T R P ξ := by
  haveₛ⟨i,ib,_,ξ,xa,j,_,u,_,d,L,F,_,use,tl,D,_,E,_,left,right,no,yes⟩ :=
    split.2 _ ((tree.diagram.model_domain _).mpr ⟨c,tree.root _ empty⟩)
  haveₛ⟨_,_,_,_,_,_,_,_,ld,first⟩ := left
  haveₛ⟨_,_,_,_,_,_,_,_,_,next⟩ := right
  haveₛ⟨_,Q,_,node,_⟩ := pred.node_l CM tree models root lev empty xa
  have labels := node.labels_l k pred
  haveₛ⟨_,_,_,_,_,edge⟩ := use.edge_l CM tree models P
  have ol := edge.action.length
  have same : InnerModel.Ja_value_d Q θ H :=
    ja_value_congr_l K (ol.mem tl) ld fun y yh =>
      (first y).trans ((and_iff_right yh).trans (labels y).symm)
  haveₛ⟨V,lv⟩ := ja_value_exists_l K Q L
  have xv := ja_value_mono_l K (ol.transitive _ tl) same lv x split.1
  exact ⟨ξ,xa,j,u,d,L,F,Q,V,use,labels,lv,x,xv,fun iff' =>
    no ((first x).mpr ⟨split.1,(labels x).mp (iff'.mp ((next x).mp yes).2)⟩)⟩

end YesMetaZFC.SetTheory.LargeCardinal
