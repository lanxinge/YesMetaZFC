import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.LateMovement

/-! # 极限站保持旧行长的基数性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R j d g i a b A t h F p u v w α β B' L : M.Domain}
variable {Q T c' U W G ξ ζ A' C' O : M.Domain}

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

/-- 在极限站前找到逐点固定 L + 1 的入射图。否则连取四次低临界作用。
中间两条行的基数性使第三条命中 L，第四次的前驱选择便要求临界点大于 L。 -/
theoremₛ Itp_length_d.limit_fixed_l (strict : ¬ Itc_reversal_d R)
    (ja : M.mem j α) (lj : M.IsLimitOrdinal j)
    (old : ∀ ⦃t i U⦄, M.mem t j → M.mem i t → Itp_length_d R i U → Itc_card_d O t U)
    (xj : M.mem ξ j) (one : Itp_length_d R ξ L) :
    ∃ i h, M.mem ξ i ∧ M.mem i j ∧ It_map_d G i j h ∧ Rd_entry_d L L h ∧
      ∀ x, M.mem x L → Rd_entry_d x x h := by
  apply Classical.byContradiction
  intro miss
  have next {t} := itc_late_l CM tree models ja lj (fun _ h g => old g h one) miss (t := t)
  haveₛ⟨_,_,a,_,A',_,_,xa,aj,u,_⟩ := next xj (.inl rfl)
  haveₛ⟨_,_,b,_,B',_,_,ab,bj,v,_⟩ := next aj (.inr xa)
  have xb := (lj.1.mem bj).transitive _ ab _ xa
  haveₛ⟨_,_,c',_,C',_,_,bc,cj,w,_⟩ := next bj (.inr xb)
  have xc := (lj.1.mem cj).transitive _ bc _ xb
  haveₛ⟨_,_,_,d,_,_,cp,_,_,last,small⟩ := next cj (.inr xc)
  have inc {i t U W} (it : M.mem i t) (h : Itp_length_d R i U) (g : Itp_length_d R t W) :
      M.mem U W := Classical.byContradiction fun no => strict ⟨i,t,U,W,it,h,g,no⟩
  have la := inc xa one u.length_l
  have ac := (lj.1.mem cj).transitive _ bc _ ab
  have hit := w.length_l.reach_l CM tree models root lim lx acc
    (inc ab u.length_l v.length_l) (inc bc v.length_l w.length_l)
    (old cj ac u.length_l) (old cj bc v.length_l) L la
  have big := last.earlier_l CM tree models sel cp hit
  rcases small with h | rfl
  · haveₛ⟨_,_,_,_,_,step⟩ := last.edge_l CM tree models O
    haveₛ⟨_,crit,_⟩ := step.action.critical
    exact KP.mem_irrefl_d k d (crit.ordinal.transitive _ big _ h)
  exact KP.mem_irrefl_d k _ big

/-- 在这张入射图上传递基数性。 -/
theoremₛ Itp_length_d.limit_card_l (strict : ¬ Itc_reversal_d R)
    (ja : M.mem j α) (lj : M.IsLimitOrdinal j)
    (old : ∀ ⦃t i U⦄, M.mem t j → M.mem i t → Itp_length_d R i U → Itc_card_d O t U)
    (xj : M.mem ξ j) (one : Itp_length_d R ξ L) : Itc_card_d O j L := by
  haveₛ⟨i,h,xi,ij,map,ll,_⟩ := one.limit_fixed_l CM tree models sel root lim lx acc strict ja lj old xj
  exact (old ij xi one).fixed_l Z tree models map ll

end YesMetaZFC.SetTheory.LargeCardinal
