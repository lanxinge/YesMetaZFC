import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.ActiveLevels
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BeforeLoss
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RowDefect

/-! # 首次相邻分歧给出供体自身的反例
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d γ P i x y a b r A V z h H D F : M.Domain}
variable {α β m E B B' L Q s T U W G N ξ b' S' θ N' K O C : M.Domain}

/-- 首个坏行所在的节点和它实际持有的扩张子。 -/
def Itc_defect_d (l : M.Models KP) (ω T O R P ξ : M.Domain) : Prop :=
  ∃ j i d L F N B, Itc_row_d l ω T O R P ξ j i d L F N B ∧ Eg_defect_d l ω N B d L F

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (strict : ¬ Itc_reversal_d R)
include strict
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include empty pred
local_alias "K" => ZF.models_kpi_l Z

/-- 前驱若早于供体，它已命中本次临界点；最小性于是把临界点层的
原谓词送到供体。故首次分歧只能来自供体自身的低层作用。 -/
theoremₛ Itc_loss_d.defect_l (xa : M.mem ξ α) (loss : Itc_loss_d T R P ξ)
    (prior : ∀ s, M.mem s ξ → ¬ Itc_loss_d T R P s) :
    Itc_defect_d k ω T O R P ξ := by
  haveₛ⟨j,i,d,L,F,B,H,use,tag,lh,x,xh,miss⟩ := loss
  haveₛ⟨V,D,W,E,h,step⟩ := use.edge_l CM tree models P
  haveₛ⟨N,B',θ,U,C,row,floor,lv⟩ :=
    step.common_level_l CM tree models root lim lx acc empty pred use
  have label := row.owner.labels_l k pred
  have eq := Z.1.eq_of_same_members B' B fun y => (label y).trans (tag y).symm
  subst B'
  have rootLev : Ra_level_d A X := ⟨β,lim.1,lx⟩
  have fin := step.fin_l CM tree models root empty pred rootLev
  haveₛ⟨_,crit,_⟩ := step.action.critical
  haveₛ⟨dt,card,num,lu,ht,old,low,lc,hc,_⟩ := floor
  have src := step.source.labels_l k pred
  have ok : ¬ Itc_miss_d P D C ξ := by
    rcases (use.parent_l Z tree sel).1 with eq | ⟨ix,hit⟩
    · subst i
      exact fun ⟨y,_,h⟩ => h (src y).symm
    exact hit.until_l CM tree models sel strict root rootLev empty pred
      (crit.limit_l Z step.action.map) lc hc src ix xa prior
  have same y (yc : M.mem y C) := (Itc_miss_d.agree_l ok y yc).symm.trans (tag y).symm
  have bad (e : M.mem x E ↔ M.mem x B) := miss (((step.target.labels_l k pred) x).symm.trans e)
  have defect := step.action.defect_l Z tree.omega (lv.closed_l K) fin
    dt card num lu ht old low lc same lh xh bad
  exact ⟨j,i,d,L,F,N,B,row,defect⟩

theoremₛ Itc_loss_d.first_l (ra : M.mem r α) (bad : Itc_loss_d T R P r) :
    ∃ ξ, M.mem ξ α ∧ Itc_defect_d k ω T O R P ξ := by
  obtainₛ S,read := ⟪s ∈ α | Itc_loss_d(T,R,P,s)⟫
  haveₛ⟨ξ,xs,min⟩ := KP.mem_minimal_exists_d k ⟨r,(read r).mpr ⟨ra,bad⟩⟩
  haveₛ⟨xa,loss⟩ := (read ξ).mp xs
  exact ⟨ξ,xa,loss.defect_l CM tree models sel strict root lim lx acc empty pred xa fun s sx h =>
    min s ((read s).mpr ⟨tree.diagram.order.ordinal.transitive _ xa _ sx,h⟩) sx⟩

/-- 若一处低层截面未被收回，取全树最早的坏行。 -/
theoremₛ Itv_split_d.defect_l (split : Itv_split_d α T O R P B C θ H x) :
    ∃ ξ, M.mem ξ α ∧ Itc_defect_d k ω T O R P ξ := by
  haveₛ⟨r,ra,bad⟩ := split.loss_l CM tree models root ⟨β,lim.1,lx⟩ empty pred
  exact bad.first_l CM tree models sel strict root lim lx acc empty pred ra

end YesMetaZFC.SetTheory.LargeCardinal
