import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PreserveCardinal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShortIndex
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CoherentRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedRow

/-! # 把全树的行长违例还原到单个供体
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d γ P i x b r A V z h D F α β : M.Domain}
variable {μ E B L Q T U W G N ξ ζ Q' θ K O C : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z in
/-- 两类局部反例都排除由实际索引图导出这一行。短索引时只用
目标的基数性，谓词反例时还要用同一条被动层级。 -/
theoremₛ Itc_row_d.failure_l (row : Itc_row_d k ω T O R P ξ j i d L F N B)
    (bad : Eg_defect_d k ω N B d L F ∨ Eg_short_index_d k ω N B d L F) :
    ¬ Eg_row_d k ω B d L F := by
  intro valid
  haveₛ⟨γ,lg,ln,_⟩ := row.level
  haveₛ⟨_,_,_,_,mn,owner,loc⟩ := row.localRow
  haveₛ⟨X,Y,g,A,S,lx,ht,edge,card,fin,same,_⟩ := valid.edge_l Z owner.omega
  haveₛ⟨_,xn⟩ := ht.inside_l Z edge.length lx edge.length lg.1 ln loc.2.2.1
  have sub := owner.transitive _ xn
  apply valid.large_l Z owner.omega lg.1 ln mn loc
  rcases bad with defect | short
  · exact defect.short_l Z owner.omega edge sub lx fin same
  exact short.short_l Z owner.omega edge sub lx card

end

/-- 行长失序，或在某个供体的实际低层超幂里出现谓词分歧或行长压缩。 -/
def Itc_fault_d (l : M.Models KP) (ω T O R P : M.Domain) : Prop :=
  Itc_reversal_d R ∨ ∃ ξ j i d L F N B, Itc_row_d l ω T O R P ξ j i d L F N B ∧
    ¬ Eg_row_d l ω B d L F ∧ (Eg_defect_d l ω N B d L F ∨ Eg_short_index_d l ω N B d L F)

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
theoremₛ Itp_use_d.short_index_l (use : Itp_use_d T R j i ξ d L F)
    (miss : ¬ Itc_card_d O j L) :
    ∃ N B, Itc_row_d k ω T O R P ξ j i d L F N B ∧ Eg_short_index_d k ω N B d L F := by
  haveₛ⟨V,D,W,E,h,step⟩ := use.edge_l CM tree models P
  haveₛ⟨N,B,θ,U,C,row,floor,lv⟩ :=
    step.common_level_l CM tree models root lim lx acc empty pred use
  have ja := use.index_l Z tree
  haveₛ⟨b,S,jb,mw,_⟩ := step.target.model_l Z tree.diagram models ja
  have bad (big : Ra_card_d L W) : False := by
    apply miss
    intro e Y Q' je key
    obtain rfl := tree.diagram.model_function.2 _ _ _ jb je
    exact (kpair_injective_l M mw.1.1 key).1 ▸ big
  haveₛ⟨γ,lg,lw,good,_⟩ := step.target.limit_l CM tree models root lim lx acc empty pred ja
  have fin := step.fin_l CM tree models root empty pred ⟨β,lim.1,lx⟩
  haveₛ⟨dt,card,num,lu,ht,own,low,lc,hc,cu⟩ := floor
  exact ⟨N,B,row,step.action.short_index_l Z tree.omega fin (lv.closed_l K) lg.1 lw good bad
    dt card num lu ht own low lc hc cu⟩

/-- 任一节点丢失旧行号的基数性时，沿最早的失败位置追到实际操作。 -/
theoremₛ It_tree_d.cards_or_fault_l :
    Itc_fault_d k ω T O R P ∨
      ∀ ⦃j ξ L⦄, M.mem j α → M.mem ξ j → Itp_length_d R ξ L → Itc_card_d O j L := by
  by_cases rev : Itc_reversal_d R
  · exact .inl (.inl rev)
  rcases tree.cardinal_cases_l CM models sel root lim lx acc empty pred rev with
    ⟨r,ra,loss⟩ | ⟨ξ,j,i,d,L,F,use,miss⟩ | all
  · haveₛ⟨ξ,_,j,i,d,L,F,N,B,row,defect⟩ :=
      loss.first_l CM tree models sel rev root lim lx acc empty pred ra
    exact .inl (.inr ⟨ξ,j,i,d,L,F,N,B,row,row.failure_l Z (.inl defect),.inl defect⟩)
  · haveₛ⟨N,B,row,defect⟩ := use.short_index_l CM tree models root lim lx acc empty pred miss
    exact .inl (.inr ⟨ξ,j,i,d,L,F,N,B,row,row.failure_l Z (.inr defect),.inr defect⟩)
  exact .inr all

/-- 在整棵树中，从任意一次旧行长违例追溯到具体的两行失序，
或一份只在供体处读取的低层反例。 -/
theoremₛ Itp_length_fault_d.local_l (bad : Itp_length_fault_d O R) :
    Itc_fault_d k ω T O R P := by
  refine Classical.or_iff_not_imp_left.mpr ?_
  intro strict
  rcases tree.cards_or_fault_l CM models sel root lim lx acc empty pred with bad' | all
  · exact bad'.resolve_left strict
  haveₛ⟨ξ,ζ,L,U,b,N,S,xz,one,two,zb,key,why⟩ := bad
  rcases why with no | ⟨μ,ml,number⟩
  · exact (strict ⟨ξ,ζ,L,U,xz,one,two,no⟩).elim
  have za := (tree.diagram.model_domain _).mpr ⟨b,zb⟩
  exact ((all za xz one b N S zb key).2.2 μ ml number).elim

end YesMetaZFC.SetTheory.LargeCardinal
