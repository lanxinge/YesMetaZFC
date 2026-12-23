import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedHistory

/-! # 实际行长以下的谓词沿整棵树保持
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d g P i x b r A V z h D F p v α : M.Domain}
variable {β B L Q s T U W G N ξ K O C : M.Domain}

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
variable (hist : Itq_history_d k ω O R P)
include hist
local_alias "K" => ZF.models_kpi_l Z

/-- 首个低层标签分歧将否定当时的索引行。 -/
theoremₛ Itq_history_d.same_l (sa : M.mem s α) : ¬ Itc_loss_d T R P s := by
  intro loss
  haveₛ⟨ξ,_,j,i,d,L,F,N,B,row,defect⟩ :=
    loss.first_l CM tree models sel hist.strict root lim lx acc empty pred sa
  exact hist.sound_l Z (T := T) (.inr ⟨ξ,j,i,d,L,F,N,B,row,row.failure_l Z (.inl defect),.inl defect⟩)

/-- 从一次实际使用直到任意后来站，整段 J_L 的谓词保持不变。
在极限站用固定 L+1 的入射图，填充站则读恒等图。 -/
theoremₛ Itq_history_d.persistent_l (one : Itp_length_d R r L)
    (label : Itc_label_d P r D) (lc : InnerModel.Ja_value_d D L C)
    (rξ : M.mem r ξ) (xa : M.mem ξ α) : ¬ Itc_miss_d P D C ξ := by
  have order := tree.diagram.order
  have lev : Ra_level_d A X := ⟨β,lim.1,lx⟩
  haveₛ⟨p,d,F,rp,pay⟩ := id one
  haveₛ⟨_,_,U,node,row⟩ := hist.read rp pay
  have tags := node.labels_l k pred
  obtain rfl := Z.1.eq_of_same_members _ D fun x => (tags x).trans (label x).symm
  haveₛ⟨ol,lu,ht,valid⟩ := row.level_l Z
  obtain rfl := ja_value_unique_l K lc lu
  haveₛ⟨_,_,_,_,_,_,_,edge,_⟩ := valid.edge_l Z tree.omega
  have ll := ht.nonempty_limit_l Z ol lc ((ht d).mp edge.above).1
  have cards := hist.cards_l CM tree models sel root lim lx acc empty pred
  intro bad
  haveₛ⟨v,va,rv,miss,ok,which⟩ := one.first_miss_l CM tree models hist.strict root lev empty pred
    (fun _ h => h) ol lc label rξ xa
    (fun _ h => hist.same_l CM tree models sel root lim lx acc empty pred (order.ordinal.transitive _ xa _ h)) bad
  have seen {i} (ia : M.mem i α) (ri : M.mem r i) : Ep_at_d O i L := by
    haveₛ⟨b,ib⟩ := (tree.diagram.model_domain _).mp ia
    haveₛ⟨V,S,mv,_⟩ := models _ _ ib
    exact ⟨b,V,S,ib,mv.1.1,(cards ia ri one b V S ib mv.1.1).1⟩
  have keep {s h} (sv : M.mem s v) (rs : M.mem r s) (map : It_map_d G s v h)
      (fixed : ∀ x, M.mem x L → Rd_entry_d x x h) : False :=
    pred.keep_l CM tree models root lev empty ll lc ht map
      (seen (order.ordinal.transitive _ va _ sv) rs) fixed (ok s sv rs) miss
  rcases which with limit | ⟨s,sv,rs,edge',pad⟩
  · haveₛ⟨s,h,rs,sv,map,_,fixed⟩ := one.limit_fixed_l CM tree models sel root lim lx acc
      hist.strict va limit (fun {_ _ _} tv => cards (order.ordinal.transitive _ va _ tv)) rv
    exact keep sv rs map fixed
  haveₛ⟨h,map⟩ := tree.diagram.map_l Z edge'
  apply keep sv rs map
  intro x xl
  haveₛ⟨b,vb⟩ := (tree.diagram.model_domain _).mp va
  haveₛ⟨W,S,mw,tw⟩ := models _ _ vb
  haveₛ⟨_,g,leg,xx⟩ := pad x ⟨b,W,S,vb,mw.1.1,tw _ (cards va rv one _ _ _ vb mw.1.1).1 _ xl⟩
  exact tree.diagram.map_unique_l Z leg map ▸ xx

end YesMetaZFC.SetTheory.LargeCardinal
