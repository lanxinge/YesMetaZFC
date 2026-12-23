import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredicatePersistence

/-! # 首个坏行以前的谓词一致性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R d g P i x y r A V z t h D F q p u v : M.Domain}
variable {α μ E B L Q s T U W G ξ Q' U' A' K O C : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R) (strict : ¬ Itc_reversal_d R)
include sel strict
variable (root : Smem_d I c X Q) (lev : Ra_level_d A X)
include root lev
variable (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include empty pred
local_alias "K" => ZF.models_kpi_l Z

omit sel in
/-- 在相邻活动行都不丢失低层谓词的前提下，第一次标签变化只能在
极限站或恒等填充处。这里可以比较行号本身，不要求它已被前驱规则命中。 -/
theoremₛ Itp_length_d.first_miss_l (one : Itp_length_d R r U)
    (low : M.MemberSubset d U) (od : M.IsOrdinal d) (lc : InnerModel.Ja_value_d D d C)
    (label : Itc_label_d P r D) (rξ : M.mem r ξ) (xa : M.mem ξ α)
    (prior : ∀ s, M.mem s ξ → ¬ Itc_loss_d T R P s) (bad : Itc_miss_d P D C ξ) :
    ∃ v, M.mem v α ∧ M.mem r v ∧ Itc_miss_d P D C v ∧
      (∀ s, M.mem s v → M.mem r s → ¬ Itc_miss_d P D C s) ∧
      (M.IsLimitOrdinal v ∨ ∃ s, M.mem s v ∧ M.mem r s ∧ Rd_entry_d s v T ∧
        ∀ y, Ep_at_d O v y → Ep_at_d O s y ∧ It_arrow_d G s v y y) := by
  obtainₛ B,read := ⟪v ∈ α | r ∈ v ∧ (v ∈ ξ ∨ v = ξ) ∧ Itc_miss_d(P,D,C,v)⟫
  haveₛ⟨v,vb,min⟩ := KP.mem_minimal_exists_d k ⟨ξ,(read _).mpr ⟨xa,rξ,.inr rfl,bad⟩⟩
  haveₛ⟨va,rv,le,miss⟩ := (read _).mp vb
  have order := tree.diagram.order
  have ov := order.ordinal.mem va
  have below s (sv : M.mem s v) : M.mem s ξ := le.elim
    (fun h => (order.ordinal.mem xa).transitive _ h _ sv) (fun e => e ▸ sv)
  have ok s (sv : M.mem s v) (rs : M.mem r s) : ¬ Itc_miss_d P D C s :=
    fun h => min s ((read _).mpr ⟨order.ordinal.transitive _ va _ sv,rs,.inl (below s sv),h⟩) sv
  refine ⟨v,va,rv,miss,ok,?_⟩
  rcases ov.classify Z.1 with empty' | ⟨s,os,succ⟩ | lim
  · exact (empty' _ rv).elim
  · have sv := succ.predecessor_mem
    have sa := order.ordinal.transitive _ va _ sv
    rcases tree.incoming_l CM models P va succ with
      ⟨p,sp,pad,prev,all⟩ | ⟨u,V,E,W,Q',g,μ,L,F,step⟩
    · have rs : M.mem r s := ((succ r).mp rv).resolve_right (by
        intro eq
        obtain rfl := Z.1.eq_of_same_members _ _ eq
        haveₛ⟨q,_,_,sq,pay⟩ := one
        obtain rfl := tree.move_function.2 _ _ _ sp sq
        haveₛ⟨x,xp⟩ := pay.nonempty_l
        exact pad x xp)
      exact .inr ⟨s,sv,rs,(prev.2 _).mpr (.inr (order.refl _ sa)),all⟩
    have same : ¬ Itc_miss_d P D C s := by
      rcases (succ r).mp rv with rs | eq
      · exact ok s sv rs
      obtain rfl := Z.1.eq_of_same_members _ _ eq
      exact fun ⟨x,_,h⟩ => h (label x).symm
    haveₛ⟨s',p,vs,sp,pay⟩ := step.used
    obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 os succ vs
    have use : Itp_use_d T R v u s μ L F := ⟨succ,step.pred,p,sp,pay⟩
    have dl : M.MemberSubset d L := by
      rcases (succ r).mp rv with rs | eq
      · have ul : M.mem U L := Classical.byContradiction fun no =>
          strict ⟨r,s,U,L,rs,one,use.length_l,no⟩
        exact fun _ h => step.action.length.transitive _ ul _ (low _ h)
      obtain rfl := Z.1.eq_of_same_members _ _ eq
      haveₛ⟨q,_,_,sq,used⟩ := one
      obtain rfl := tree.move_function.2 _ _ _ sp sq
      exact (used.unique_l pay).2.1 ▸ low
    haveₛ⟨_,A',_,node,_⟩ := pred.node_l CM tree models root lev empty sa
    have tags := node.labels_l k pred
    have eq x (xc : M.mem x C) := (Itc_miss_d.agree_l same x xc).symm.trans (tags x).symm
    have old := ja_value_congr_l K od lc eq
    haveₛ⟨U',lu⟩ := ja_value_exists_l K A' L
    haveₛ⟨x,xc,change⟩ := miss
    exfalso
    exact prior s (below _ sv) ⟨v,u,μ,L,F,A',U',use,tags,lu,x,
      ja_value_mono_l K dl old lu _ xc,
      fun yes => change (yes.trans (eq _ xc).symm)⟩
  exact .inl lim

variable (hit : Itp_reach_d ω T O G R r d)
    (ld : M.IsLimitOrdinal d) (lc : InnerModel.Ja_value_d D d C) (ht : Ra_height_d d C)
include hit ld lc ht

/-- 在首个坏行以前，从命中 d 的行开始，时间序列上每一站都沿用
同一份 J_d 谓词。极限步改沿树序取一条足够晚的可比箭头。 -/
theoremₛ Itp_reach_d.until_l (label : Itc_label_d P r D) (rξ : M.mem r ξ)
    (xa : M.mem ξ α) (prior : ∀ s, M.mem s ξ → ¬ Itc_loss_d T R P s) :
    ¬ Itc_miss_d P D C ξ := by
  intro bad
  haveₛ⟨p,e,L,F,rp,pay,dl,_⟩ := id hit
  haveₛ⟨_,_,_,_,_,_,_,_,step⟩ := tree.used_l CM models P rp pay
  have one : Itp_length_d R r L := ⟨p,e,F,rp,pay⟩
  haveₛ⟨v,va,rv,miss,ok,which⟩ := one.first_miss_l CM tree models strict root lev empty pred
    (step.action.length.transitive _ dl) ld.1 lc label rξ xa prior bad
  have order := tree.diagram.order
  have ov := order.ordinal.mem va
  have no s (sv : M.mem s v) (rs : M.mem r s) (edge : Rd_entry_d s v T) : False := by
    haveₛ⟨h,map⟩ := tree.diagram.map_l Z edge
    have sa := order.ordinal.transitive _ va _ sv
    have present := tree.present_l CM models sel strict sa r rs d hit
    exact pred.keep_l CM tree models root lev empty ld lc ht map present
      (fun _ yd => (hit.lower_l CM tree models yd).fixed_l CM tree models sel strict rs map) (ok s sv rs) miss
  rcases which with lim | ⟨s,sv,rs,edge,_⟩
  · haveₛ⟨t,tv,rt⟩ := lim.2.2 _ rv
    haveₛ⟨s,sv,edge,ts⟩ := order.cofinal v va lim t tv
    exact no s sv (ts.elim (fun e => e ▸ rt) (fun h => (ov.mem sv).transitive _ h _ rt)) edge
  exact no s sv rs edge

end YesMetaZFC.SetTheory.LargeCardinal
