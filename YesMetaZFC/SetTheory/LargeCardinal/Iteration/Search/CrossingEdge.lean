import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.NaturalCut
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.TwoBranches

/-! # 分支交替越界时得到的必为实际活动边
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e R j d d' P i V t h D F F' q p u α E B B' L : M.Domain}
variable {T W G ξ ζ L' O : M.Domain}

/-- 在操作位置 ξ 取扩张子，施于节点 i，得到 j。 -/
set_predicate Itp_use_d / itp_use_m (T R j i ξ d L F) in M using (Extensional M) :=
  ⟪KP.succ0_sat_l(j,ξ) ∧ it_pred_sat_l(T,i,j) ∧
    ∃ p, rd_entry0_sat_l(ξ,p,R) ∧ It_payload_d(p,d,L,F)⟫

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
include tree

theoremₛ Itp_use_d.index_l (use : Itp_use_d T R j i ξ d L F) : M.mem j α := by
  haveₛ⟨sj,_,p,xp,_⟩ := use
  haveₛ⟨t,ta,st⟩ := (tree.move_domain ξ).mp ⟨p,xp⟩
  exact Structure.SuccessorOf.eq Z.1 st sj ▸ ta

theoremₛ Itp_use_d.unique_l (use : Itp_use_d T R j i ξ d L F)
    (other : Itp_use_d T R j u ζ d' L' F') : i = u ∧ ξ = ζ ∧ d = d' ∧ L = L' ∧ F = F' := by
  have ja := use.index_l Z tree
  haveₛ⟨sj,pred,p,xp,pay⟩ := use
  haveₛ⟨su,prev,q,zq,used⟩ := other
  have ox := (tree.diagram.order.ordinal.mem ja).mem sj.predecessor_mem
  obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 ox sj su
  obtain rfl := tree.move_function.2 _ _ _ xp zq
  exact ⟨pred.unique_l Z tree.diagram.order prev ja,rfl,pay.unique_l used⟩

theoremₛ Itp_use_d.parent_l (sel : Itp_selected_parent_d ω α T O G R) (use : Itp_use_d T R j i ξ d L F) :
    Itp_parent_d ω T O G R ξ d i := by
  haveₛ⟨p,xp,pay⟩ := use.2.2
  exact sel _ (use.index_l Z tree) _ _ _ _ _ _ use.1 use.2.1 xp pay

theoremₛ Itp_next_d.active_l (branch : It_branch_d α T B)
    (next : Itp_next_d B t j) (out : ¬ M.mem t B) :
    ∃ i ξ d L F, Itp_use_d T R j i ξ d L F ∧ M.mem i t := by
  have order := tree.diagram.order
  have ja := branch.subset _ next.1
  haveₛ⟨ξ,i,sj,pred,ib,low,_⟩ := next.crossing_l k order branch
  have it := low.resolve_left fun eq => out (eq ▸ ib)
  haveₛ⟨u,_,_,_,_,p,prev,_,_,_,_,xp,step⟩ := tree.steps ξ j ja sj
  obtain rfl := pred.unique_l Z order prev ja
  rcases step with ⟨_,eq,_⟩ | ⟨d,L,F,_,_,_,_,pay,_⟩
  · subst i
    rcases (sj t).mp next.2.1 with tx | eq
    · exact (KP.mem_irrefl_d k _ ((order.ordinal.mem (branch.subset _ ib)).transitive _ tx _ it)).elim
    · exact (KP.mem_irrefl_d k _ (Z.1.eq_of_same_members _ _ eq ▸ it)).elim
  exact ⟨i,ξ,d,L,F,⟨sj,pred,p,xp,pay⟩,it⟩

theoremₛ Itp_turn_d.active_l (branch : It_branch_d α T B) (other : It_branch_d α T B')
    (lone : Itp_lone_d B B' t) (turn : Itp_turn_d B B' t j) :
    ∃ i ξ d L F, Itp_use_d T R j i ξ d L F ∧ M.mem i t := by
  rcases turn with ⟨tb,next⟩ | ⟨tb,next⟩
  · exact next.active_l Z tree other (lone.elim And.right (fun h => (h.2 tb).elim))
  · exact next.active_l Z tree branch (lone.elim (fun h => (h.2 tb).elim) And.right)
end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

theoremₛ Itp_use_d.edge_l (P : M.Domain) (use : Itp_use_d T R j i ξ d L F) :
    ∃ V D W E h, Itp_edge_d k ω T O G R P i j V D W E h d L F := by
  haveₛ⟨sj,pred,p,xp,pay⟩ := use
  haveₛ⟨u,t,V,D,W,E,h,st,edge⟩ := tree.used_l CM models P xp pay
  obtain rfl := Structure.SuccessorOf.eq Z.1 sj st
  obtain rfl := pred.unique_l Z tree.diagram.order edge.pred
    (tree.diagram.order.bound _ _ (tree.diagram.map_bound_l Z edge.map)).2
  exact ⟨V,D,W,E,h,edge⟩

end YesMetaZFC.SetTheory.LargeCardinal
