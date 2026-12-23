import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Crossing
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Growth

/-! # 两条候选枝在最后共同节点的出边
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R j d d' P i x b A V h H D D' F F' p u α : M.Domain}
variable {E E' B B' J L Q T W G ξ V' W' h' L' O : M.Domain}

theoremₛ Itb_match_d.above_l (order : It_order_d α T)
    (ans : Itb_match_d α T J O G A Y P Q L H B) (between : Itp_between_d T J i)
    (jb : M.mem j B) (ij : Rd_entry_d i j T) : M.mem j J := by
  haveₛ⟨b,_,_,_,_,_,_,_,_,_,_,_,cut,sys,cf,_⟩ := ans
  haveₛ⟨x,u,xu,le⟩ := cf j (b.subset _ jb)
  obtain ⟨uj,ub⟩ := (cut.nodes _).mp (sys.tags.projection.bound_l xu).2
  exact between uj ij (b.forward_l order jb ub le)

/-- 空操作的所属节点上另有一条非平凡出边。 -/
defₛ Itp_pad_fork_d (k : M.Models KP) (ω T O G R P : M.Domain) : Prop :=
  ∃ i p j V D W E h d L F, Rd_entry_d i p R ∧ (∀ x, ¬ M.mem x p) ∧
    Itp_edge_d k ω T O G R P i j V D W E h d L F

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

theoremₛ Itp_next_d.incoming_l (P : M.Domain) (branch : It_branch_d α T B)
    (ib : M.mem i B) (next : Itp_next_d B i j) :
    (M.SuccessorOf j i ∧ ∃ p, Rd_entry_d i p R ∧ ∀ x, ¬ M.mem x p) ∨
      ∃ V D W E h d L F, Itp_edge_d k ω T O G R P i j V D W E h d L F := by
  have order := tree.diagram.order
  have ja := branch.subset _ next.1
  haveₛ⟨pred,ξ,succ⟩ := next.child_l k order branch ib
  rcases tree.incoming_l CM models P ja succ with
    ⟨p,xp,pad,prev,_⟩ | ⟨u,V,D,W,E,h,d,L,F,edge⟩
  · obtain rfl := pred.unique_l Z order prev ja
    exact .inl ⟨succ,p,xp,pad⟩
  · obtain rfl := pred.unique_l Z order edge.pred ja
    exact .inr ⟨V,D,W,E,h,d,L,F,edge⟩

/-- 两个不同的子节点不能都由填充得到。若都活动，源和源上的谓词是同一对集合。 -/
theoremₛ Itp_fork_d.edges_l (P : M.Domain) (branch : It_branch_d α T B)
    (other : It_branch_d α T B') (fork : Itp_fork_d T B B' i j u) :
    Itp_pad_fork_d k ω T O G R P ∨
      ∃ V D W E h d L F W' E' h' d' L' F',
        Itp_edge_d k ω T O G R P i j V D W E h d L F ∧ Itp_edge_d k ω T O G R P i u V D W' E' h' d' L' F' := by
  have first := fork.first.incoming_l CM tree models P branch fork.left
  have second := fork.second.incoming_l CM tree models P other fork.right
  rcases first with ⟨sj,p,ip,pad⟩ | ⟨V,D,W,E,h,d,L,F,edge⟩
  · rcases second with ⟨su,_⟩ | ⟨V,D,W,E,h,d,L,F,edge⟩
    · exact (fork.different (Z.1.eq_of_same_members _ _ fun x => (sj x).trans (su x).symm)).elim
    · exact .inl ⟨i,p,u,V,D,W,E,h,d,L,F,ip,pad,edge⟩
  rcases second with ⟨_,p,ip,pad⟩ | ⟨V',D',W',E',h',d',L',F',edge'⟩
  · exact .inl ⟨i,p,j,V,D,W,E,h,d,L,F,ip,pad,edge⟩
  obtain ⟨rfl,rfl⟩ := edge.source.unique_l k edge'.source
  exact .inr ⟨V,D,W,E,h,d,L,F,W',E',h',d',L',F',edge,edge'⟩

end YesMetaZFC.SetTheory.LargeCardinal
