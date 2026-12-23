import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Predecessor
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Fork

/-! # 前驱选择排除旧支撑交叠及填充点分叉
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R j d d' γ g P i x y a b r A V h D F F' : M.Domain}
variable {q p u v α E B L Q T W G ξ ζ V' L' O : M.Domain}

set_predicate Itp_selected_parent_d / itp_selected_parent_m (ω α T O G R) in M using (Extensional M) :=
  ⟪∀ j ∈ α, ∀ ξ i p d L F, KP.succ0_sat_l(j,ξ) → it_pred_sat_l(T,i,j) →
    rd_entry0_sat_l(ξ,p,R) → It_payload_d(p,d,L,F) → Itp_parent_d(ω,T,O,G,R,ξ,d,i)⟫

theoremₛ It_payload_d.nonempty_l (pay : It_payload_d p d L F) : ∃ v, M.mem v p := by
  haveₛ⟨r,key,_⟩ := pay
  haveₛ⟨v,vp,_⟩ := (kpair_union_l M key d).mpr (.inl rfl)
  exact ⟨v,vp⟩

theoremₛ Itp_selected_parent_d.empty_l (empty : ∀ x, ¬ M.mem x R) :
    Itp_selected_parent_d ω α T O G R := by
  rintro _ _ _ _ _ _ _ _ _ _ ⟨x,_,xr⟩
  exact (empty x xr).elim

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
include tree

/-- 第一条边的生成元由真实作用段及真实过渡图见证。 -/
theoremₛ Itp_edge_d.reach_l (step : Itp_edge_d k ω T O G R P i j V D W E h d L F)
    (gl : M.mem γ L) (gen : Eg_generator_d ω V h d γ) (le : M.mem x γ ∨ x = γ) :
    ∃ ξ, M.SuccessorOf j ξ ∧ Itp_reach_d ω T O G R ξ x := by
  haveₛ⟨ξ,p,succ,xp,pay⟩ := step.used
  have xl := le.elim (step.action.length.transitive _ gl x) (fun eq => eq.symm ▸ gl)
  haveₛ⟨_,crit,_⟩ := step.action.critical
  haveₛ⟨b,V',Q,ib,key,_⟩ := (step.source.domain _).mp crit.source
  haveₛ⟨_,family⟩ := tree.diagram.family_l Z
  obtain rfl := Z.1.eq_of_same_members V V' fun y =>
    (step.source.domain y).trans (ep_at_read_l family ib key)
  exact ⟨ξ,succ,p,d,L,F,xp,pay,xl,.inr ⟨j,i,b,V,Q,h,succ,step.pred,ib,key,step.map,γ,gl,gen,le⟩⟩

variable (sel : Itp_selected_parent_d ω α T O G R)
include sel

/-- 在较晚作用的前驱之前，不能有旧行的生成元高至这次临界点。 -/
theoremₛ Itp_selected_parent_d.disjoint_l (P : M.Domain) : ¬ Itp_overlap_d k ω T O G R P := by
  rintro ⟨i,j,V,D,W,E,h,d,L,F,γ,u,v,X,A,Y,B,g,d',L',F',step,gl,gen,ju,later,le⟩
  haveₛ⟨ξ,sj,hit⟩ := step.reach_l Z tree gl gen le
  haveₛ⟨ζ,q,sv,zq,pay⟩ := later.used
  have order := tree.diagram.order
  have va := (order.bound _ _ (tree.diagram.map_bound_l Z later.map)).2
  have xu : M.mem ξ u := by
    rcases order.forward _ _ ju with rfl | lt
    · exact sj.predecessor_mem
    · exact (order.ordinal.mem (order.bound _ _ ju).2).transitive _ lt _ sj.predecessor_mem
  exact (sel v va ζ u q d' L' F' sv later.pred zq pay).2 ξ xu hit

theoremₛ Itp_selected_parent_d.no_pad_l (P : M.Domain) : ¬ Itp_pad_fork_d k ω T O G R P := by
  rintro ⟨i,p,j,V,D,W,E,h,d,L,F,ip,pad,step⟩
  haveₛ⟨ξ,q,sj,xq,pay⟩ := step.used
  have ja := (tree.diagram.order.bound _ _ (tree.diagram.map_bound_l Z step.map)).2
  have no {a d L F} (ia : Rd_entry_d i a R) (used : It_payload_d a d L F) : False := by
    obtain rfl := tree.move_function.2 _ _ _ ip ia
    haveₛ⟨x,xp⟩ := used.nonempty_l
    exact pad _ xp
  rcases (sel j ja ξ i q d L F sj step.pred xq pay).1 with rfl | ⟨_,a,_,_,_,ia,used,_⟩
  · exact no xq pay
  · exact no ia used

end YesMetaZFC.SetTheory.LargeCardinal
