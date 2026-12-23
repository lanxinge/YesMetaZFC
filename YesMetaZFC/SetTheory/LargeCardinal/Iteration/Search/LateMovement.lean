import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CardinalImage
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.FirstMovement

/-! # 缺少逐点固定旧行号的入射图迫使反复低临界作用
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e R S j d i x b r V t h F p u v α E L s T : M.Domain}
variable {W G ξ O : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (ja : M.mem j α) (lj : M.IsLimitOrdinal j)
    (earlier : ∀ i, M.mem ξ i → M.mem i j → Itc_card_d O i L)
    (miss : ¬ ∃ i h, M.mem ξ i ∧ M.mem i j ∧ It_map_d G i j h ∧ Rd_entry_d L L h ∧
      ∀ x, M.mem x L → Rd_entry_d x x h)
include ja lj earlier miss

/-- 若没有一张晚于旧行的入射图逐点固定 L + 1，
在 L+1 中取第一次移动，得到临界点不高于 L 的一条实际作用边。 -/
theoremₛ itc_late_l (tj : M.mem t j) (xt : ξ = t ∨ M.mem ξ t) :
    ∃ v u r d W F, M.mem t u ∧ M.mem t r ∧ M.mem r j ∧
      Itp_use_d T R v u r d W F ∧ (M.mem d L ∨ d = L) := by
  have graph := tree.diagram
  have order := graph.order
  haveₛ⟨s,sj,ts⟩ := lj.2.2 _ tj
  haveₛ⟨i,ij,edge,si⟩ := order.cofinal _ ja lj s sj
  have ti := si.elim (fun e => e ▸ ts) (fun h => (lj.1.mem ij).transitive _ h _ ts)
  have xi := xt.elim (fun e => e.symm ▸ ti) (fun h => (lj.1.mem ij).transitive _ ti _ h)
  have card := earlier i xi ij
  haveₛ⟨b,ib⟩ := (graph.model_domain _).mp (order.ordinal.transitive _ ja _ ij)
  haveₛ⟨V,S,mv,tv⟩ := models _ _ ib
  have cl := card _ _ _ ib mv.1.1
  haveₛ⟨E,oe,succ⟩ := KP.ordinal_successor_l k cl.2.1
  have low x (xe : M.mem x E) : Ep_at_d O i x := by
    refine ⟨b,V,S,ib,mv.1.1,?_⟩
    rcases (succ x).mp xe with xl | h
    · exact tv _ cl.1 _ xl
    exact (Z.1.eq_of_same_members _ _ h).symm ▸ cl.1
  haveₛ⟨h,ij'⟩ := graph.map_l Z edge
  have change : ∃ x, M.mem x E ∧ ¬ Rd_entry_d x x h := by
    apply Classical.byContradiction
    intro no
    have keep x (xe : M.mem x E) := Classical.byContradiction fun m => no ⟨x,xe,m⟩
    exact miss ⟨i,h,xi,ij,ij',keep L succ.predecessor_mem,fun x xl => keep x ((succ x).mpr (.inl xl))⟩
  haveₛ⟨x,xe,moved⟩ := change
  haveₛ⟨u,v,_,_,_,_,_,d,W,F,iu,vj,step,de,_⟩ :=
    tree.first_movement_l CM models O oe low ij' xe moved
  have tu : M.mem t u := by
    rcases order.forward _ _ iu with e | lt
    · exact e ▸ ti
    exact (order.ordinal.mem (order.bound _ _ iu).2).transitive _ lt _ ti
  haveₛ⟨r,p,sr,rp,pay⟩ := step.used
  have rj : M.mem r j := (order.forward _ _ vj).elim
    (fun e => e ▸ sr.predecessor_mem) (fun lt => lj.1.transitive _ lt _ sr.predecessor_mem)
  have tr : M.mem t r := ((sr u).mp step.pred.1).elim
    (fun h => (lj.1.mem rj).transitive _ h _ tu) (fun eq => Z.1.eq_of_same_members _ _ eq ▸ tu)
  exact ⟨v,u,r,d,W,F,tu,tr,rj,⟨sr,step.pred,p,rp,pay⟩,
    ((succ d).mp de).imp_right (Z.1.eq_of_same_members _ _)⟩

end YesMetaZFC.SetTheory.LargeCardinal
