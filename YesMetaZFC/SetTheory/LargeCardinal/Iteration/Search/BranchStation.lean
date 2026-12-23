import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.StableTests
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchSupremum

/-! # 每条枝都有任意晚的命中站
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {t ω c e R S j d i a b r δ z h H F p u v α μ B B' : M.Domain}
variable {L T U W G ξ O : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (branch : It_branch_d α T B) (other : It_branch_d α T B') (ne : B ≠ B')
include branch other ne

/-- 同时越过任意界 t 和已命中行 r，在指定枝上找一次作用的实际前驱。
先在这条枝取 i>r，再到另一枝取 j，回到本枝时新前驱在树序上不早于 i。 -/
theoremₛ It_branch_d.late_station_l (all : Itp_delta_d R δ) (hit : Itp_reach_d ω T O G R r d)
    (ta : M.mem t α) :
    ∃ u μ W b S, M.mem u B ∧ M.mem t u ∧ M.mem r u ∧ M.mem d μ ∧ M.mem μ δ ∧
      Itv_origin_d ω T O G R μ u ∧ Rd_entry_d u b O ∧ Smem_d I b W S ∧ M.TransitiveSet W := by
  have order := tree.diagram.order
  haveₛ⟨b,⟨_,bb,rb⟩,_,_,tb⟩ := branch.front_directed_l Z order r t (hit.index_l Z tree) ta
  haveₛ⟨h,i,_,seq,_,ib,bi,_,_,start⟩ :=
    branch.alternate_l Z order other tree.omega ne (branch.subset _ bb)
  haveₛ⟨z,zero,_⟩ := tree.omega.1.1
  have out : ¬ M.mem i B' := (seq.lone (start _ zero)).elim And.right fun h => (h.2 ib).elim
  haveₛ⟨j,next,out'⟩ := branch.next_outside_l k order other ib out
  haveₛ⟨v,last,_⟩ := other.next_outside_l k order branch next.1 out'
  haveₛ⟨u,ξ,μ,L,F,use,_⟩ := last.active_l Z tree branch out'
  have va := branch.subset _ last.1
  have ua := order.ordinal.transitive _ va _ use.2.1.1
  have uv := (use.2.1.2 _).mpr (.inr (order.refl _ ua))
  have iv := (order.ordinal.mem va).transitive _ last.2.1 _ next.2.1
  have iu := ((use.2.1.2 i).mp (branch.forward_l order ib last.1 (.inr iv))).resolve_left
    fun eq => KP.mem_irrefl_d k v (eq ▸ iv)
  have ou := order.ordinal.mem ua
  have bu := (order.forward _ _ iu).elim (fun eq => eq ▸ bi) fun lt => ou.transitive _ lt _ bi
  have ru := rb.elim (fun eq => eq.symm ▸ bu) fun lt => ou.transitive _ bu _ lt
  have tu := tb.elim (fun eq => eq.symm ▸ bu) fun lt => ou.transitive _ bu _ lt
  have origin := use.origin_l CM tree models sel
  haveₛ⟨b,ub⟩ := (tree.diagram.model_domain _).mp ua
  haveₛ⟨W,S,mw,tw⟩ := models _ _ ub
  refine ⟨u,μ,W,b,S,branch.down _ _ uv last.1,tu,ru,
    use.earlier_l CM tree models sel ru hit,?_,origin,ub,mw,tw⟩
  haveₛ⟨p,a,U,H,up,pay,mu,_⟩ := origin.1
  exact (all _).mpr ⟨u,U,⟨p,a,H,up,pay⟩,mu⟩

end YesMetaZFC.SetTheory.LargeCardinal
