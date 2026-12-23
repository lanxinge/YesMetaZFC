import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.LowReturn

/-! # 不用比较第二个超幂，按操作时间回收低幂集
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e R S j d g i x y b r A V n t h D F p u v : M.Domain}
variable {α μ E J L Q T c' W G N ξ b' i' ν O r₀ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (ordered : Itp_length_order_d O R)
include ordered

/-- 第 r₀ 行命中了 μ，则晚站 j 的有限 μ 幂子集在每个中间站 r₀ ≤ r ≤ j 都存在。
若在后继第一次出现，将代表搬回供体。若在极限第一次出现，先在一条晚于 r 的
祖先上找代表，再逐点认回。这里的回收顺序是序数顺序。 -/
theoremₛ Itp_reach_d.return_l (hit : Itp_reach_d ω T O G R r₀ μ)
    (old : r₀ = r ∨ M.mem r₀ r) (rj : j = r ∨ M.mem r j) (ja : M.mem j α) (aj : Ep_at_d O j A)
    (nw : M.mem n ω) (low : Eg_arity_d μ n A) : Ep_at_d O r A := by
  have graph := tree.diagram
  have order := graph.order
  letₛ D := ⟪u ∈ α | (u = r ∨ r ∈ u) ∧ Ep_at_d(O,u,A)⟫ with read
  haveₛ⟨u,ud,min⟩ := KP.mem_minimal_exists_d k (set := D)
    ⟨j,(read _).mpr ⟨ja,rj,aj⟩⟩
  obtain ⟨ua,eq | ru,au⟩ := (read _).mp ud
  · exact eq ▸ au
  apply False.elim
  have ou := order.ordinal.mem ua
  have past {t} (ot : M.IsOrdinal t) (rt : M.mem r t) : M.mem r₀ t :=
    old.elim (fun eq => eq.symm ▸ rt) (fun h => ot.transitive _ rt _ h)
  have earlier t (tu : M.mem t u) (le : t = r ∨ M.mem r t) (at' : Ep_at_d O t A) :=
    min t ((read _).mpr ⟨order.ordinal.transitive _ ua _ tu,le,at'⟩) tu
  rcases ou.classify Z.1 with zero | ⟨ξ,_,su⟩ | lim
  · exact zero _ ru
  · apply earlier ξ su.predecessor_mem
    · exact ((su r).mp ru).symm.imp_left fun e => (Z.1.eq_of_same_members _ _ e).symm
    haveₛ⟨i,b,c',e,g,p,_,xb,_,ue,_,xp,move⟩ := tree.steps ξ u ua su
    haveₛ⟨N,S,mn,_⟩ := models _ _ xb
    rcases move with ⟨_,_,rfl,_⟩ | ⟨d,L,F,_,_,_,_,pay,_⟩
    · haveₛ⟨b',V,Q,ub,key,av⟩ := au
      obtain rfl := graph.model_function.2 _ _ _ ue ub
      exact ⟨_,V,Q,xb,key,av⟩
    haveₛ⟨i',v,V,D,W,E,h,sv,step⟩ := tree.used_l CM models O xp pay
    obtain rfl := Structure.SuccessorOf.eq Z.1 su sv
    haveₛ⟨ν,_,hist⟩ := tree.history_l CM models u
    have use : Itp_use_d T R u i' ξ d L F := ⟨su,step.pred,p,xp,pay⟩
    have ml := use.cover_l CM tree models (ordered.strict_l Z tree) hist _ ((hist _).mpr ⟨r₀,past ou ru,hit⟩)
    have back := step.subsets_l CM tree models su xb mn
    obtainₛ Q,space := ⟪n ⟶ L⟫ using I
    have sp : Ep_space_d L n Q := fun y => (space y).trans ⟨fn0_of_function_l k,fn0_function_l k⟩
    have sub : M.MemberSubset A Q := fun x ax => (sp x).mpr
      ((low _ ax).mono_target_l (step.action.length.transitive _ ml))
    exact ⟨b,N,S,xb,mn.1.1,back n Q A nw sp sub ((step.target.domain _).mpr au)⟩
  · haveₛ⟨v,vu,rv⟩ := lim.2.2 _ ru
    haveₛ⟨t,tu,ut,le⟩ := order.cofinal _ ua lim _ vu
    have rt := le.elim (fun eq => eq ▸ rv) (fun vt => (ou.mem tu).transitive _ vt _ rv)
    haveₛ⟨J,tj,_,between,above⟩ := order.above_l k (order.ordinal.transitive _ ua _ tu)
    have cover := (tree.limits u ua lim).covered_l Z graph tj between ((above _).mpr ut) ut tu
    haveₛ⟨i,x,ij,iu,_,ax,h,ih,xa⟩ := cover _ au
    have ri := (order.forward _ _ ((above i).mp ij)).elim (fun eq => eq ▸ rt)
      (fun ti => (ou.mem iu).transitive _ ti _ rt)
    exact earlier _ iu (.inr ri) (hit.pull_l CM tree models sel ordered (past (ou.mem iu) ri) ih xa nw low ▸ ax)

end YesMetaZFC.SetTheory.LargeCardinal
