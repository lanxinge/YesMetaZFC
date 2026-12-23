import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.HistoryFixed

/-! # 早先各行的支撑在所有较晚节点中原样出现
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e R S j d g i x y b r V t h D F q p u v α : M.Domain}
variable {L Q s T c' W G ξ b' i' ν O : M.Domain}

set_predicate Itp_present_d / itp_present_m (ω T O G R j) in M using (Extensional M) :=
  ⟪∀ r ∈ j, ∀ x, Itp_reach_d(ω,T,O,G,R,r,x) → Ep_at_d(O,j,x)⟫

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

/-- 在节点编号上归纳，不要求较早的所属节点是当前站的树祖先。
若是极限，先在祖先中越过命中行，再沿固定低坐标的箭头送到当前站。 -/
theoremₛ It_tree_d.present_l (ja : M.mem j α) :
    Itp_present_d ω T O G R j := by
  have graph := tree.diagram
  have order := graph.order
  letₛ D := ⟪u ∈ α | ¬ Itp_present_d(ω,T,O,G,R,u)⟫ with read
  apply Classical.byContradiction
  intro miss
  haveₛ⟨u,ud,min⟩ := KP.mem_minimal_exists_d k (set := D) ⟨j,(read j).mpr ⟨ja,miss⟩⟩
  obtain ⟨ua,bad⟩ := (read u).mp ud
  have earlier t (tu : M.mem t u) : Itp_present_d ω T O G R t :=
    Classical.byContradiction fun no => min _ ((read _).mpr
      ⟨order.ordinal.transitive _ ua _ tu,no⟩) tu
  apply bad
  intro r ru x hit
  have ou := order.ordinal.mem ua
  rcases ou.classify Z.1 with zero | ⟨ξ,_,su⟩ | limit
  · exact (zero _ ru).elim
  · haveₛ⟨i,b,c',e,g,p,_,xb,_,ue,_,xp,move⟩ := tree.steps ξ u ua su
    rcases move with ⟨pad,_,rfl,_⟩ | ⟨d,L,F,_,_,_,_,pay,_⟩
    · have rx := ((su r).mp ru).resolve_right (by
        intro eq
        obtain rfl := Z.1.eq_of_same_members _ _ eq
        haveₛ⟨q,_,_,_,xq,used,_⟩ := hit
        obtain rfl := tree.move_function.2 _ _ _ xp xq
        haveₛ⟨t,tp⟩ := used.nonempty_l
        exact pad _ tp)
      haveₛ⟨b',V,S,xb',key,xv⟩ := earlier ξ su.predecessor_mem _ rx _ hit
      obtain rfl := graph.model_function.2 _ _ _ xb xb'
      exact ⟨_,V,S,ue,key,xv⟩
    · haveₛ⟨i',v,_,_,_,_,_,sv,edge⟩ := tree.used_l CM models O xp pay
      obtain rfl := Structure.SuccessorOf.eq Z.1 su sv
      haveₛ⟨ν,_,hist⟩ := tree.history_l CM models u
      have use : Itp_use_d T R u i' ξ d L F := ⟨su,edge.pred,p,xp,pay⟩
      have xl := use.cover_l CM tree models strict hist _ ((hist _).mpr ⟨r,ru,hit⟩)
      exact (edge.target.domain _).mp (edge.action.hull.low _ xl)
  · haveₛ⟨v,vu,rv⟩ := limit.2.2 r ru
    haveₛ⟨t,tu,edge,le⟩ := order.cofinal u ua limit v vu
    have rt := le.elim (fun eq => eq ▸ rv) (fun vt => (ou.mem tu).transitive _ vt _ rv)
    haveₛ⟨ν,on,hist⟩ := tree.history_l CM models t
    have low y (yn : M.mem y ν) : Ep_at_d O t y := by
      haveₛ⟨s,st,sy⟩ := (hist _).mp yn
      exact earlier t tu s st y sy
    haveₛ⟨h,th⟩ := graph.map_l Z edge
    have xx := hist.fixed_l CM tree models sel on low th x ((hist x).mpr ⟨r,rt,hit⟩)
    haveₛ⟨b,V,S,tb,mv⟩ := graph.model_l Z (order.ordinal.transitive _ ua _ tu)
    haveₛ⟨e,W,Q,ue,mw⟩ := graph.model_l Z ua
    have xw := (graph.elementary _ _ _ _ _ _ _ _ _ th tb ue mv mw).1.1.output_mem_of_pairMember xx
    exact ⟨e,W,Q,ue,mw.1,xw⟩

theoremₛ Itp_reach_d.fixed_l (hit : Itp_reach_d ω T O G R r x) (rj : M.mem r j)
    (edge : It_map_d G j u h) : Rd_entry_d x x h := by
  have ja := (tree.diagram.order.bound _ _ (tree.diagram.map_bound_l Z edge)).1
  have present := tree.present_l CM models sel strict ja
  haveₛ⟨ν,on,hist⟩ := tree.history_l CM models j
  refine hist.fixed_l CM tree models sel on ?_ edge _ ((hist x).mpr ⟨r,rj,hit⟩)
  intro y yn
  haveₛ⟨s,sj,sy⟩ := (hist _).mp yn
  exact present s sj y sy

end YesMetaZFC.SetTheory.LargeCardinal
