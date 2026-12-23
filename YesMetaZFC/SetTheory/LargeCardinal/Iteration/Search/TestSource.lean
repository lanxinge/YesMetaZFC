import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.VisibleReturn
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.NextCritical

/-! # 由临界点唯一确定交错表的输入模型
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R S j d f i b r A V n h D F q p u α B : M.Domain}
variable {L Q T c' W G ξ O : M.Domain}

set_predicate Itv_origin_d / itv_origin_m (ω T O G R d i) in M using (Extensional M) :=
  ⟪Itp_reach_d(ω,T,O,G,R,i,d) ∧ ∀ r ∈ i, ¬ Itp_reach_d(ω,T,O,G,R,r,d)⟫

set_predicate Itv_station_d / itv_station_m (ω T O G R d V) in M using (Extensional M) :=
  ⟪∃ i b S, Itv_origin_d(ω,T,O,G,R,d,i) ∧ rd_entry0_sat_l(i,b,O) ∧ kpair0_sat_l(b,V,S)⟫

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
include tree

theoremₛ Itp_reach_d.index_l (hit : Itp_reach_d ω T O G R i d) : M.mem i α := by
  haveₛ⟨p,_,_,_,ip,_⟩ := hit
  haveₛ⟨j,ja,sj⟩ := (tree.move_domain _).mp ⟨_,ip⟩
  exact tree.diagram.order.ordinal.transitive _ ja _ sj.predecessor_mem

theoremₛ Itv_origin_d.unique_l (first : Itv_origin_d ω T O G R d i)
    (second : Itv_origin_d ω T O G R d u) : i = u := by
  rcases tree.diagram.order.ordinal.compare_eq_l Z.1 (first.1.index_l Z tree)
    (second.1.index_l Z tree) with eq | lt | gt
  · exact eq
  · exact (second.2 _ lt first.1).elim
  · exact (first.2 _ gt second.1).elim

theoremₛ Itv_station_d.unique_l (one : Itv_station_d ω T O G R d V)
    (two : Itv_station_d ω T O G R d W) : V = W := by
  haveₛ⟨i,b,S,first,ib,key⟩ := one
  haveₛ⟨u,c',Q,second,uc,tag⟩ := two
  obtain rfl := first.unique_l Z tree second
  obtain rfl := tree.diagram.model_function.2 _ _ _ ib uc
  exact (kpair_injective_l M key tag).1

/-- 在任何给定命中点以前取首次命中。即使该序数未充当过临界点也可取到。 -/
theoremₛ Itp_reach_d.origin_l (hit : Itp_reach_d ω T O G R u d) :
    ∃ i, (i = u ∨ M.mem i u) ∧ Itv_origin_d ω T O G R d i := by
  letₛ D := ⟪i ∈ u | Itp_reach_d(ω,T,O,G,R,i,d)⟫ with read
  by_cases ne : ∃ i, M.mem i D
  · haveₛ⟨i,id',min⟩ := KP.mem_minimal_exists_d k ne
    obtain ⟨iu,reach⟩ := (read i).mp id'
    have ou := tree.diagram.order.ordinal.mem (hit.index_l Z tree)
    exact ⟨i,.inr iu,reach,fun r ri h => min _ ((read _).mpr ⟨ou.transitive _ iu _ ri,h⟩) ri⟩
  exact ⟨u,.inl rfl,hit,fun r ru h => ne ⟨r,(read _).mpr ⟨ru,h⟩⟩⟩
end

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

omit ordered in
theoremₛ Itp_use_d.origin_l (use : Itp_use_d T R j i ξ d L F) : Itv_origin_d ω T O G R d i := by
  obtain ⟨eq | ⟨_,yes⟩,min⟩ := use.parent_l Z tree sel
  · subst i
    haveₛ⟨p,xp,pay⟩ := use.2.2
    haveₛ⟨_,_,_,dn,cut⟩ := tree.natural_l CM models xp pay
    exact ⟨(cut _).mp dn,min⟩
  exact ⟨yes,min⟩

theoremₛ Itv_station_d.visible_l (station : Itv_station_d ω T O G R d V)
    (branch : It_branch_d α T B) (view : Itv_branch_d T O G B Y q f) : Ea_subset_d ω d Y V := by
  haveₛ⟨i,b,S,first,ib,key⟩ := station
  haveₛ⟨_,family⟩ := tree.diagram.family_l Z
  intro n D A nw space sub ay
  exact (ep_at_read_l family ib key).mp (view.return_l CM tree models sel ordered first.1
    branch ay nw fun _ h => (space _).mp (sub _ h))

end YesMetaZFC.SetTheory.LargeCardinal
