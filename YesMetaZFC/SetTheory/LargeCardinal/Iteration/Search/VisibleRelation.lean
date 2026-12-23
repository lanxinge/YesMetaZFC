import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.TestSource

/-! # 可见部分的低序数关系回到第一次命中行
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R S j d f i x y b r A V t h D q p u v : M.Domain}
variable {w α B Q T c' W G O : M.Domain}

variable {R₀ K U a : M.Domain}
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
variable (branch : It_branch_d α T B) (view : Itv_branch_d T O G B Y q f)
include branch view

/-- 不要求部分坍塌能自行编码二元关系。先在晚站确认关系本身已经出现。 -/
theoremₛ Itv_branch_d.pairs_l (hit : Itp_reach_d ω T O G R r d) (od : M.IsOrdinal d)
    (ay : M.mem A Y)
    (bound : ∀ p, M.mem p A → ∃ x, M.mem x d ∧ ∃ y, M.mem y d ∧ KPair_d M p x y) :
    ∃ j, M.mem j α ∧ M.mem r j ∧ Ep_at_d O j A := by
  haveₛ⟨j,u,ja,rj,val⟩ := view.above_l CM tree hit branch ay
  have graph := tree.diagram
  have jb := (view.at_l val).1
  have ty : M.TransitiveSet Y := by
    haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,seg⟩ := view
    exact seg.iso.transitive
  letₛ D := ⟪t ∈ Y | t ∈ d ∨ t ∈ A ∨ ∃ p ∈ A, t ∈ p⟫ with read
  have sub : M.MemberSubset D Y := fun _ h => ((read _).mp h).1
  have td : M.TransitiveSet D := by
    intro t dt v vt
    refine (read _).mpr ⟨ty _ (sub _ dt) _ vt,?_⟩
    rcases ((read _).mp dt).2 with h | h | ⟨p,pa,tp⟩
    · exact .inl (od.transitive _ h _ vt)
    · exact .inr (.inr ⟨t,h,vt⟩)
    haveₛ⟨x,xd,y,yd,key⟩ := bound _ pa
    rcases (kpair_union_l M key v).mp ⟨t,tp,vt⟩ with rfl | rfl
    · exact .inl xd
    · exact .inl yd
  haveₛ⟨b,jc⟩ := (graph.model_domain _).mp ja
  haveₛ⟨V,S,_,mv,src⟩ := (tree.sources _ _ jc).mem_l Z (models _ _ jc)
  have cl := src.theory.rud_l Z tree.omega src.transitive mv
  suffices u = A from ⟨j,ja,rj,this ▸ (view.at_l val).2.1⟩
  apply view.identify_l Z graph models val
  intro p pa
  refine view.fixed_l Z graph models jb td sub ?_ p ((read _).mpr ⟨ty _ ay _ pa,.inr (.inl pa)⟩)
  intro v h vb edge t dt
  have fix x (xd : M.mem x d) :=
    (hit.lower_l CM tree models xd).fixed_l CM tree models sel (ordered.strict_l Z tree) rj edge
  haveₛ⟨c',vc⟩ := (graph.model_domain _).mp (branch.subset _ vb)
  haveₛ⟨W,Q,mw,tw⟩ := models _ _ vc
  have step := graph.elementary _ _ _ _ _ _ _ _ _ edge jc vc mv.1 mw.1
  have map : Ra_delta_map_d k V W h := ⟨step.1,fun {_ φ} hd hc =>
    smap_delta_l I Z tree.omega src.transitive tw mv mw step φ hc hd⟩
  rcases ((read _).mp dt).2 with h | ta | ⟨w,wa,tw⟩
  · exact fix _ h
  · haveₛ⟨x,xd,y,yd,key⟩ := bound _ ta
    exact map.fixed_pair_l Z cl (fix _ xd) (fix _ yd) key
  haveₛ⟨x,xd,y,yd,key⟩ := bound _ wa
  exact map.fixed_pair_member_l Z src.transitive cl (fix _ xd) (fix _ yd) key tw

/-- 编号和解码分别在实际的晚站与作用段中作，只用行间已有的有限幂返回。 -/
theoremₛ Itv_station_d.relation_l (station : Itv_station_d ω T O G R d V)
    (src : Ep_source_d I ω d K V R₀) (od : M.IsOrdinal d) (ay : M.mem A Y)
    (bound : ∀ p, M.mem p A → ∃ x, M.mem x d ∧ ∃ y, M.mem y d ∧ KPair_d M p x y) :
    M.mem A V := by
  haveₛ⟨r,b,S,first,rb,key⟩ := station
  have hit := first.1
  haveₛ⟨j,ja,rj,at'⟩ := view.pairs_l CM tree models sel ordered branch hit od ay bound
  haveₛ⟨u,ju⟩ := (tree.diagram.model_domain _).mp ja
  haveₛ⟨U,Q,_,mu,last⟩ := (tree.sources _ _ ju).mem_l Z (models _ _ ju)
  haveₛ⟨_,family⟩ := tree.diagram.family_l Z
  have read t : Ep_at_d O j t ↔ M.mem t U := ep_at_read_l family ju mu.1.1
  have du := (read d).mp (tree.present_l CM models sel (ordered.strict_l Z tree) ja _ rj d hit)
  haveₛ⟨_,source⟩ := last.rebase_l du src.below
    (sc_ordinal_small_l Z tree.omega last.transitive mu last.theory du od)
  have back : Ea_subset_d ω d U V := by
    intro n D X nw space sub xu
    exact (ep_at_read_l family rb key).mp (hit.return_l CM tree models sel ordered (.inl rfl) (.inr rj) ja
      ((read X).mpr xu) nw fun _ h => (space _).mp (sub _ h))
  exact back.relation_l Z source src ((read _).mp at') bound

/-- 作用段中的基数性足以排除任意可见初段中的压缩图。 -/
theoremₛ Itv_station_d.card_l (station : Itv_station_d ω T O G R d V)
    (src : Ep_source_d I ω d K V R₀) (card : Ra_card_d d V) (dy : M.mem d Y) :
    Ra_card_d d Y := by
  refine ⟨dy,card.2.1,?_⟩
  rintro i id' ⟨a,ay,inj⟩
  apply card.2.2 _ id'
  refine ⟨a,station.relation_l CM tree models sel ordered branch view src card.2.1 ay ?_,inj⟩
  intro p pa
  haveₛ⟨x,xd,y,yi,key⟩ := inj.1.1 p pa
  exact ⟨x,xd,y,card.2.1.transitive _ id' _ yi,key⟩

end YesMetaZFC.SetTheory.LargeCardinal
