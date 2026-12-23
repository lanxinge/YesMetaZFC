import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.AcceptableTree
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RepeatedIndex
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Selected

/-! # 从相容分叉定位操作列中的索引错误
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d γ P i x b r δ A V h H D F F' q : M.Domain}
variable {p u α β η χ μ E E' B L Q T U W G N ξ ζ W' b' S₀ N₀ : M.Domain}
variable {h' L' O : M.Domain}

/-- 同一临界点的两次使用。前后行号逆序、后供体压小旧行号，或旧行在
自身行号以下处处命中。第三项等价于该行的判别界没有严格低于行号。 -/
set_predicate Itp_bad_pair_d / itp_bad_pair_m (ω T O G R ξ ζ) in M using (Extensional M) :=
  ⟪ξ ∈ ζ ∧ ∃ p q d L F U H b N S,
    rd_entry0_sat_l(ξ,p,R) ∧ It_payload_d(p,d,L,F) ∧
    rd_entry0_sat_l(ζ,q,R) ∧ It_payload_d(q,d,U,H) ∧
    rd_entry0_sat_l(ζ,b,O) ∧ kpair0_sat_l(b,N,S) ∧
    (U ∈ L ∨ (∃ μ ∈ L, Ra_number_d(μ,N,L)) ∨ ∀ x ∈ L, Itp_reach_d(ω,T,O,G,R,ξ,x))⟫

set_predicate Itp_bad_index_d / itp_bad_index_m (ω T O G R) in M using (Extensional M) :=
  ⟪∃ ξ ζ, Itp_bad_pair_d(ω,T,O,G,R,ξ,ζ)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc

/-- 给定相容分叉，在操作列中指出一对具体行及其违反的索引条件。 -/
theoremₛ Itp_repeat_d.obstruction_l (pair : Itp_repeat_d k ω T O G R P) :
    Itp_bad_index_d ω T O G R := by
  haveₛ⟨i,j,u,ξ,ζ,p,q,b,b',V,D,W,E,h,d,L,F,W',E',h',L',F',χ,δ,N₀,S₀,N,S,
    xz,sj,_,xp,pay,zq,pay',ln,xb,m₀,zb,m,e,e',supp,_,_,index⟩ := pair.index_l Z tree models
  refine ⟨ξ,ζ,xz,p,q,d,L,F,L',F',b',N,S,xp,pay,zq,pay',zb,m.1.1,?_⟩
  refine Classical.or_iff_not_imp_left.mpr ?_
  intro notLater
  have le : M.MemberSubset L L' := by
    rcases KP.ordinal_trichotomy_l k e.action.length e'.action.length with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact e'.action.length.transitive _ lt
    · exact (notLater gt).elim
  haveₛ⟨B,η,_,oe,level,accept⟩ := tree.acceptable_l CM models root lim lx acc zb m
  have low : M.mem L N := KP.ordinal_mem_transitive_of_subset_l k
    e.action.length e'.action.length le (ja_value_trans_l (ZF.models_kpi_l Z) level) ln
  refine Classical.or_iff_not_imp_left.mpr ?_
  intro card
  have hc : Ra_card_d L N := ⟨low,e.action.length,fun μ ml num => card ⟨μ,ml,num⟩⟩
  intro x xl
  by_cases cl : M.mem χ L
  · have small := (index B η oe level accept hc le cl).2.1
    exact ⟨p,d,L,F,xp,pay,xl,.inl ⟨b,N₀,S₀,xb,m₀.1.1,small x xl⟩⟩
  have xc : M.mem x χ := by
    rcases KP.ordinal_trichotomy_l k e.action.length supp.ordinal with eq | lt | gt
    · exact eq ▸ xl
    · exact supp.ordinal.transitive _ lt _ xl
    · exact (cl gt).elim
  haveₛ⟨γ,gl,gen,bound⟩ := (supp.read x).mp xc
  haveₛ⟨r,sr,hit⟩ := e.reach_l Z tree gl gen bound
  have ox := (tree.diagram.order.ordinal.mem (tree.diagram.order.bound _ _ (tree.diagram.map_bound_l Z e.map)).2).mem sj.predecessor_mem
  exact (Structure.SuccessorOf.predecessor_eq Z.1 ox sj sr).symm ▸ hit

end YesMetaZFC.SetTheory.LargeCardinal
