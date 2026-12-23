import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CrossingEdge
import YesMetaZFC.SetTheory.TransitiveClosure

/-! # 交替取边时临界点的严格增长
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {δ : M.Domain}
variable {ω c e R j d d' i x y r t h F F' u v α B B' L T G : M.Domain}
variable {ξ ζ ν L' O : M.Domain}

/-- 所有严格早于 i 的行所命中的序数之并。 -/
set_predicate Itp_history_d / itp_history_m (ω T O G R i ν) in M :=
  ⟪∀ x, x ∈ ν ↔ ∃ r ∈ i, Itp_reach_d(ω,T,O,G,R,r,x)⟫

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (branch : It_branch_d α T B) (other : It_branch_d α T B')
include tree branch other

theoremₛ Itp_turn_d.cross_l (one : Itp_lone_d B B' i) (two : Itp_lone_d B B' j)
    (ij : Itp_turn_d B B' i j) (jv : Itp_turn_d B B' j v)
    (first : Itp_use_d T R j u ξ d L F) (second : Itp_use_d T R v t ζ d' L' F') :
    M.mem u i ∧ M.mem i j ∧ Rd_entry_d i t T ∧ M.mem t j := by
  have order := tree.diagram.order
  haveₛ⟨_,_,_,_,_,row,ui⟩ := ij.active_l Z tree branch other one
  haveₛ⟨_,_,_,_,_,row',tj⟩ := jv.active_l Z tree branch other two
  obtain rfl := (first.unique_l Z tree row).1
  obtain rfl := (second.unique_l Z tree row').1
  have iv := (order.ordinal.mem (second.index_l Z tree)).transitive _ jv.lt_l _ ij.lt_l
  refine ⟨ui,ij.lt_l,?_,tj⟩
  refine ((second.2.1.2 i).mp ?_).resolve_left ?_
  · rcases ij with ⟨ib,next⟩ | ⟨ib,next⟩ <;> rcases jv with ⟨jb,last⟩ | ⟨jb,last⟩
    · exact (two.elim (fun h => h.2 next.1) (fun h => h.2 jb)).elim
    · exact branch.forward_l order ib last.1 (.inr iv)
    · exact other.forward_l order ib last.1 (.inr iv)
    · exact (two.elim (fun h => h.2 jb) (fun h => h.2 next.1)).elim
  · exact fun eq => KP.mem_irrefl_d k _ (eq ▸ iv)
end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
/-- 对任意前缀，把实际支撑和临界点后继合在一个序数中。
行号本身足以界住该行所有判别点，故可在操作列的传递闭包中分离。 -/
theoremₛ It_tree_d.history_l (i : M.Domain) :
    ∃ ν, M.IsOrdinal ν ∧ Itp_history_d ω T O G R i ν := by
  haveₛ⟨U,tr,ru,_⟩ := ZF.tc_exists_l I Z R
  letₛ ν := ⟪x ∈ U | ∃ r ∈ i, Itp_reach_d(ω,T,O,G,R,r,x)⟫ with cut
  have read : Itp_history_d ω T O G R i ν := by
    intro x
    refine (cut x).trans (and_iff_right_of_imp ?_)
    rintro ⟨r,_,p,_,L,_,rp,⟨v,key,tag⟩,xl,_⟩
    have pu := (rd_entry_transitive_l tr ru rp).2
    exact tr L (tag.mem_l M tr (key.mem_l M tr pu).2).1 x xl
  refine ⟨ν,KP.ordinal_of_transitive_l k ?_ ?_,read⟩
  · intro x xn y yx
    haveₛ⟨r,ri,hit⟩ := (read x).mp xn
    exact (read _).mpr ⟨r,ri,hit.lower_l CM tree models yx⟩
  · intro x xn
    haveₛ⟨_,_,_,_,_,_,rp,pay,xl,_⟩ := (read x).mp xn
    haveₛ⟨_,_,_,_,_,_,_,_,step⟩ := tree.used_l CM models O rp pay
    exact step.action.length.mem xl

theoremₛ Itp_use_d.below_l (all : Itp_history_d ω T O G R α δ) (use : Itp_use_d T R j i ξ d L F) :
    M.mem d δ := by
  have xa := tree.diagram.order.ordinal.transitive _ (use.index_l Z tree) _ use.1.predecessor_mem
  haveₛ⟨p,xp,pay⟩ := use.2.2
  haveₛ⟨_,_,_,dn,cut⟩ := tree.natural_l CM models xp pay
  exact (all _).mpr ⟨ξ,xa,(cut _).mp dn⟩

variable (sel : Itp_selected_parent_d ω α T O G R)
include sel

/-- 若前驱为 u，u 以前的全部命中点严格低于这次临界点。 -/
theoremₛ Itp_use_d.earlier_l (use : Itp_use_d T R j u ξ d L F)
    (ru : M.mem r u) (hit : Itp_reach_d ω T O G R r x) : M.mem x d := by
  have miss := (use.parent_l Z tree sel).2 _ ru
  haveₛ⟨_,_,_,_,_,step⟩ := use.edge_l CM tree models O
  haveₛ⟨_,crit,_⟩ := step.action.critical
  have ox : M.IsOrdinal x := by
    haveₛ⟨_,_,_,_,rp,pay,xl,_⟩ := hit
    haveₛ⟨_,_,_,_,_,_,_,_,prev⟩ := tree.used_l CM models O rp pay
    exact prev.action.length.mem xl
  rcases KP.ordinal_trichotomy_l k ox crit.ordinal with eq | lt | gt
  · exact (miss (eq ▸ hit)).elim
  · exact lt
  · exact (miss (hit.lower_l CM tree models gt)).elim

/-- 越界边 j 的前驱严格早于 i，所以 d 已被 i 以前的某一行命中。
两步以后回到 i 所在的分支，这些行均早于新前驱。 -/
theoremₛ Itp_turn_d.interleave_l (branch : It_branch_d α T B) (other : It_branch_d α T B')
    (one : Itp_lone_d B B' i) (two : Itp_lone_d B B' j)
    (ij : Itp_turn_d B B' i j) (jv : Itp_turn_d B B' j v)
    (first : Itp_use_d T R j u ξ d L F) (second : Itp_use_d T R v t ζ d' L' F') :
    M.mem d d' ∧ Rd_entry_d i t T ∧ ∃ ν, M.IsOrdinal ν ∧ Itp_history_d ω T O G R i ν ∧
      M.mem d ν ∧ M.MemberSubset ν d' := by
  obtain ⟨ui,lt,it,_⟩ := ij.cross_l Z tree branch other one two jv first second
  have order := tree.diagram.order
  have oj := order.ordinal.mem (first.index_l Z tree)
  have ux : M.mem u ξ := by
    rcases (first.1 i).mp lt with ix | eq
    · exact (oj.mem first.1.predecessor_mem).transitive _ ix _ ui
    · exact Z.1.eq_of_same_members _ _ eq ▸ ui
  have hit := ((first.parent_l Z tree sel).1.resolve_left fun eq => KP.mem_irrefl_d k _ (eq ▸ ux)).2
  have below r (ri : M.mem r i) : M.mem r t := by
    rcases order.forward _ _ it with eq | h
    · exact eq ▸ ri
    · exact (order.ordinal.mem (order.bound _ _ it).2).transitive _ h _ ri
  haveₛ⟨ν,on,read⟩ := tree.history_l CM models i
  have sub : M.MemberSubset ν d' := by
    intro x xn
    haveₛ⟨r,ri,points⟩ := (read _).mp xn
    exact second.earlier_l CM tree models sel (below r ri) points
  have dn := (read d).mpr ⟨u,ui,hit⟩
  exact ⟨sub _ dn,it,ν,on,read,dn,sub⟩

end YesMetaZFC.SetTheory.LargeCardinal
