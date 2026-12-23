import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.EarlierSubsets
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteLetters

/-! # 从部分坍塌回收先前行的小序数关系
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R S j d f i x b r A V n t h F q p u v : M.Domain}
variable {w α μ E B L Q T c' W G O : M.Domain}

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
variable (hit : Itp_reach_d ω T O G R r μ)
    (branch : It_branch_d α T B) (view : Itv_branch_d T O G B Y q f)
include hit branch view

/-- 对 μ 上任意一族有限列，落在良基初段里的代表在充分晚的站上必为原集合。
字母表只需逐点固定，并不要求 μ 作为一个元素被固定。 -/
theoremₛ Itv_branch_d.word_l (rj : M.mem r j) (val : Itv_value_d q f j x A)
    (words : ∀ t, M.mem t A → ∃ n, M.mem n ω ∧ Fn0_d n μ t) : x = A := by
  have graph := tree.diagram
  obtain ⟨jb,_,ay⟩ := view.at_l val
  have ty : M.TransitiveSet Y := by
    haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,seg⟩ := view
    exact seg.iso.transitive
  have tm : M.TransitiveSet μ := by
    haveₛ⟨p,d,L,F,rp,pay,ml,_⟩ := hit
    haveₛ⟨_,_,_,_,_,_,_,_,step⟩ := tree.used_l CM models O rp pay
    exact (step.action.length.mem ml).transitive
  letₛ E := ⟪t ∈ Y | Ra_letters_d(ω,μ,A,t)⟫ with read
  have tr : M.TransitiveSet E := fun t te v vt => (read _).mpr
    ⟨ty _ ((read _).mp te).1 _ vt,((read _).mp te).2.down_l Z tree.omega tm words vt⟩
  have sub : M.MemberSubset E Y := fun _ h => ((read _).mp h).1
  haveₛ⟨b,jb'⟩ := (graph.model_domain j).mp (branch.subset _ jb)
  haveₛ⟨V,S,_,mv,src⟩ := (tree.sources _ _ jb').mem_l Z (models _ _ jb')
  have cl := src.theory.rud_l Z tree.omega src.transitive mv
  apply view.identify_l Z graph models val
  intro t ta
  have te := (read t).mpr ⟨ty _ ay _ ta,.inr (.inr (.inl ta))⟩
  refine view.fixed_l Z graph models jb tr sub ?_ t te
  intro u h ub edge w we
  haveₛ⟨c',uc⟩ := (graph.model_domain _).mp (branch.subset _ ub)
  haveₛ⟨W,Q,mw,tw⟩ := models _ _ uc
  have step := graph.elementary _ _ _ _ _ _ _ _ _ edge jb' uc mv.1 mw.1
  have map : Ra_delta_map_d k V W h := ⟨step.1,fun {_ φ} hd hc =>
    smap_delta_l I Z tree.omega src.transitive tw mv mw step φ hc hd⟩
  exact ((read _).mp we).2.fixed_l Z tree.omega words src.transitive cl map src.omega_mem
    fun v vm => (hit.lower_l CM tree models vm).fixed_l CM tree models sel (ordered.strict_l Z tree) rj edge

omit models sel ordered in
theoremₛ Itv_branch_d.above_l (ay : M.mem A Y) :
    ∃ j x, M.mem j α ∧ M.mem r j ∧ Itv_value_d q f j x A := by
  have order := tree.diagram.order
  have start : ∃ j, M.mem j B ∧ M.mem r j := by
    haveₛ⟨p,_,_,_,rp,_⟩ := hit
    haveₛ⟨u,ua,su⟩ := (tree.move_domain _).mp ⟨p,rp⟩
    haveₛ⟨j,jb,le⟩ := branch.cofinal _ ua
    exact ⟨j,jb,le.elim (fun eq => eq ▸ su.predecessor_mem) fun uj =>
      (order.ordinal.mem (branch.subset _ jb)).transitive _ uj _ su.predecessor_mem⟩
  haveₛ⟨j,jb,rj⟩ := start
  haveₛ⟨u,x,ub,ju,value⟩ := view.later_l jb ay
  have ua := branch.subset _ ub
  have ru := (order.forward _ _ ju).elim (fun eq => eq ▸ rj)
    (fun h => (order.ordinal.mem ua).transitive _ h _ rj)
  exact ⟨u,x,ua,ru,value⟩

/-- 良基部分中的全部有限 μ 幂子集都回到命中行的所属节点。 -/
theoremₛ Itv_branch_d.return_l (ay : M.mem A Y) (nw : M.mem n ω)
    (low : Eg_arity_d μ n A) : Ep_at_d O r A := by
  haveₛ⟨u,x,ua,ru,value⟩ := view.above_l CM tree hit branch ay
  obtain rfl := view.word_l CM tree models sel ordered hit branch ru value fun t ta => ⟨n,nw,low t ta⟩
  exact hit.return_l CM tree models sel ordered (.inl rfl) (.inr ru) ua (view.at_l value).2.1 nw low

end YesMetaZFC.SetTheory.LargeCardinal
