import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.LengthOrder
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteLetters
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.VisibleFixed

/-! # 在分支的良基部分逐点认回旧支撑
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R S j d d' f g i x b r t F F' q p u v α : M.Domain}
variable {K U W V A Q a c' h n E B L T G N ξ ν L' p' O : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

theoremₛ Itp_use_d.cover_l (strict : ¬ Itc_reversal_d R)
    (use : Itp_use_d T R j i ξ d L F) (hist : Itp_history_d ω T O G R j ν) :
    M.MemberSubset ν L := by
  haveₛ⟨p,xp,pay⟩ := use.2.2
  intro x xn
  haveₛ⟨r,rj,p',d',L',F',rp,old,xl,_⟩ := (hist _).mp xn
  rcases (use.1 r).mp rj with rx | eq
  · have ll : M.mem L' L := Classical.byContradiction fun no =>
      strict ⟨r,ξ,L',L,rx,⟨p',d',F',rp,old⟩,⟨p,d,F,xp,pay⟩,no⟩
    haveₛ⟨_,_,_,_,_,step⟩ := use.edge_l CM tree models O
    exact step.action.length.transitive _ ll _ xl
  · obtain rfl := Z.1.eq_of_same_members _ _ eq
    obtain rfl := tree.move_function.2 _ _ _ xp rp
    exact (pay.unique_l old).2.1.symm ▸ xl

variable (sel : Itp_selected_parent_d ω α T O G R)
include sel

/-- 只要所在节点包含先前全部行的判别点，后继过渡图就在这些点上逐点恒等。 -/
theoremₛ Itp_history_d.fixed_l (hist : Itp_history_d ω T O G R j ν)
    (ord : M.IsOrdinal ν) (low : ∀ x, M.mem x ν → Ep_at_d O j x)
    (edge : It_map_d G j u g) : ∀ x, M.mem x ν → Rd_entry_d x x g := by
  intro x xn
  apply Classical.byContradiction
  intro moved
  haveₛ⟨t,v,_,_,_,_,_,d,_,_,jt,_,step,dn,_⟩ := tree.first_movement_l CM models O ord low edge xn moved
  haveₛ⟨r,rj,hit⟩ := (hist _).mp dn
  have order := tree.diagram.order
  have rt : M.mem r t := by
    rcases order.forward _ _ jt with eq | lt
    · exact eq ▸ rj
    · exact (order.ordinal.mem (order.bound _ _ jt).2).transitive _ lt _ rj
  haveₛ⟨ξ,p,succ,tp,pay⟩ := step.used
  have use : Itp_use_d T R v t ξ d _ _ := ⟨succ,step.pred,p,tp,pay⟩
  exact KP.mem_irrefl_d k d (use.earlier_l CM tree models sel rt hit)

/-- 任一可见集合及其代表在旧坐标和这些坐标上的有限列处都给出相同答案。
可见部分无需包含整个旧坐标段或整个有限列空间。 -/
theoremₛ Itv_branch_d.history_l (strict : ¬ Itc_reversal_d R)
    (view : Itv_branch_d T O G B Y q f)
    (use : Itp_use_d T R j i ξ d L F) (hist : Itp_history_d ω T O G R j ν)
    (ord : M.IsOrdinal ν) (val : Itv_value_d q f j b A) :
    M.MemberSubset ν L ∧ (∀ x, M.mem x ν → (M.mem x b ↔ M.mem x A)) ∧
      ∀ n t, M.mem n ω → Fn0_d n ν t → (M.mem t b ↔ M.mem t A) := by
  have nl := use.cover_l CM tree models strict hist
  haveₛ⟨_,_,_,_,_,step⟩ := use.edge_l CM tree models O
  have low x (xn : M.mem x ν) := (step.target.domain _).mp (step.action.hull.low _ (nl _ xn))
  have fix := fun {u g} (edge : It_map_d G j u g) => hist.fixed_l CM tree models sel ord low edge
  have graph := tree.diagram
  refine ⟨nl,fun _ xn => view.compare_l Z graph models ord.transitive (fun {_ _} _ e => fix e) val xn,?_⟩
  haveₛ⟨K,space⟩ := ZF.fseq_space_exists_l I Z tree.omega ν
  have words t (tk : M.mem t K) : ∃ n, M.mem n ω ∧ Fn0_d n ν t := by
    haveₛ⟨n,nw,fn⟩ := (space _).mp tk
    exact ⟨n,nw,fn0_of_function_l k fn⟩
  haveₛ⟨U,tr,ku,_⟩ := ZF.tc_exists_l I Z K
  letₛ E := ⟪x ∈ U | Ra_letters_d(ω,ν,K,x)⟫ with read
  have closed : M.TransitiveSet E := fun t te v vt => (read _).mpr
    ⟨tr _ ((read _).mp te).1 _ vt,((read _).mp te).2.down_l Z tree.omega ord.transitive words vt⟩
  haveₛ⟨c',jc⟩ := (graph.model_domain j).mp (use.index_l Z tree)
  haveₛ⟨V,S,_,mv,src⟩ := (tree.sources _ _ jc).mem_l Z (models _ _ jc)
  have cl := src.theory.rud_l Z tree.omega src.transitive mv
  intro n t nw fn
  have tk := (space t).mpr ⟨n,nw,fn0_function_l k fn⟩
  apply view.compare_l Z graph models closed _ val ((read t).mpr ⟨tr _ ku _ tk,.inr (.inr (.inl tk))⟩)
  intro u h ub edge w we
  haveₛ⟨a,uc⟩ := (graph.model_domain _).mp (graph.order.bound _ _ (graph.map_bound_l Z edge)).2
  haveₛ⟨W,Q,mw,tw⟩ := models _ _ uc
  have arrow := graph.elementary _ _ _ _ _ _ _ _ _ edge jc uc mv.1 mw.1
  have map : Ra_delta_map_d k V W h := ⟨arrow.1,fun {_ φ} hd hc =>
    smap_delta_l I Z tree.omega src.transitive tw mv mw arrow φ hc hd⟩
  exact ((read _).mp we).2.fixed_l Z tree.omega words src.transitive cl map src.omega_mem (fix edge)

end YesMetaZFC.SetTheory.LargeCardinal
