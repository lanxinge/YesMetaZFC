import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredicateMovement

/-! # 内部遗传小谓词与有界序数谓词的良基枝回收
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X c R j d f g P i x a b A V z h D F u α β E : M.Domain}
variable {B B' L Q T W G N Q' T' O : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (stage : Itp_tree_d Z ω c α T O G R)
include stage
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include empty pred
variable (tr : M.TransitiveSet N) (ne : Nonempty {x // M.mem x N})
    (l : (rt_model_l N ne).Models KP) (solve : Lr_choices_d N)
    (an : M.mem α N) (tn : M.mem T N) (on : M.mem O N) (gn : M.mem G N)
include tr l solve an tn on gn
variable (keep : Ek_hull_d N) (rn : M.mem R N) (ain : M.mem A N)
    (step : Itp_edge_d k ω T O G R P i j V D W E h d L F)
    (gen : Ra_generated_d k ω D V d a) (wf : It_wf_branch_d Z ω α T O G B) (jb : M.mem j B)
include keep rn ain step gen wf jb

/-- 任意遗传大小在临界点以下的集合谓词均可回收。编号和传递容器
只在指定边的作用段 V 内取，不要求背景中的可数闭包。 -/
theoremₛ It_wf_branch_d.small_recovery_l (ud : M.mem u d) (small : Ra_hered_d u V D) :
    M.mem B N ∨ Itc_fault_d k ω T O R P ∨ Im_woodin_d Z := by
  rcases wf.moved_l CM stage root lim lx acc empty pred tr ne l solve an tn on gn keep rn ain
      step gen jb with bn | fault | wd | ⟨_,_,_,_,_,B',g,last,_,lv,emb,fix,_,move⟩
  · exact .inl bn
  · exact .inr (.inl fault)
  · exact .inr (.inr wd)
  haveₛ⟨T',tv,tt,dt,f,fv,inj⟩ := small
  haveₛ⟨_,crit,_⟩ := step.action.critical
  haveₛ⟨_,_,_,_,sv,sy,map⟩ := emb
  have tv' := step.action.src.transitive
  have same := map.s0_l.fixed_container_l Z sv sy tv' last.transitive lv (fix _ ud)
    (fun _ h => fix _ (crit.ordinal.transitive _ ud _ h)) tt tv fv inj
  haveₛ⟨im,no⟩ := move (tv' _ tv _ dt)
  exact (no (map.inject.1.1.2 _ _ _ (same.2 _ dt) im)).elim

/-- 对临界点以下的有界序数谓词，不必再给出内部编号。
可截取性给出谓词本身，固定该界和全部低坐标即可逐点认回。 -/
theoremₛ It_wf_branch_d.bounded_recovery_l (ud : M.mem u d) (low : M.MemberSubset D u) :
    M.mem B N ∨ Itc_fault_d k ω T O R P ∨ Im_woodin_d Z := by
  rcases wf.moved_l CM stage root lim lx acc empty pred tr ne l solve an tn on gn keep rn ain
      step gen jb with bn | fault | wd | ⟨_,_,_,_,_,B',g,last,ig,lv,_,fix,_,move⟩
  · exact .inl bn
  · exact .inr (.inl fault)
  · exact .inr (.inr wd)
  haveₛ⟨b,Q',ib,mv,tv⟩ := step.source.model_l Z stage.tree.diagram stage.models
    (last.branch.subset _ ((last.cone.domain _).mpr ⟨g,ig⟩))
  have leg := last.cone.elementary _ _ _ _ _ ig ib mv.1
  haveₛ⟨_,crit,_⟩ := step.action.critical
  have cl := lv.closed_l (ZF.models_kpi_l Z)
  have dv := cl.2 u (tv _ crit.source _ ud) D ⟨fun _ h => ⟨low _ h,h⟩,fun _ _ h => h⟩
  have same := leg.fixed_subset_l Z stage.tree.omega tv last.transitive mv last.model (fix _ ud)
    (fun _ h => fix _ (crit.ordinal.transitive _ ud _ h)) dv low
  haveₛ⟨im,no⟩ := move dv
  exact (no (leg.1.1.1.2 _ _ _ same im)).elim

end YesMetaZFC.SetTheory.LargeCardinal
